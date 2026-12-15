#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Exact Rational Dual Extractor & Verifier for SA_4 (Round-4 Sherali-Adams) on [0, W].
Converts the floating-point active dual basis `sa4_dual_W10.json` into EXACT positive integers
using exact Fraction Gaussian elimination on the active basis (zero floating-point trust!),
verifies every single canonical <= 5-point 3-AP-free pattern has coefficient <= 0, and outputs
an exact integer certificate `sa4_exact_cert_W10.json`!
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent

def canonical5(sites):
    s = sorted(set(sites))
    if len(s) == 0:
        return ()
    if len(s) == 1:
        return (0,)
    if any(i + k == 2 * j for i, j, k in combinations(s, 3)):
        return None
    gaps = [v - u for u, v in zip(s, s[1:])]
    d = gcd(*gaps)
    q = tuple(x // d for x in gaps)
    return min(q, q[::-1])

def expand_lift4_exact(a, d, u0, u1, u2, u3, mask):
    edge = (a, a + d, a + 2 * d)
    u = (u0, u1, u2, u3)
    pos = [u[i] for i in range(4) if mask & (1 << i)]
    neg = [u[i] for i in range(4) if not (mask & (1 << i))]
    tot = Counter()
    for r in range(len(neg) + 1):
        for part in combinations(neg, r):
            sites = pos + list(part)
            c = (-1) ** r
            k0 = canonical5(sites)
            if k0 is not None:
                tot[k0] += 2 * c
            for v in edge:
                k1 = canonical5(sites + [v])
                if k1 is not None:
                    tot[k1] -= c
    return {k: v for k, v in tot.items() if v != 0}

def exact_rational_solve(raw_rows):
    # First inspect float weights + expand exact columns
    specs = [tuple(row[1:]) for row in raw_rows]
    fweights = [row[0] for row in raw_rows]
    cols = [expand_lift4_exact(*sp) for sp in specs]
    all_keys = sorted(set(k for col in cols for k in col if k not in ((), (0,))))
    print(f"Active lifts: {len(specs)}, touched non-trivial canonical patterns: {len(all_keys)}")

    # Compute float residuals on each pattern to identify which patterns are tight (== 0) vs strictly slack (< 0)!
    tight_keys = []
    slack_keys = []
    for k in all_keys:
        s = sum(fweights[i] * cols[i].get(k, 0) for i in range(len(specs)))
        if abs(s) < 1e-6:
            tight_keys.append(k)
        else:
            slack_keys.append((k, s))
    print(f"Tight patterns (==0): {len(tight_keys)}, Strictly negative slack patterns: {len(slack_keys)}")
    for k, s in slack_keys[:10]:
        print(f"  slack {k}: {s:.6f}")

    # Solve exact linear system over Q:
    #   sum_i (-col[i][(0,)]) * w_i = 1
    #   sum_i col[i][k] * w_i = 0   for all k in tight_keys
    # Using exact Fraction RREF! If underdetermined (nullspace > 0), pick particular solution closest to fweights
    # (or even simpler: drop redundant columns if m > rank, or solve with free vars = rationalized fweights!)
    n_vars = len(specs)
    rows = []
    # Equation 0: slope = 1
    rows.append([Fraction(-cols[i].get((0,), 0)) for i in range(n_vars)] + [Fraction(1)])
    for k in tight_keys:
        rows.append([Fraction(cols[i].get(k, 0)) for i in range(n_vars)] + [Fraction(0)])

    # Exact Gauss-Jordan RREF
    m = len(rows)
    piv_cols = []
    r = 0
    for c in range(n_vars):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = Fraction(1) / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(n_vars + 1)]
        piv_cols.append(c)
        r += 1

    # Check consistency
    for i in range(r, m):
        if rows[i][n_vars] != 0:
            raise RuntimeError(f"Inconsistent tight system at row {i}: rhs={rows[i][n_vars]}")

    free_cols = [c for c in range(n_vars) if c not in piv_cols]
    print(f"RREF rank = {r}, n_vars = {n_vars}, free vars = {len(free_cols)}")

    # Assign free variables to simple rational approximations of fweights (try denom 1, 2, 10, 100, 1000, 10000)
    w_exact = None
    for max_den in [1, 10, 100, 1000, 10000, 1000000]:
        w = [Fraction(0)] * n_vars
        for fc in free_cols:
            w[fc] = Fraction(fweights[fc]).limit_denominator(max_den)
        for idx, pc in enumerate(piv_cols):
            val = rows[idx][n_vars] - sum(rows[idx][fc] * w[fc] for fc in free_cols)
            w[pc] = val
        if all(x >= 0 for x in w):
            # Also check all slack keys are <= 0!
            ok_slack = True
            for k, _ in slack_keys:
                s = sum(w[i] * cols[i].get(k, 0) for i in range(n_vars))
                if s > 0:
                    ok_slack = False
                    break
            if ok_slack:
                w_exact = w
                print(f"EXACT NON-NEGATIVE RATIONAL DUAL FOUND (free max_den={max_den})!")
                break
    if w_exact is None:
        raise RuntimeError("Could not find non-negative exact dual from free var rounding!")

    # Clear denominators to exact positive integers!
    nz_indices = [i for i in range(n_vars) if w_exact[i] > 0]
    L = 1
    for i in nz_indices:
        L = lcm(L, w_exact[i].denominator)
    int_weights = [int(w_exact[i] * L) for i in nz_indices]
    G = gcd(*int_weights)
    int_weights = [x // G for x in int_weights]
    final_rows = [[int_weights[j], *specs[nz_indices[j]]] for j in range(len(nz_indices))]

    # INDEPENDENT EXACT CHECK FROM SCRATCH!
    tot = Counter()
    max_site = 0
    for row in final_rows:
        wt, a, d, u0, u1, u2, u3, mask = row
        assert wt > 0 and d > 0 and 0 <= u0 < u1 < u2 < u3 and 0 <= mask < 16
        max_site = max(max_site, a + 2 * d, u3)
        col = expand_lift4_exact(a, d, u0, u1, u2, u3, mask)
        for k, v in col.items():
            tot[k] += wt * v
    const_val = tot.pop((), 0)
    slope_val = -tot.pop((0,), 0)
    residues = {k: v for k, v in tot.items() if v != 0}
    assert slope_val > 0, f"slope <= 0: {slope_val}"
    assert all(v < 0 for v in residues.values()), f"POSITIVE RESIDUE FOUND: {residues}"
    bound = Fraction(const_val, slope_val)
    print(f"\n*** 100% EXACT INTEGER SA_4 DUAL VERIFIED! ***")
    print(f"  Lifts: {len(final_rows)}, Max site W = {max_site}")
    print(f"  Sum = {const_val} - {slope_val} * a + ({len(residues)} strictly negative residue terms)")
    print(f"  EXACT SA_4 UPPER BOUND = {bound} = {float(bound):.12f}")
    print(f"  vs SA_3 LOWER BOUND (Angle14) = 952/2475 = {952/2475:.12f}")
    print(f"  STRICT GAP SA_3_LB - SA_4_UB = {Fraction(952, 2475) - bound} = {float(Fraction(952, 2475) - bound):.12f}")
    return final_rows, const_val, slope_val, residues, bound

if __name__ == "__main__":
    raw = json.loads((ROOT / "sa4_dual_W10.json").read_text())
    final_rows, c, s, res, b = exact_rational_solve(raw)
    out = {
        "width": 10,
        "num_lifts": len(final_rows),
        "constant": c,
        "slope": s,
        "bound_num": b.numerator,
        "bound_den": b.denominator,
        "num_neg_residues": len(res),
        "rows": final_rows,
    }
    (ROOT / "sa4_exact_cert_W10.json").write_text(json.dumps(out, indent=2))
    print("Saved exact certificate to sa4_exact_cert_W10.json")
