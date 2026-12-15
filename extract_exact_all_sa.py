#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Exact Integer/Rational Dual Extractor & Verifier for General (k, r) Sherali-Adams Certificates:
  - dual_sa4_h3_W12.json (k=3, r=4, W=12 -> targeting ~0.3547 vs prior 63/166 = 0.3795!)
  - dual_sa3_h4_W12.json (k=4, r=3, W=12 -> targeting ~0.5438 vs prior 2589/4642 = 0.5577!)
  - sa4_exact_cert_W10.json (k=3, r=4, W=10 -> already 4/11 = 0.363636!)
  - dual_sa5_h3_W10.json (k=3, r=5, W=10 -> 4/11!)
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent

def has_kap(s, k):
    m = len(s)
    if m < k:
        return False
    sset = set(s)
    for i in range(m):
        for j in range(i + 1, m):
            d = s[j] - s[i]
            if all(s[i] + t * d in sset for t in range(2, k)):
                return True
    return False

def canonical_k(sites, k):
    s = sorted(set(sites))
    if len(s) == 0:
        return ()
    if len(s) == 1:
        return (0,)
    if has_kap(s, k):
        return None
    gaps = [v - u for u, v in zip(s, s[1:])]
    d = gcd(*gaps)
    q = tuple(x // d for x in gaps)
    return min(q, q[::-1])

def expand_gen_exact(k, r, a, d, u, mask):
    edge = tuple(a + t * d for t in range(k))
    pos = [u[i] for i in range(r) if mask & (1 << i)]
    neg = [u[i] for i in range(r) if not (mask & (1 << i))]
    tot = Counter()
    for sz in range(len(neg) + 1):
        for part in combinations(neg, sz):
            sites = pos + list(part)
            c = (-1) ** sz
            k0 = canonical_k(sites, k)
            if k0 is not None:
                tot[k0] += (k - 1) * c
            for v in edge:
                k1 = canonical_k(sites + [v], k)
                if k1 is not None:
                    tot[k1] -= c
    return {key: val for key, val in tot.items() if val != 0}

def exact_extract(json_path, k, r, out_name):
    print(f"\n=== Exact Rational Extraction: {json_path.name} (k={k}, r={r}) ===")
    raw = json.loads(json_path.read_text())
    fweights = [row[0] for row in raw]
    specs = [(row[1], row[2], tuple(row[3:3+r]), row[3+r]) for row in raw]
    cols = [expand_gen_exact(k, r, a, d, u, m) for (a, d, u, m) in specs]
    all_keys = sorted(set(key for col in cols for key in col if key not in ((), (0,))))
    tight_keys, slack_keys = [], []
    for key in all_keys:
        s = sum(fweights[i] * cols[i].get(key, 0) for i in range(len(specs)))
        if abs(s) < 1e-6:
            tight_keys.append(key)
        else:
            slack_keys.append((key, s))
    print(f"Lifts={len(specs)}, patterns={len(all_keys)}, tight={len(tight_keys)}, slack={len(slack_keys)}")

    n_vars = len(specs)
    rows = [[Fraction(-cols[i].get((0,), 0)) for i in range(n_vars)] + [Fraction(1)]]
    for key in tight_keys:
        rows.append([Fraction(cols[i].get(key, 0)) for i in range(n_vars)] + [Fraction(0)])

    m = len(rows)
    piv_cols = []
    rr = 0
    for c in range(n_vars):
        piv = None
        for i in range(rr, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[rr], rows[piv] = rows[piv], rows[rr]
        inv = Fraction(1) / rows[rr][c]
        rows[rr] = [x * inv for x in rows[rr]]
        for i in range(m):
            if i != rr and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][j] - fac * rows[rr][j] for j in range(n_vars + 1)]
        piv_cols.append(c)
        rr += 1
    for i in range(rr, m):
        if rows[i][n_vars] != 0:
            raise RuntimeError(f"Inconsistent tight system at row {i}")
    free_cols = [c for c in range(n_vars) if c not in piv_cols]
    print(f"RREF rank={rr}, n_vars={n_vars}, free={len(free_cols)}")

    w_exact = None
    for max_den in [1, 10, 100, 1000, 10000, 1000000]:
        w = [Fraction(0)] * n_vars
        for fc in free_cols:
            w[fc] = Fraction(fweights[fc]).limit_denominator(max_den)
        for idx, pc in enumerate(piv_cols):
            w[pc] = rows[idx][n_vars] - sum(rows[idx][fc] * w[fc] for fc in free_cols)
        if all(x >= 0 for x in w):
            if all(sum(w[i] * cols[i].get(key, 0) for i in range(n_vars)) <= 0 for key, _ in slack_keys):
                w_exact = w
                break
    if w_exact is None:
        raise RuntimeError("No non-negative exact rational dual found!")

    nz = [i for i in range(n_vars) if w_exact[i] > 0]
    L = 1
    for i in nz:
        L = lcm(L, w_exact[i].denominator)
    iw = [int(w_exact[i] * L) for i in nz]
    G = gcd(*iw)
    iw = [x // G for x in iw]

    # Full independent scratch verification!
    tot = Counter()
    max_site = 0
    final_rows = []
    for j, i in enumerate(nz):
        a, d, u, mask = specs[i]
        wt = iw[j]
        assert wt > 0 and d > 0
        max_site = max(max_site, a + (k - 1) * d, max(u))
        for key, val in expand_gen_exact(k, r, a, d, u, mask).items():
            tot[key] += wt * val
        final_rows.append([wt, a, d, *u, mask])
    c_val = tot.pop((), 0)
    s_val = -tot.pop((0,), 0)
    res = {key: val for key, val in tot.items() if val != 0}
    assert s_val > 0
    assert all(val < 0 for val in res.values()), f"Positive residue: {res}"
    b = Fraction(c_val, s_val)
    print(f"  EXACT VERIFIED: {len(final_rows)} lifts, W={max_site}, {c_val}/{s_val} = {b} = {float(b):.12f}, neg_residues={len(res)}")
    out = {
        "k": k, "r": r, "width": max_site, "num_lifts": len(final_rows),
        "constant": c_val, "slope": s_val,
        "bound_num": b.numerator, "bound_den": b.denominator,
        "bound_float": float(b),
        "num_neg_residues": len(res),
        "rows": final_rows,
    }
    (ROOT / out_name).write_text(json.dumps(out, indent=2))

if __name__ == "__main__":
    exact_extract(ROOT / "dual_sa4_h3_W12.json", 3, 4, "exact_sa4_h3_W12.json")
    exact_extract(ROOT / "dual_sa3_h4_W12.json", 4, 3, "exact_sa3_h4_W12.json")
    exact_extract(ROOT / "dual_sa5_h3_W10.json", 3, 5, "exact_sa5_h3_W10.json")
    exact_extract(ROOT / "dual_sa4_h4_W10.json", 4, 4, "exact_sa4_h4_W10.json")
