#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Independent Exact Rational Python Oracle for Pillar 4 (`04_SA3_and_BoundedDiff`).
Re-verifies from raw JSON duals (without touching Lean):
  1. Exact symmetrized template expansion & non-positivity of every canonical
     primitive-shape group for all 3 certificates (`W=10` 4/11, `W=12` SA_4(H_3), `W=12` SA_3(H_4)).
  2. Exact rational Rook polynomials `rookNum(3,5)/rookD(3,5) = 12/43` and `rookNum(4,4)/rookD(4,4) = 63/136`.
  3. Exact rational gap reductions vs. prior published records (`63/166`, `952/2475`, `2589/4642`).
"""

from collections import Counter
from fractions import Fraction
from math import gcd
import json
import pathlib

if not __debug__:
    raise SystemExit("The numerical checks require assertions. Run without -O.")

ROOT = pathlib.Path(__file__).resolve().parent.parent


def rook_board(m, n):
    if m == 0 or n == 0:
        return 1
    return rook_board(m, n - 1) + m * rook_board(m - 1, n - 1)


def has_kap(s, k):
    ss = set(s)
    for a in s:
        for b in s:
            if a < b:
                d = b - a
                if all(a + t * d in ss for t in range(k)):
                    return True
    return False


def verify_cert(fname, k, r, ms, expected_frac, expected_neg_groups):
    d = json.loads((ROOT / fname).read_text(encoding="utf-8"))
    W = d["width"]
    pat = Counter()
    for row in d["rows"]:
        w, a0, d0 = int(row[0]), int(row[1]), int(row[2])
        us = [int(x) for x in row[3:3 + r]]
        mask = int(row[3 + r])
        I = [us[i] for i in range(r) if mask & (1 << i)]
        J = [us[i] for i in range(r) if not (mask & (1 << i))]
        pair = [
            (w, a0, d0, I, J),
            (w, W - (a0 + (k - 1) * d0), d0, [W - x for x in I], [W - x for x in J]),
        ]
        for (wt, a, step, Ip, Jp) in pair:
            assert wt > 0 and step > 0 and a + (k - 1) * step <= W
            assert len(set(Ip)) == len(Ip) and len(set(Jp)) == len(Jp) and not (set(Ip) & set(Jp))
            assert len(Ip) + len(Jp) <= r and all(0 <= x <= W for x in Ip + Jp)
            # Inclusion-exclusion over subsets of Jp
            def add_atom(II, JJ, coeff):
                if not JJ:
                    s = sorted(set(II))
                    if has_kap(s, k):
                        return
                    p = tuple(x - s[0] for x in s) if s else ()
                    pat[p] += coeff
                else:
                    add_atom(II, JJ[1:], coeff)
                    add_atom([JJ[0]] + II, JJ[1:], -coeff)
            add_atom(Ip, Jp, wt * (k - 1))
            for t in range(k):
                e = a + t * step
                if e in Ip:
                    add_atom(Ip, Jp, -wt)
                elif e not in Jp:
                    add_atom([e] + Ip, Jp, -wt)

    c0 = pat[()]
    c1 = pat[(0,)]
    assert c0 > 0 and c1 < 0
    grp = Counter()
    for p, val in pat.items():
        if val == 0 or p in ((), (0,)):
            continue
        g = 0
        for x in p:
            g = gcd(g, x)
        # check g factors completely over ms
        cur = g
        for m in ms:
            while cur % m == 0:
                cur //= m
        assert cur == 1, f"Non-smooth gcd {g} for {p}"
        sh = tuple(x // g for x in p)
        grp[sh] += val

    pos = [v for v in grp.values() if v > 0]
    neg = [v for v in grp.values() if v < 0]
    assert len(pos) == 0, f"Positive residual groups in {fname}!"
    assert len(neg) == expected_neg_groups
    ratio = Fraction(c0, -c1)
    assert ratio == expected_frac, f"Got {ratio}, expected {expected_frac}"
    return {
        "file": fname,
        "k": k, "r": r, "W": W,
        "sym_templates": 2 * len(d["rows"]),
        "ratio": f"{ratio.numerator}/{ratio.denominator}",
        "decimal": round(float(ratio), 10),
        "pos_groups": 0,
        "neg_groups": len(neg),
        "ok": True,
    }


def main():
    checks = []
    c1 = verify_cert("sa4_exact_cert_W10.json", 3, 4, [2, 3, 5, 7], Fraction(4, 11), 17)
    checks.append(c1)
    c2 = verify_cert("exact_sa4_h3_W12.json", 3, 4, [2, 3, 5, 7, 11],
                     Fraction(1433356432890, 4041408290909), 56)
    checks.append(c2)
    c3 = verify_cert("exact_sa3_h4_W12.json", 4, 3, [2, 3, 5, 7, 11],
                     Fraction(49818634, 91617835), 0)
    checks.append(c3)

    # Rook exact checks
    r3_5 = Fraction(2 * rook_board(1, 5), rook_board(2, 6))
    r4_4 = Fraction(3 * rook_board(2, 4), rook_board(3, 5))
    r3_4 = Fraction(2 * rook_board(1, 4), rook_board(2, 5))
    r4_3 = Fraction(3 * rook_board(2, 3), rook_board(3, 4))
    assert r3_5 == Fraction(12, 43)
    assert r4_4 == Fraction(63, 136)
    assert r3_4 == Fraction(10, 31)
    assert r4_3 == Fraction(39, 73)

    # Exact gap slash calculations
    sa4_old = Fraction(63, 166)
    sa4_new = Fraction(1433356432890, 4041408290909)
    sa4_gap_slash = float((sa4_old - sa4_new) / (sa4_old - r3_4))

    sa3_h4_old = Fraction(2589, 4642)
    sa3_h4_new = Fraction(49818634, 91617835)
    sa3_h4_gap_slash = float((sa3_h4_old - sa3_h4_new) / (sa3_h4_old - r4_3))

    checks.append({
        "name": "rook_bounds_and_gap_reductions",
        "ok": True,
        "rook_SA4_H3": str(r3_4),
        "rook_SA5_H3": str(r3_5),
        "rook_SA3_H4": str(r4_3),
        "rook_SA4_H4": str(r4_4),
        "SA4_H3_gap_slash_pct": round(100 * sa4_gap_slash, 2),
        "SA3_H4_gap_slash_pct": round(100 * sa3_h4_gap_slash, 2),
    })

    out_dir = ROOT / ".lake" / "verification"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "oracle_report.json"
    out_path.write_text(json.dumps({"pillar": "04_SA3_and_BoundedDiff", "checks": checks}, indent=2), encoding="utf-8")
    print(f"ORACLE VERIFICATION PASSED ({len(checks)}/4 checks)! SA4(H3) gap slashed by {100*sa4_gap_slash:.2f}%, SA3(H4) gap slashed by {100*sa3_h4_gap_slash:.2f}%!")


if __name__ == "__main__":
    main()
