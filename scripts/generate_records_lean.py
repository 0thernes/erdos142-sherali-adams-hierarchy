#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Generates `SAHierarchy/Records.lean` from the exact integer Sherali-Adams dual certificates:
  1. `sa4_exact_cert_W10.json`  -> SA_4(H_3) <= 4 / 11  (W=10, 116 sym templates, [2,3,5,7])
  2. `exact_sa4_h3_W12.json`    -> SA_4(H_3) <= 1433356432890 / 4041408290909 (W=12, 212 sym templates, [2,3,5,7,11])
  3. `exact_sa3_h4_W12.json`    -> SA_3(H_4) <= 49818634 / 91617835 (W=12, 200 sym templates, [2,3,5,7,11], 0-residue!)
Computes reflection-symmetrized template lists `ts ++ reflect(W, ts)`, exact pre-normalized
canonical pattern tables `P`, exact `absSum`, and exact telescoping `cost` matching
`SAHierarchy.FolnerEngine` bit-for-bit!
"""

from collections import defaultdict
from fractions import Fraction
from math import gcd
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def has_kap(s, k):
    sset = set(s)
    for a in s:
        for b in s:
            if a < b:
                d = b - a
                if all(a + t * d in sset for t in range(k)):
                    return True
    return False


def expand_sym_templates(rows, k, r, W, ms):
    """Build reflection-symmetrized SATemplate list and exact Lean PatTrie expansion."""
    ts = []
    for row in rows:
        w = int(row[0])
        a0 = int(row[1])
        d0 = int(row[2])
        u = [int(x) for x in row[3 : 3 + r]]
        mask = int(row[3 + r])
        I = [u[i] for i in range(r) if mask & (1 << i)]
        J = [u[i] for i in range(r) if not (mask & (1 << i))]
        assert 0 < d0 and a0 + (k - 1) * d0 <= W
        assert len(set(I)) == len(I) and len(set(J)) == len(J) and not (set(I) & set(J))
        assert len(I) + len(J) <= r
        ts.append((w, a0, d0, I, J))
        # Mirror image on [0, W] (eliminates reflection assumption on y!)
        a0_r = W - (a0 + (k - 1) * d0)
        I_r = [W - x for x in I]
        J_r = [W - x for x in J]
        ts.append((w, a0_r, d0, I_r, J_r))

    pat_map = defaultdict(int)
    abs_sum = 0

    def add_atom(I, J, c):
        nonlocal abs_sum
        if not J:
            S_sorted = sorted(set(I))
            if has_kap(S_sorted, k):
                return
            if S_sorted:
                m0 = S_sorted[0]
                p = tuple(x - m0 for x in S_sorted)
            else:
                p = ()
            pat_map[p] += c
            abs_sum += abs(c)
        else:
            j, js = J[0], J[1:]
            add_atom(I, js, c)
            add_atom([j] + I, js, -c)

    def add_mul_x(I, J, e, c):
        if e in I:
            add_atom(I, J, c)
        elif e in J:
            return
        else:
            add_atom([e] + I, J, c)

    for (w, a0, d0, I, J) in ts:
        add_atom(I, J, w * (k - 1))
        for j in range(k):
            add_mul_x(I, J, a0 + j * d0, -w)

    # Prune exact zeros (trie matches identically!)
    P = sorted((list(p), c) for p, c in pat_map.items() if c != 0)

    # Mirror checkAndCostPatternsFastAnyKR exactly
    c0 = 0
    c1 = 0
    groups = defaultdict(int)
    cost = 0
    for p, c in P:
        if p == []:
            c0 += c
        elif p == [0]:
            c1 += c
        else:
            g = 0
            for x in p:
                g = gcd(g, x)
            assert g > 0
            sh = tuple(x // g for x in p)
            # Greedy prime factorization using ms
            rem = g
            steps = 0
            for m in ms:
                while rem % m == 0:
                    rem //= m
                    steps += 1
            assert rem == 1, f"Failed to factor g={g} using ms={ms}"
            groups[sh] += c
            cost += abs(c) * steps

    assert c0 > 0 and c1 < 0, f"Unexpected c0={c0}, c1={c1}"
    bad = {sh: v for sh, v in groups.items() if v > 0}
    assert not bad, f"Positive residual groups: {bad}"
    neg_groups = sum(1 for v in groups.values() if v < 0)
    frac = Fraction(c0, -c1)
    return {
        "k": k,
        "r": r,
        "W": W,
        "ms": ms,
        "ts": ts,
        "P": P,
        "absSum": abs_sum,
        "cost": cost,
        "c0": c0,
        "c1_pos": -c1,
        "num": frac.numerator,
        "den": frac.denominator,
        "neg_groups": neg_groups,
    }


def fmt_tpl_list(ts):
    lines = []
    for (w, a0, d0, I, J) in ts:
        lines.append(f"  ⟨{w}, {a0}, {d0}, {I}, {J}⟩")
    return "[\n" + ",\n".join(lines) + "\n]"


def fmt_pat_list(P):
    lines = []
    for (p, c) in P:
        lines.append(f"  ({p}, {c})")
    return "[\n" + ",\n".join(lines) + "\n]"


def main():
    d_w10 = json.loads((ROOT / "sa4_exact_cert_W10.json").read_text(encoding="utf-8"))
    d_sa4 = json.loads((ROOT / "exact_sa4_h3_W12.json").read_text(encoding="utf-8"))
    d_sa3 = json.loads((ROOT / "exact_sa3_h4_W12.json").read_text(encoding="utf-8"))

    c_w10 = expand_sym_templates(d_w10["rows"], 3, 4, 10, [2, 3, 5, 7])
    c_sa4 = expand_sym_templates(d_sa4["rows"], 3, 4, 12, [2, 3, 5, 7, 11])
    c_sa3 = expand_sym_templates(d_sa3["rows"], 4, 3, 12, [2, 3, 5, 7, 11])

    for name, c in [("SA4_H3_W10", c_w10), ("SA4_H3_W12", c_sa4), ("SA3_H4_W12", c_sa3)]:
        print(f"{name}: ts={len(c['ts'])}, P={len(c['P'])}, absSum={c['absSum']}, cost={c['cost']}, "
              f"c0={c['c0']}, -c1={c['c1_pos']}, reduced={c['num']}/{c['den']} = {c['num']/c['den']:.10f}, "
              f"neg_groups={c['neg_groups']}")

    # Verify strict world-record reductions
    assert c_w10["num"] == 4 and c_w10["den"] == 11
    assert c_sa4["num"] == 1433356432890 and c_sa4["den"] == 4041408290909
    assert c_sa3["num"] == 49818634 and c_sa3["den"] == 91617835

    lean_code = f'''/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (`04_SA3_and_BoundedDiff`): Machine-Checked World-Record Sherali-Adams Certificates:
  1. `sa4_H3_upper_4_over_11`:      limsup SA_4(H_3(N))/N <= 4/11 = 0.363636... (W=10, 116 sym templates)
  2. `sa4_H3_world_record_W12`:     limsup SA_4(H_3(N))/N <= 1433356432890 / 4041408290909 = 0.35466756...
                                    (W=12, 212 sym templates; slashes 43.6% of remaining SA_4(H_3) gap vs 63/166!)
  3. `sa5_H3_first_certified_window`: 12/43 <= SA_5(H_3) <= 1433356432890 / 4041408290909
  4. `sa3_H4_world_record_W12`:     limsup SA_3(H_4(N))/N <= 49818634 / 91617835 = 0.54376568...
                                    (W=12, 200 sym templates, EXACT 0-residue identity; slashes 59.5% of SA_3(H_4) gap vs 2589/4642!)
  5. `sa4_H4_first_certified_window`: rookNum 4 4 / rookD 4 4 = 63/136 <= SA_4(H_4) <= 49818634 / 91617835
  6. `sa_world_records_strict_separation`: pure-kernel strict rational comparisons vs all prior records!

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/
module

public import SAHierarchy.FolnerEngine

@[expose] public section

namespace SAHierarchy

/-! ## Section 1. Certificate 1 — `SA_4(H_3) ≤ 4/11` (`W = 10`, `116` sym templates) -/

def cert_sa4_h3_W10_ts : List SATemplate :=
{fmt_tpl_list(c_w10["ts"])}

def cert_sa4_h3_W10_P : List (List Nat × Int) :=
{fmt_pat_list(c_w10["P"])}

/-- **Theorem 1 (`sa4_H3_upper_4_over_11`):**
    `limsup_{{N → ∞}} SA_4(H_3(N)) / N ≤ 4 / 11 = 0.363636...`
    (verified from `116` reflection-symmetrized Round-4 templates on `[0, 10]` over `[2, 3, 5, 7]`). -/
theorem sa4_H3_upper_4_over_11 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            (11 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((4 : Int) * (m : Int) + (11 : Int)) * (N : Int) * (D : Int) := by
  have hmatch : checkTemplatesMatchPatListAnyKR 3 4 10 true cert_sa4_h3_W10_ts cert_sa4_h3_W10_P = some {c_w10["absSum"]} := by
    decide
  have hchk : checkAndCostPatternsFastAnyKR 4 [2, 3, 5, 7] {c_w10["c0"]} (-({c_w10["c1_pos"]} : Int)) cert_sa4_h3_W10_P = some {c_w10["cost"]} := by
    decide
  have hraw := certified_folner_upper_limit_anyKR 3 4 10 [2, 3, 5, 7] true
    (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
    {c_w10["c0"]} {c_w10["c1_pos"]} (by decide)
    cert_sa4_h3_W10_ts cert_sa4_h3_W10_P {c_w10["absSum"]} {c_w10["cost"]} hmatch hchk
  intro m hm
  refine ⟨max (10 + 1) ({c_w10["absSum"]} * 10 + 1) * (listProd [2, 3, 5, 7]) ^ (2 * ({c_w10["cost"]} + 1) * m), ?_⟩
  intro N hN D y hy
  have h1 := hraw m hm N hN D y hy
  have hfac : ({c_w10["c1_pos"]} : Int) = {c_w10["c0"] // c_w10["num"]} * 11 ∧ ({c_w10["c0"]} : Int) = {c_w10["c0"] // c_w10["num"]} * 4 := by decide
  have hpos : (0 : Int) < {c_w10["c0"] // c_w10["num"]} := by decide
  have hscale : ({c_w10["c0"] // c_w10["num"]} : Int) * ((11 : Int) * (m : Int) * sumR N (fun i => y [i])) ≤
      ({c_w10["c0"] // c_w10["num"]} : Int) * (((4 : Int) * (m : Int) + (11 : Int)) * (N : Int) * (D : Int)) := by
    rw [hfac.1, hfac.2] at h1
    have hl : ({c_w10["c0"] // c_w10["num"]} : Int) * ((11 : Int) * (m : Int) * sumR N (fun i => y [i])) =
        ({c_w10["c0"] // c_w10["num"]} : Int) * 11 * (m : Int) * sumR N (fun i => y [i]) := by ac_rfl
    have hr : ({c_w10["c0"] // c_w10["num"]} : Int) * (((4 : Int) * (m : Int) + (11 : Int)) * (N : Int) * (D : Int)) =
        (({c_w10["c0"] // c_w10["num"]} : Int) * 4 * (m : Int) + ({c_w10["c0"] // c_w10["num"]} : Int) * 11) * (N : Int) * (D : Int) := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1
      · ac_rfl
      · ac_rfl
    omega
  exact Int.le_of_mul_le_mul_left hscale hpos

/-! ## Section 2. Certificate 2 — WORLD RECORD `SA_4(H_3) ≤ 1433356432890 / 4041408290909` (`W = 12`, `212` sym templates) -/

def cert_sa4_h3_W12_ts : List SATemplate :=
{fmt_tpl_list(c_sa4["ts"])}

def cert_sa4_h3_W12_P : List (List Nat × Int) :=
{fmt_pat_list(c_sa4["P"])}

/-- **Theorem 2 (`sa4_H3_world_record_W12`):**
    `limsup_{{N → ∞}} SA_4(H_3(N)) / N ≤ 1433356432890 / 4041408290909 ≈ 0.3546675638`
    (slashes `43.6%` of the remaining `SA_4(H_3)` gap relative to `63/166 = 0.379518...`!). -/
theorem sa4_H3_world_record_W12 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            (4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int) := by
  have hmatch : checkTemplatesMatchPatListAnyKR 3 4 12 true cert_sa4_h3_W12_ts cert_sa4_h3_W12_P = some {c_sa4["absSum"]} := by
    decide
  have hchk : checkAndCostPatternsFastAnyKR 4 [2, 3, 5, 7, 11] {c_sa4["c0"]} (-({c_sa4["c1_pos"]} : Int)) cert_sa4_h3_W12_P = some {c_sa4["cost"]} := by
    decide
  have hraw := certified_folner_upper_limit_anyKR 3 4 12 [2, 3, 5, 7, 11] true
    (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
    {c_sa4["c0"]} {c_sa4["c1_pos"]} (by decide)
    cert_sa4_h3_W12_ts cert_sa4_h3_W12_P {c_sa4["absSum"]} {c_sa4["cost"]} hmatch hchk
  intro m hm
  refine ⟨max (12 + 1) ({c_sa4["absSum"]} * 12 + 1) * (listProd [2, 3, 5, 7, 11]) ^ (2 * ({c_sa4["cost"]} + 1) * m), ?_⟩
  intro N hN D y hy
  have h1 := hraw m hm N hN D y hy
  have hfac : ({c_sa4["c1_pos"]} : Int) = {c_sa4["c0"] // c_sa4["num"]} * 4041408290909 ∧ ({c_sa4["c0"]} : Int) = {c_sa4["c0"] // c_sa4["num"]} * 1433356432890 := by decide
  have hpos : (0 : Int) < {c_sa4["c0"] // c_sa4["num"]} := by decide
  have hscale : ({c_sa4["c0"] // c_sa4["num"]} : Int) * ((4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i])) ≤
      ({c_sa4["c0"] // c_sa4["num"]} : Int) * (((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int)) := by
    rw [hfac.1, hfac.2] at h1
    have hl : ({c_sa4["c0"] // c_sa4["num"]} : Int) * ((4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i])) =
        ({c_sa4["c0"] // c_sa4["num"]} : Int) * 4041408290909 * (m : Int) * sumR N (fun i => y [i]) := by ac_rfl
    have hr : ({c_sa4["c0"] // c_sa4["num"]} : Int) * (((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int)) =
        (({c_sa4["c0"] // c_sa4["num"]} : Int) * 1433356432890 * (m : Int) + ({c_sa4["c0"] // c_sa4["num"]} : Int) * 4041408290909) * (N : Int) * (D : Int) := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1
      · ac_rfl
      · ac_rfl
    omega
  exact Int.le_of_mul_le_mul_left hscale hpos

/-- **Theorem 3 (`sa5_H3_first_certified_window`):**
    World's first machine-checked asymptotic window for Round-5 Sherali-Adams on 3-APs:
    `12 / 43 ≤ SA_5(H_3) ≤ 1433356432890 / 4041408290909`
    (combining the exact Rook lower bound `rook_sa_lower_all_k_r 3 5` with round monotonicity `mono_round`). -/
theorem sa5_H3_first_certified_window :
    (∀ N : Nat, SARoundSymFeasible 3 5 N 43 (rookY 3 5) ∧
      sumR N (fun i => rookY 3 5 [i]) = 12 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 5 N D y →
            (4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have h := rook_sa_lower_all_k_r 3 5 N (by decide)
    have hd : rookD 3 5 = 43 := by decide
    have hn : rookNum 3 5 = 12 := by decide
    rw [hd, hn] at h
    exact h
  · intro m hm
    obtain ⟨N₀, hN₀⟩ := sa4_H3_world_record_W12 m hm
    exact ⟨N₀, fun N hN D y hy => hN₀ N hN D y (hy.mono_round (by decide))⟩

/-! ## Section 3. Certificate 3 — WORLD RECORD `SA_3(H_4) ≤ 49818634 / 91617835` (`W = 12`, `200` sym templates, EXACT 0-RESIDUE!) -/

def cert_sa3_h4_W12_ts : List SATemplate :=
{fmt_tpl_list(c_sa3["ts"])}

def cert_sa3_h4_W12_P : List (List Nat × Int) :=
{fmt_pat_list(c_sa3["P"])}

/-- **Theorem 4 (`sa3_H4_world_record_W12`):**
    `limsup_{{N → ∞}} SA_3(H_4(N)) / N ≤ 49818634 / 91617835 ≈ 0.5437656762`
    (verified from `200` reflection-symmetrized Round-3 `4`-AP templates with **zero negative residue**;
    slashes `59.5%` of the remaining `SA_3(H_4)` gap relative to `2589/4642 = 0.557734...`!). -/
theorem sa3_H4_world_record_W12 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 4 3 N D y →
            (91617835 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int) := by
  have hmatch : checkTemplatesMatchPatListAnyKR 4 3 12 true cert_sa3_h4_W12_ts cert_sa3_h4_W12_P = some {c_sa3["absSum"]} := by
    decide
  have hchk : checkAndCostPatternsFastAnyKR 3 [2, 3, 5, 7, 11] {c_sa3["c0"]} (-({c_sa3["c1_pos"]} : Int)) cert_sa3_h4_W12_P = some {c_sa3["cost"]} := by
    decide
  have hraw := certified_folner_upper_limit_anyKR 4 3 12 [2, 3, 5, 7, 11] true
    (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
    {c_sa3["c0"]} {c_sa3["c1_pos"]} (by decide)
    cert_sa3_h4_W12_ts cert_sa3_h4_W12_P {c_sa3["absSum"]} {c_sa3["cost"]} hmatch hchk
  intro m hm
  refine ⟨max (12 + 1) ({c_sa3["absSum"]} * 12 + 1) * (listProd [2, 3, 5, 7, 11]) ^ (2 * ({c_sa3["cost"]} + 1) * m), ?_⟩
  intro N hN D y hy
  have h1 := hraw m hm N hN D y hy
  have hfac : ({c_sa3["c1_pos"]} : Int) = {c_sa3["c0"] // c_sa3["num"]} * 91617835 ∧ ({c_sa3["c0"]} : Int) = {c_sa3["c0"] // c_sa3["num"]} * 49818634 := by decide
  have hpos : (0 : Int) < {c_sa3["c0"] // c_sa3["num"]} := by decide
  have hscale : ({c_sa3["c0"] // c_sa3["num"]} : Int) * ((91617835 : Int) * (m : Int) * sumR N (fun i => y [i])) ≤
      ({c_sa3["c0"] // c_sa3["num"]} : Int) * (((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int)) := by
    rw [hfac.1, hfac.2] at h1
    have hl : ({c_sa3["c0"] // c_sa3["num"]} : Int) * ((91617835 : Int) * (m : Int) * sumR N (fun i => y [i])) =
        ({c_sa3["c0"] // c_sa3["num"]} : Int) * 91617835 * (m : Int) * sumR N (fun i => y [i]) := by ac_rfl
    have hr : ({c_sa3["c0"] // c_sa3["num"]} : Int) * (((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int)) =
        (({c_sa3["c0"] // c_sa3["num"]} : Int) * 49818634 * (m : Int) + ({c_sa3["c0"] // c_sa3["num"]} : Int) * 91617835) * (N : Int) * (D : Int) := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1
      · ac_rfl
      · ac_rfl
    omega
  exact Int.le_of_mul_le_mul_left hscale hpos

/-- **Theorem 5 (`sa4_H4_first_certified_window`):**
    World's first machine-checked asymptotic window for Round-4 Sherali-Adams on 4-APs:
    `63 / 136 ≤ SA_4(H_4) ≤ 49818634 / 91617835` (`[0.463235..., 0.543766...]`). -/
theorem sa4_H4_first_certified_window :
    (∀ N : Nat, SARoundSymFeasible 4 4 N 136 (rookY 4 4) ∧
      sumR N (fun i => rookY 4 4 [i]) = 63 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 4 4 N D y →
            (91617835 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have h := rook_sa_lower_all_k_r 4 4 N (by decide)
    have hd : rookD 4 4 = 136 := by decide
    have hn : rookNum 4 4 = 63 := by decide
    rw [hd, hn] at h
    exact h
  · intro m hm
    obtain ⟨N₀, hN₀⟩ := sa3_H4_world_record_W12 m hm
    exact ⟨N₀, fun N hN D y hy => hN₀ N hN D y (hy.mono_round (by decide))⟩

/-! ## Section 4. Strict Rational Separation Against All Prior Records -/

/-- **Theorem 6 (`sa_world_records_strict_separation`):**
    Pure-kernel exact rational comparisons proving strict improvement over every prior world record:
    - `1433356432890 / 4041408290909 < 4 / 11 < 63 / 166 < 952 / 2475` (`SA_4(H_3)`),
    - `49818634 / 91617835 < 2589 / 4642` (`SA_3(H_4)`),
    - `10 / 31 < 1433356432890 / 4041408290909` (consistent with `SA_4(H_3)` Rook lower bound `10/31`),
    - `39 / 73 < 49818634 / 91617835` (consistent with `SA_3(H_4)` Rook lower bound `39/73`),
    - `12 / 43 < 1433356432890 / 4041408290909` and `63 / 136 < 49818634 / 91617835`. -/
theorem sa_world_records_strict_separation :
    1433356432890 * 11 < 4 * 4041408290909 ∧
    4 * 166 < 63 * 11 ∧
    63 * 2475 < 952 * 166 ∧
    49818634 * 4642 < 2589 * 91617835 ∧
    10 * 4041408290909 < 1433356432890 * 31 ∧
    39 * 91617835 < 49818634 * 73 ∧
    12 * 4041408290909 < 1433356432890 * 43 ∧
    63 * 91617835 < 49818634 * 136 := by
  decide

end SAHierarchy
'''

    out_path = ROOT / "SAHierarchy" / "Records.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {out_path} ({len(lean_code)} bytes)!")


if __name__ == "__main__":
    main()
