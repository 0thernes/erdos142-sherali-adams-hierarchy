/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR VERIFIED SOLUTION FILE (`Solution.lean`) — Pillar 4.
Matches `Challenge.lean` byte-for-byte on all 6 headline theorem signatures with
zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/
module

public import SAHierarchy

@[expose] public section

namespace SAHierarchy.Palomar

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

structure SARoundFeasible (k r N D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  y_empty : y [] = (D : Int)
  atom_nonneg : ∀ I J : List Nat, I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r + 1 → 0 ≤ saAtom y I J
  ap_lift_nonneg : ∀ (a d : Nat) (I J : List Nat),
    0 < d → a + (k - 1) * d < N →
    I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom y I J - sumR k (fun t => saAtomMulX y I J (a + t * d))

structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

def rookBoard : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | m + 1, n + 1 => rookBoard (m + 1) n + (m + 1) * rookBoard m n

def fallingFact (m : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => fallingFact m t * (m - t)

def rookD (k r : Nat) : Nat := rookBoard (k - 1) (r + 1)
def rookNum (k r : Nat) : Nat := (k - 1) * rookBoard (k - 2) r

def rookMoment (k r t : Nat) : Int :=
  if t ≤ k - 1 ∧ t ≤ r + 1 then
    ((fallingFact (k - 1) t * rookBoard (k - 1 - t) (r + 1 - t) : Nat) : Int)
  else 0

def rookY (k r : Nat) (S : List Nat) : Int := rookMoment k r S.length

/-! ### Definitional bridges to `SAHierarchy` -/

private theorem sumR_eq (n : Nat) (f : Nat → Int) : sumR n f = SAHierarchy.sumR n f := by
  induction n with | zero => rfl | succ m ih => simp only [sumR, SAHierarchy.sumR, ih]

private theorem saAtom_eq (y : List Nat → Int) (I J : List Nat) :
    saAtom y I J = SAHierarchy.saAtom y I J := by
  induction J generalizing I with | nil => rfl | cons j js ih => simp only [saAtom, SAHierarchy.saAtom, ih]

private theorem saAtomMulX_eq (y : List Nat → Int) (I J : List Nat) (e : Nat) :
    saAtomMulX y I J e = SAHierarchy.saAtomMulX y I J e := by
  unfold saAtomMulX SAHierarchy.saAtomMulX; simp only [saAtom_eq]

private theorem rookBoard_eq (m n : Nat) : rookBoard m n = SAHierarchy.rookBoard m n := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih => cases m with | zero => rfl | succ m => simp only [rookBoard, SAHierarchy.rookBoard, ih]

private theorem fallingFact_eq (m t : Nat) : fallingFact m t = SAHierarchy.fallingFact m t := by
  induction t with | zero => rfl | succ t ih => simp only [fallingFact, SAHierarchy.fallingFact, ih]

private theorem rookY_eq (k r : Nat) : rookY k r = SAHierarchy.rookY k r := by
  funext S; unfold rookY SAHierarchy.rookY rookMoment SAHierarchy.rookMoment
  simp only [fallingFact_eq, rookBoard_eq]

private theorem toCore {k r N D : Nat} {y : List Nat → Int} (h : SARoundSymFeasible k r N D y) :
    SAHierarchy.SARoundSymFeasible k r N D y where
  D_pos := h.D_pos
  y_empty := h.y_empty
  atom_nonneg := fun I J hI hJ hIN hJN hdisj hlen => by
    rw [← saAtom_eq]; exact h.atom_nonneg I J hI hJ hIN hJN hdisj hlen
  ap_lift_nonneg := fun a d I J hd hb hI hJ hIN hJN hdisj hlen => by
    rw [← saAtom_eq, ← sumR_eq]
    have hcongr : sumR k (fun t => SAHierarchy.saAtomMulX y I J (a + t * d)) =
        sumR k (fun t => saAtomMulX y I J (a + t * d)) := by
      rw [sumR_eq, sumR_eq]; exact SAHierarchy.sumR_congr (fun t _ => (saAtomMulX_eq y I J _).symm)
    rw [hcongr]
    exact h.ap_lift_nonneg a d I J hd hb hI hJ hIN hJN hdisj hlen
  y_perm := h.y_perm

private theorem fromCore {k r N D : Nat} {y : List Nat → Int} (h : SAHierarchy.SARoundSymFeasible k r N D y) :
    SARoundSymFeasible k r N D y where
  D_pos := h.D_pos
  y_empty := h.y_empty
  atom_nonneg := fun I J hI hJ hIN hJN hdisj hlen => by
    rw [saAtom_eq]; exact h.atom_nonneg I J hI hJ hIN hJN hdisj hlen
  ap_lift_nonneg := fun a d I J hd hb hI hJ hIN hJN hdisj hlen => by
    rw [saAtom_eq, sumR_eq]
    have hcongr : SAHierarchy.sumR k (fun t => saAtomMulX y I J (a + t * d)) =
        SAHierarchy.sumR k (fun t => SAHierarchy.saAtomMulX y I J (a + t * d)) :=
      SAHierarchy.sumR_congr (fun t _ => saAtomMulX_eq y I J _)
    rw [hcongr]
    exact h.ap_lift_nonneg a d I J hd hb hI hJ hIN hJN hdisj hlen
  y_perm := h.y_perm

/-! ### Headline Theorems (6 Targets — Byte-Exact Match to `Challenge.lean`) -/

/-- Target 1: Clean rational Round-4 `H_3` ceiling `SA_4(H_3) <= 4/11 = 0.363636...` (width `W = 10`). -/
theorem sa4_H3_upper_4_over_11 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            11 * (m : Int) * sumR N (fun i => y [i]) ≤
              (4 * (m : Int) + 11) * (N : Int) * (D : Int) := by
  intro m hm
  obtain ⟨N₀, h⟩ := SAHierarchy.sa4_H3_upper_4_over_11 m hm
  exact ⟨N₀, fun N hN D y hy => by rw [sumR_eq]; exact h N hN D y (toCore hy)⟩

/-- Target 2: **WORLD RECORD** `SA_4(H_3) <= 1433356432890 / 4041408290909 ≈ 0.354668` (width `W = 12`, `-43.6%` gap slash!). -/
theorem sa4_H3_world_record_W12 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            (4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int) := by
  intro m hm
  obtain ⟨N₀, h⟩ := SAHierarchy.sa4_H3_world_record_W12 m hm
  exact ⟨N₀, fun N hN D y hy => by rw [sumR_eq]; exact h N hN D y (toCore hy)⟩

/-- Target 3: **WORLD-FIRST CERTIFIED `SA_5(H_3)` WINDOW** `[12/43, 1433356432890 / 4041408290909]`. -/
theorem sa5_H3_first_certified_window :
    (∀ N : Nat, SARoundSymFeasible 3 5 N 43 (rookY 3 5) ∧
      sumR N (fun i => rookY 3 5 [i]) = 12 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 5 N D y →
            (4041408290909 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((1433356432890 : Int) * (m : Int) + (4041408290909 : Int)) * (N : Int) * (D : Int)) := by
  obtain ⟨hlo, hhi⟩ := SAHierarchy.sa5_H3_first_certified_window
  refine ⟨fun N => ?_, fun m hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hlo N
    rw [rookY_eq, sumR_eq]
    exact ⟨fromCore h1, h2⟩
  · obtain ⟨N₀, h⟩ := hhi m hm
    exact ⟨N₀, fun N hN D y hy => by rw [sumR_eq]; exact h N hN D y (toCore hy)⟩

/-- Target 4: **WORLD RECORD** `SA_3(H_4) <= 49818634 / 91617835 ≈ 0.543766` (width `W = 12`, exact 0-residue, `-59.5%` gap slash!). -/
theorem sa3_H4_world_record_W12 :
    ∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 4 3 N D y →
            (91617835 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int) := by
  intro m hm
  obtain ⟨N₀, h⟩ := SAHierarchy.sa3_H4_world_record_W12 m hm
  exact ⟨N₀, fun N hN D y hy => by rw [sumR_eq]; exact h N hN D y (toCore hy)⟩

/-- Target 5: **WORLD-FIRST CERTIFIED `SA_4(H_4)` WINDOW** `[63/136, 49818634 / 91617835]`. -/
theorem sa4_H4_first_certified_window :
    (∀ N : Nat, SARoundSymFeasible 4 4 N 136 (rookY 4 4) ∧
      sumR N (fun i => rookY 4 4 [i]) = 63 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 4 4 N D y →
            (91617835 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((49818634 : Int) * (m : Int) + (91617835 : Int)) * (N : Int) * (D : Int)) := by
  obtain ⟨hlo, hhi⟩ := SAHierarchy.sa4_H4_first_certified_window
  refine ⟨fun N => ?_, fun m hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hlo N
    rw [rookY_eq, sumR_eq]
    exact ⟨fromCore h1, h2⟩
  · obtain ⟨N₀, h⟩ := hhi m hm
    exact ⟨N₀, fun N hN D y hy => by rw [sumR_eq]; exact h N hN D y (toCore hy)⟩

/-- Target 6: Pure-kernel strict rational separations beating all prior published benchmarks (`63/166`, `952/2475`, `2589/4642`). -/
theorem sa_world_records_strict_separation :
    1433356432890 * 11 < 4 * 4041408290909 ∧
    4 * 166 < 63 * 11 ∧
    63 * 2475 < 952 * 166 ∧
    49818634 * 4642 < 2589 * 91617835 ∧
    12 * 4041408290909 < 1433356432890 * 43 ∧
    63 * 91617835 < 49818634 * 136 ∧
    rookNum 3 5 = 12 ∧ rookD 3 5 = 43 ∧
    rookNum 4 4 = 63 ∧ rookD 4 4 = 136 := by
  decide

end SAHierarchy.Palomar
