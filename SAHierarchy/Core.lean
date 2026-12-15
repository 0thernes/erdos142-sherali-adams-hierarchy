/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (`04_SA3_and_BoundedDiff`): Core Sherali-Adams Hierarchy Definitions,
Universal Round Monotonicity, General-`k` `k`-AP Vanishing (`y_contains_kap_zero`),
and Universal Rook-Placement Lower Bound (`rook_sa_lower_all_k_r`).
Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/
module

@[expose] public section

namespace SAHierarchy

/-! ## Section 1. Finite Integer Sums and Basic Arithmetic Helpers -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

theorem sumR_const_val (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumR_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumR_le_sumR {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumR_add (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumR, ih]
    omega

theorem pow_pos_of_pos {b : Nat} (hb : 1 ≤ b) (e : Nat) : 1 ≤ b ^ e := by
  induction e with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

theorem nodup_length_le_of_subset {L₁ L₂ : List Nat} (h1 : L₁.Nodup)
    (hsub : ∀ x, x ∈ L₁ → x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha_not : a ∉ xs := (List.nodup_cons.mp h1).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have ha_in : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    let L₂' := L₂.erase a
    have hsub' : ∀ x, x ∈ xs → x ∈ L₂' := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_ih : xs.length ≤ L₂'.length := ih hxs hsub'
    have hlen_er : L₂'.length + 1 = L₂.length := by
      have h : L₂'.length = L₂.length - 1 := List.length_erase_of_mem ha_in
      have hpos : 1 ≤ L₂.length := by cases L₂ with | nil => simp at ha_in | cons _ _ => simp
      omega
    simp only [List.length_cons]; omega

theorem nodup_length_eq_of_equiv {L₁ L₂ : List Nat} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁.length = L₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (heq x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (heq x).mpr hx))

theorem nodup_filter (p : Nat → Bool) : ∀ L : List Nat, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.filter_cons]
    have hxs := nodup_filter p xs (List.nodup_cons.mp hnd).2
    split
    · refine List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp hnd).1 (List.mem_filter.mp hm).1, hxs⟩
    · exact hxs

/-! ## Section 2. Round-`r` Sherali-Adams Feasibility & Round Monotonicity -/

/-- Inclusion-exclusion Sherali-Adams atom `E[∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)]`. -/
def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

/-- Multiply an atom by `x_e` using the Boolean idempotence laws `x_e^2 = x_e`, `x_e(1 - x_e) = 0`. -/
def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

/-- Full Round-`r` Sherali-Adams LP relaxation of the `k`-AP hypergraph `H_k(N)` scaled by `D > 0`. -/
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

/-- Permutation-invariant Round-`r` Sherali-Adams feasibility (set-function pseudo-distribution). -/
structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

/-- **Round Monotonicity:** Any Round-`r₂` Sherali-Adams feasible pseudo-distribution is
    automatically Round-`r₁` feasible whenever `r₁ ≤ r₂`. -/
theorem SARoundSymFeasible.mono_round {k r₁ r₂ N D : Nat} {y : List Nat → Int}
    (hr : r₁ ≤ r₂) (h : SARoundSymFeasible k r₂ N D y) :
    SARoundSymFeasible k r₁ N D y where
  D_pos := h.D_pos
  y_empty := h.y_empty
  atom_nonneg := fun I J hI hJ hIN hJN hdisj hlen =>
    h.atom_nonneg I J hI hJ hIN hJN hdisj (by omega)
  ap_lift_nonneg := fun a d I J hd hb hI hJ hIN hJN hdisj hlen =>
    h.ap_lift_nonneg a d I J hd hb hI hJ hIN hJN hdisj (by omega)
  y_perm := h.y_perm

theorem SARoundSymFeasible.y_nonneg {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1) :
    0 ≤ y L := by
  have ha := h.atom_nonneg L [] hnd List.nodup_nil hlt (by simp) (by simp) (by simpa using hlen)
  simpa [saAtom] using ha

theorem SARoundSymFeasible.y_cons_le {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {e : Nat} {L : List Nat}
    (hnd : (e :: L).Nodup) (hlt : ∀ x ∈ (e :: L), x < N) (hlen : (e :: L).length ≤ r + 1) :
    y (e :: L) ≤ y L := by
  have he_not : e ∉ L := (List.nodup_cons.mp hnd).1
  have hL_nd : L.Nodup := (List.nodup_cons.mp hnd).2
  have he_lt : e < N := hlt e (List.mem_cons_self ..)
  have hL_lt : ∀ x ∈ L, x < N := fun x hx => hlt x (List.mem_cons_of_mem e hx)
  have hdisj : ∀ x ∈ L, x ∉ ([e] : List Nat) := by
    intro x hx hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact he_not (hmem ▸ hx)
  have hlen' : L.length + ([e] : List Nat).length ≤ r + 1 := by
    simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
  have he_nd : ([e] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have ha := h.atom_nonneg L [e] hL_nd he_nd hL_lt
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx]; exact he_lt) hdisj hlen'
  simp only [saAtom] at ha
  omega

theorem SARoundSymFeasible.y_le_D {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) :
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ r + 1 → y L ≤ (D : Int) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    rw [h.y_empty]
    exact Int.le_refl _
  | cons e xs ih =>
    intro hnd hlt hlen
    have h1 := h.y_cons_le hnd hlt hlen
    have h2 := ih (List.nodup_cons.mp hnd).2
      (fun x hx => hlt x (List.mem_cons_of_mem e hx))
      (by simp only [List.length_cons] at hlen; omega)
    omega

/-! ## Section 3. General-`k` Hyperedge Vanishing (`y_contains_kap_zero` for ALL `k ≥ 2, k - 1 ≤ r`) -/

/-- List `[a + (m-1)*d, ..., a + d, a]` of the first `m` terms of an arithmetic progression. -/
def apList (a d : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => (a + m * d) :: apList a d m

theorem apList_length (a d : Nat) : ∀ m : Nat, (apList a d m).length = m
  | 0 => rfl
  | m + 1 => by simp only [apList, List.length_cons, apList_length a d m]

theorem mem_apList (a d : Nat) : ∀ (m x : Nat), x ∈ apList a d m ↔ ∃ t, t < m ∧ x = a + t * d
  | 0, x => by simp [apList]
  | m + 1, x => by
    simp only [apList, List.mem_cons, mem_apList a d m x]
    constructor
    · intro h
      rcases h with heq | ⟨t, ht, heq⟩
      · exact ⟨m, Nat.lt_succ_self m, heq⟩
      · exact ⟨t, Nat.lt_succ_of_lt ht, heq⟩
    · intro ⟨t, ht, heq⟩
      by_cases htm : t = m
      · exact Or.inl (htm ▸ heq)
      · exact Or.inr ⟨t, by omega, heq⟩

theorem apList_nodup {a d : Nat} (hd : 0 < d) : ∀ m : Nat, (apList a d m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    simp only [apList, List.nodup_cons]
    refine ⟨?_, apList_nodup hd m⟩
    intro hm
    obtain ⟨t, ht, heq⟩ := (mem_apList a d m _).mp hm
    have hmul : m * d = t * d := by omega
    have := Nat.eq_of_mul_eq_mul_right hd hmul
    omega

/-- **General-`k` Exact `k`-AP Vanishing:** For EVERY `k ≥ 2` and EVERY round `r ≥ k - 1`,
    every `k`-term arithmetic progression has `y(apList a d k) = 0`. -/
theorem SARoundSymFeasible.y_kap_zero {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hk : 2 ≤ k) (hr : k - 1 ≤ r)
    {a d : Nat} (hd : 0 < d) (hbound : a + (k - 1) * d < N) :
    y (apList a d k) = 0 := by
  let I := apList a d (k - 1)
  have hI_nd : I.Nodup := apList_nodup hd (k - 1)
  have hI_len : I.length = k - 1 := apList_length a d (k - 1)
  have hI_lt : ∀ x ∈ I, x < N := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_apList a d (k - 1) x).mp hx
    have hmul : t * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hap := h.ap_lift_nonneg a d I [] hd hbound hI_nd List.nodup_nil hI_lt
    (by simp) (by simp) (by simp [hI_len]; omega)
  have hkeq : k = (k - 1) + 1 := by omega
  have hsum : sumR k (fun t => saAtomMulX y I [] (a + t * d)) =
      ((k - 1 : Nat) : Int) * y I + y ((a + (k - 1) * d) :: I) := by
    conv => lhs; rw [hkeq]
    simp only [sumR]
    have hpre : sumR (k - 1) (fun t => saAtomMulX y I [] (a + t * d)) = ((k - 1 : Nat) : Int) * y I := by
      have hc : sumR (k - 1) (fun t => saAtomMulX y I [] (a + t * d)) = sumR (k - 1) (fun _ => y I) := by
        apply sumR_congr; intro t ht
        have hmem : a + t * d ∈ I := (mem_apList a d (k - 1) _).mpr ⟨t, ht, rfl⟩
        simp only [saAtomMulX, hmem, ↓reduceIte, saAtom]
      rw [hc, sumR_const_val]
    have hlast_not : a + (k - 1) * d ∉ I := by
      intro hm
      obtain ⟨t, ht, heq⟩ := (mem_apList a d (k - 1) _).mp hm
      have hmul : (k - 1) * d = t * d := by omega
      have := Nat.eq_of_mul_eq_mul_right hd hmul
      omega
    have hlast : saAtomMulX y I [] (a + (k - 1) * d) = y ((a + (k - 1) * d) :: I) := by
      simp only [saAtomMulX, hlast_not, ↓reduceIte, List.not_mem_nil, saAtom]
    rw [hpre, hlast]
  have ha0 : saAtom y I [] = y I := rfl
  rw [hsum, ha0] at hap
  have hT_eq : apList a d k = (a + (k - 1) * d) :: I := by
    conv => lhs; rw [hkeq]
    rfl
  rw [hT_eq]
  have hL_nd : ((a + (k - 1) * d) :: I).Nodup := hT_eq ▸ apList_nodup hd k
  have hL_lt : ∀ x ∈ (a + (k - 1) * d) :: I, x < N := by
    intro x hx; simp only [List.mem_cons] at hx
    cases hx with | inl he => rw [he]; exact hbound | inr hr' => exact hI_lt x hr'
  have hnn := h.y_nonneg hL_nd hL_lt (by simp [hI_len]; omega)
  omega

/-- **General-`k` Superset Vanishing:** If `L` contains a `k`-AP and `L.length ≤ r + 1` with `k - 1 ≤ r`,
    then `y L = 0`. -/
theorem SARoundSymFeasible.y_contains_kap_zero {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hk : 2 ≤ k) (hr : k - 1 ≤ r) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1)
    {a d : Nat} (hd : 0 < d) (hap : ∀ t, t < k → a + t * d ∈ L) :
    y L = 0 := by
  have hbound : a + (k - 1) * d < N := hlt (a + (k - 1) * d) (hap (k - 1) (by omega))
  have hk0 := h.y_kap_zero hk hr hd hbound
  have hnn := h.y_nonneg hnd hlt hlen
  let T := apList a d k
  have hT_nd : T.Nodup := apList_nodup hd k
  let extras := L.filter (fun x => decide (x ∉ T))
  have hex_nd : extras.Nodup := nodup_filter _ L hnd
  have hex_disj : ∀ x ∈ extras, x ∉ T := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have heq_mem : ∀ x, x ∈ L ↔ x ∈ extras ++ T := by
    intro x; simp only [extras, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hxL; by_cases hxT : x ∈ T; exact Or.inr hxT; exact Or.inl ⟨hxL, hxT⟩
    · intro hor; cases hor with
      | inl h1 => exact h1.1
      | inr hxT =>
        obtain ⟨t, ht, rfl⟩ := (mem_apList a d k x).mp hxT
        exact hap t ht
  have happ_nd : (extras ++ T).Nodup :=
    List.nodup_append.mpr ⟨hex_nd, hT_nd, fun x hx y hy hxy => hex_disj x hx (hxy ▸ hy)⟩
  have hlen_app : (extras ++ T).length ≤ r + 1 := by
    have := nodup_length_eq_of_equiv hnd happ_nd heq_mem; omega
  have hlt_app : ∀ x ∈ extras ++ T, x < N := fun x hx => hlt x ((heq_mem x).mpr hx)
  have hle_T : ∀ E : List Nat, (E ++ T).Nodup → (∀ x ∈ E ++ T, x < N) →
      (E ++ T).length ≤ r + 1 → y (E ++ T) ≤ y T := by
    intro E; induction E with
    | nil => intro _ _ _; exact Int.le_refl _
    | cons e es ih =>
      intro hE_nd hE_lt hE_len
      have hstep : y (e :: (es ++ T)) ≤ y (es ++ T) := h.y_cons_le hE_nd hE_lt hE_len
      have hrest := ih (List.nodup_cons.mp hE_nd).2
        (fun x hx => hE_lt x (List.mem_cons_of_mem e hx))
        (by simp only [List.cons_append, List.length_cons] at hE_len; omega)
      change y (e :: (es ++ T)) ≤ y T; omega
  have hle := hle_T extras happ_nd hlt_app hlen_app
  have hperm := h.y_perm L (extras ++ T) hnd happ_nd heq_mem
  have hT_zero : y T = 0 := hk0
  omega

/-! ## Section 4. Universal All-`k`, All-`r` Rook-Placement Lower Bound -/

/-- Number of non-attacking rook placements on an `m × n` chessboard. -/
def rookBoard : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | m + 1, n + 1 => rookBoard (m + 1) n + (m + 1) * rookBoard m n

private theorem rookBoard_zero_left (n : Nat) : rookBoard 0 n = 1 := by cases n <;> rfl
private theorem rookBoard_zero_right (m : Nat) : rookBoard m 0 = 1 := by cases m <;> rfl
private theorem rookBoard_succ_succ (m n : Nat) :
    rookBoard (m + 1) (n + 1) = rookBoard (m + 1) n + (m + 1) * rookBoard m n := rfl

theorem rookBoard_pos (m n : Nat) : 1 ≤ rookBoard m n := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right]; exact Nat.le_refl 1
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left]; exact Nat.le_refl 1
    | succ m => rw [rookBoard_succ_succ]; have := ih (m + 1); omega

private theorem rookBoard_step_left (n : Nat) :
    ∀ m : Nat, rookBoard (m + 1) (n + 1) = rookBoard m (n + 1) + (n + 1) * rookBoard m n := by
  induction n with
  | zero =>
    intro m; rw [rookBoard_succ_succ, rookBoard_zero_right, rookBoard_zero_right, Nat.one_mul]
    cases m with
    | zero => rfl
    | succ m' => rw [rookBoard_succ_succ, rookBoard_zero_right, rookBoard_zero_right]; omega
  | succ n ih =>
    intro m; rw [rookBoard_succ_succ, ih m]
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_left, rookBoard_zero_left]; omega
    | succ m' =>
      have hdef : rookBoard (m' + 1) (n + 1) = rookBoard (m' + 1) n + (m' + 1) * rookBoard m' n := rfl
      have hih := ih m'
      have hrhs : rookBoard (m' + 1) (n + 1 + 1) = rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard m' (n + 1) := rfl
      rw [hrhs]
      have hmul1 : (m' + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard (m' + 1) (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hmul2 : (n + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (n + 1) * rookBoard (m' + 1) (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hmul1, hmul2]
      have hA : (m' + 1) * rookBoard (m' + 1) (n + 1) =
          (m' + 1) * rookBoard m' (n + 1) + (m' + 1) * ((n + 1) * rookBoard m' n) := by rw [hih, Nat.mul_add]
      have hB : (n + 1) * rookBoard (m' + 1) (n + 1) =
          (n + 1) * rookBoard (m' + 1) n + (n + 1) * ((m' + 1) * rookBoard m' n) := by rw [hdef, Nat.mul_add]
      have hcomm : (m' + 1) * ((n + 1) * rookBoard m' n) = (n + 1) * ((m' + 1) * rookBoard m' n) := by ac_rfl
      omega

theorem rookBoard_symm (m n : Nat) : rookBoard m n = rookBoard n m := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right, rookBoard_zero_left]
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_right]
    | succ m => rw [rookBoard_succ_succ, rookBoard_step_left m n, ih (m + 1), ih m]

private theorem rookBoard_mono_right {m n1 n2 : Nat} (h : n1 ≤ n2) : rookBoard m n1 ≤ rookBoard m n2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_left]; exact Nat.le_refl 1
    | succ m => rw [rookBoard_succ_succ]; omega

private theorem rookBoard_mono_left {m1 m2 n : Nat} (h : m1 ≤ m2) : rookBoard m1 n ≤ rookBoard m2 n := by
  rw [rookBoard_symm m1 n, rookBoard_symm m2 n]; exact rookBoard_mono_right h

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

def diffIter (f : Nat → Int) : Nat → Nat → Int
  | a, 0 => f a
  | a, b + 1 => diffIter f a b - diffIter f (a + 1) b

private theorem saAtom_symm (f : Nat → Int) (I J : List Nat) :
    saAtom (fun S => f S.length) I J = diffIter f I.length J.length := by
  induction J generalizing I with
  | nil => rfl
  | cons j js ih => simp only [saAtom, diffIter, List.length_cons]; rw [ih I, ih (j :: I)]; rfl

private theorem diffIter_rookMoment (k r : Nat) :
    ∀ v u : Nat, u + v ≤ r + 1 →
      diffIter (rookMoment k r) u v =
        if u ≤ k - 1 then
          ((fallingFact (k - 1) u * rookBoard (k - 1 - u) (r + 1 - u - v) : Nat) : Int)
        else 0 := by
  intro v; induction v with
  | zero =>
    intro u huv; simp only [diffIter, rookMoment, Nat.sub_zero]
    by_cases hu : u ≤ k - 1
    · have hur : u ≤ r + 1 := by omega
      simp [hu, hur]
    · simp [hu]
  | succ v ih =>
    intro u huv; simp only [diffIter]
    rw [ih u (by omega), ih (u + 1) (by omega)]
    by_cases hu : u ≤ k - 1
    · simp only [hu, ↓reduceIte]
      by_cases hu1 : u + 1 ≤ k - 1
      · simp only [hu1, ↓reduceIte]
        have hm : k - 1 - u = (k - 1 - (u + 1)) + 1 := by omega
        have hn : r + 1 - u - v = (r + 1 - u - (v + 1)) + 1 := by omega
        have hn2 : r + 1 - (u + 1) - v = r + 1 - u - (v + 1) := by omega
        have hstep : rookBoard (k - 1 - u) (r + 1 - u - v) =
            rookBoard (k - 1 - u) (r + 1 - u - (v + 1))
            + (k - 1 - u) * rookBoard (k - 1 - (u + 1)) (r + 1 - u - (v + 1)) := by
          have h := rookBoard_succ_succ (k - 1 - (u + 1)) (r + 1 - u - (v + 1))
          rw [← hm, ← hn] at h; exact h
        have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * (k - 1 - u) := rfl
        rw [hn2, hstep, hff, Nat.mul_add, Nat.mul_assoc, Int.natCast_add]; omega
      · simp only [hu1, ↓reduceIte, Int.sub_zero]
        have h0 : k - 1 - u = 0 := by omega
        rw [h0, rookBoard_zero_left, rookBoard_zero_left]
    · have hu1 : ¬ u + 1 ≤ k - 1 := by omega
      simp [hu, hu1]

private theorem countHits_le_one (a d x : Nat) (hd : 0 < d) :
    ∀ n : Nat, (sumR n (fun t => if a + t * d = x then (1 : Int) else 0)) ≤ 1 := by
  intro n
  have huniq : ∀ t1 t2 : Nat, a + t1 * d = x → a + t2 * d = x → t1 = t2 := by
    intro t1 t2 h1 h2; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    by_cases hm : a + m * d = x
    · simp only [hm, ↓reduceIte]
      have hzero : sumR m (fun t => if a + t * d = x then (1 : Int) else 0) = 0 := by
        have h1 : sumR m (fun t => if a + t * d = x then (1 : Int) else 0) = sumR m (fun _ => (0 : Int)) := by
          apply sumR_congr; intro t ht
          have hne : a + t * d ≠ x := fun heq => by have := huniq t m heq hm; omega
          simp [hne]
        rw [h1, sumR_const_val, Int.mul_zero]
      omega
    · simp only [hm, ↓reduceIte]; omega

private theorem count_mem_ap_le (a d : Nat) (hd : 0 < d) (L : List Nat) :
    ∀ n : Nat, (sumR n (fun t => if a + t * d ∈ L then (1 : Int) else 0)) ≤ (L.length : Int) := by
  intro n
  induction L with
  | nil =>
    have h0 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) = 0 := by
      have h1 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) =
          sumR n (fun _ => (0 : Int)) := sumR_congr (fun _ _ => by simp)
      rw [h1, sumR_const_val, Int.mul_zero]
    rw [h0]; exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.length_cons, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hle : sumR n (fun t => if a + t * d ∈ x :: xs then (1 : Int) else 0) ≤
        sumR n (fun t => (if a + t * d = x then (1 : Int) else 0) +
                         (if a + t * d ∈ xs then (1 : Int) else 0)) :=
      sumR_le_sumR (fun t _ => by
        simp only [List.mem_cons]
        by_cases ha : a + t * d = x
        · simp only [ha, true_or, ↓reduceIte]; by_cases hb : x ∈ xs <;> simp [hb]
        · by_cases hb : a + t * d ∈ xs <;> simp [ha, hb])
    rw [sumR_add_fn] at hle
    have hx1 := countHits_le_one a d x hd n
    omega

/-- **Universal All-`k`, All-`r` Rook-Placement Lower Bound:**
    For EVERY `k ≥ 3`, EVERY round `r ≥ 0`, and EVERY `N : Nat`, `rookY k r` is
    Round-`r` Sherali-Adams feasible with objective `N * rookNum k r / rookD k r`. -/
theorem rook_sa_lower_all_k_r (k r N : Nat) (hk : 3 ≤ k) :
    SARoundSymFeasible k r N (rookD k r) (rookY k r) ∧
    sumR N (fun i => rookY k r [i]) = (rookNum k r : Int) * (N : Int) := by
  constructor
  · refine {
      D_pos := rookBoard_pos (k - 1) (r + 1)
      y_empty := by
        simp only [rookY, rookMoment, List.length_nil, Nat.zero_le, and_self, ↓reduceIte,
          fallingFact, Nat.one_mul, Nat.sub_zero, rookD]
      atom_nonneg := fun I J _ _ _ _ _ hlen => by
        unfold rookY; rw [saAtom_symm, diffIter_rookMoment k r J.length I.length hlen]
        split
        · exact Int.natCast_nonneg _
        · exact Int.le_refl 0
      ap_lift_nonneg := fun a d I J hd _ _ _ _ _ hdisj hlen => by
        let A0 : Int := saAtom (rookY k r) I J
        let A1 : Int := diffIter (rookMoment k r) (I.length + 1) J.length
        have hA0_eq : A0 = diffIter (rookMoment k r) I.length J.length := by
          dsimp only [A0]; unfold rookY; exact saAtom_symm _ I J
        have hA0_nn : 0 ≤ A0 := by
          rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]
          split; exact Int.natCast_nonneg _; exact Int.le_refl 0
        have hA1_nn : 0 ≤ A1 := by
          dsimp only [A1]; rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]
          split; exact Int.natCast_nonneg _; exact Int.le_refl 0
        have hterm : ∀ t, t < k →
            saAtomMulX (rookY k r) I J (a + t * d) =
              (if a + t * d ∈ I then (1 : Int) else 0) * A0
              + (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                   - (if a + t * d ∈ J then (1 : Int) else 0)) * A1 := by
          intro t _; unfold saAtomMulX
          by_cases hI : a + t * d ∈ I
          · have hnotJ : a + t * d ∉ J := hdisj (a + t * d) hI
            simp only [hI, hnotJ, ↓reduceIte, A0]; omega
          · by_cases hJ : a + t * d ∈ J
            · simp only [hI, hJ, ↓reduceIte]; omega
            · simp only [hI, hJ, ↓reduceIte]
              have heq : saAtom (rookY k r) ((a + t * d) :: I) J = A1 := by
                dsimp only [A1]; unfold rookY; rw [saAtom_symm]; rfl
              rw [heq]; omega
        rw [sumR_congr hterm]
        let cI : Int := sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0)
        let cJ : Int := sumR k (fun t => if a + t * d ∈ J then (1 : Int) else 0)
        have hcI_nn : 0 ≤ cI := sumR_nonneg (fun t _ => by split <;> omega)
        have hcJ_nn : 0 ≤ cJ := sumR_nonneg (fun t _ => by split <;> omega)
        have hcI_le : cI ≤ (I.length : Int) := count_mem_ap_le a d hd I k
        have hsum_eval :
            sumR k (fun t =>
              (if a + t * d ∈ I then (1 : Int) else 0) * A0
              + (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                   - (if a + t * d ∈ J then (1 : Int) else 0)) * A1) =
            cI * A0 + ((k : Int) - cI - cJ) * A1 := by
          rw [sumR_add_fn]
          have h1 : sumR k (fun t => (if a + t * d ∈ I then (1 : Int) else 0) * A0) = cI * A0 := by
            have hc := sumR_congr (n := k) (fun t _ => Int.mul_comm (if a + t * d ∈ I then (1 : Int) else 0) A0)
            rw [hc, sumR_mul_left, Int.mul_comm]
          have h2 : sumR k (fun t => (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                - (if a + t * d ∈ J then (1 : Int) else 0)) * A1) = ((k : Int) - cI - cJ) * A1 := by
            have hc := sumR_congr (n := k) (fun t _ => Int.mul_comm (1 - (if a + t * d ∈ I then (1 : Int) else 0) - (if a + t * d ∈ J then (1 : Int) else 0)) A1)
            rw [hc, sumR_mul_left, sumR_sub_fn, sumR_sub_fn, sumR_const_val, Int.mul_one, Int.mul_comm]
          rw [h1, h2]
        rw [hsum_eval]
        have hdropJ : ((k : Int) - cI - cJ) * A1 ≤ ((k : Int) - cI) * A1 :=
          Int.mul_le_mul_of_nonneg_right (by omega) hA1_nn
        by_cases hu : I.length + 1 ≤ k - 1
        · have hu0 : I.length ≤ k - 1 := by omega
          have hA0_val : A0 = ((fallingFact (k - 1) I.length * rookBoard (k - 1 - I.length) (r + 1 - I.length - J.length) : Nat) : Int) := by
            rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]; simp [hu0]
          have hA1_val : A1 = ((fallingFact (k - 1) (I.length + 1) * rookBoard (k - 1 - (I.length + 1)) (r + 1 - (I.length + 1) - J.length) : Nat) : Int) := by
            dsimp only [A1]; rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]; simp [hu]
          let u := I.length; let m := k - 1 - u; let p := r + 1 - u - J.length
          have hm_pos : 1 ≤ m := by omega
          have hp_pos : 1 ≤ p := by omega
          have hsub_m : k - 1 - (u + 1) = m - 1 := by omega
          have hsub_p : r + 1 - (u + 1) - J.length = p - 1 := by omega
          have hstep : rookBoard m p = rookBoard m (p - 1) + m * rookBoard (m - 1) (p - 1) := by
            have h1 := rookBoard_succ_succ (m - 1) (p - 1)
            rw [show m - 1 + 1 = m by omega, show p - 1 + 1 = p by omega] at h1; exact h1
          have hA0_decomp : A0 = ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) + A1 := by
            rw [hA0_val, hA1_val]
            change ((fallingFact (k - 1) u * rookBoard m p : Nat) : Int) =
              ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) +
              ((fallingFact (k - 1) (u + 1) * rookBoard (k - 1 - (u + 1)) (r + 1 - (u + 1) - J.length) : Nat) : Int)
            have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * m := rfl
            rw [hsub_m, hsub_p, hff, hstep, Nat.mul_add, Nat.mul_assoc, Int.natCast_add]
          have hmono : rookBoard (m - 1) (p - 1) ≤ rookBoard m (p - 1) := rookBoard_mono_left (by omega)
          have hF_mono : fallingFact (k - 1) (u + 1) * rookBoard (m - 1) (p - 1) ≤
              m * (fallingFact (k - 1) u * rookBoard m (p - 1)) := by
            have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * m := rfl
            rw [hff, show fallingFact (k - 1) u * m * rookBoard (m - 1) (p - 1) = m * (fallingFact (k - 1) u * rookBoard (m - 1) (p - 1)) by ac_rfl]
            exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hmono)
          have hA1_le_m : A1 ≤ (m : Int) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) := by
            rw [hA1_val]
            change ((fallingFact (k - 1) (u + 1) * rookBoard (k - 1 - (u + 1)) (r + 1 - (u + 1) - J.length) : Nat) : Int) ≤ _
            rw [hsub_m, hsub_p, ← Int.natCast_mul]; exact Int.ofNat_le.mpr hF_mono
          have hmul_le : (m : Int) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) ≤
              (((k - 1 : Nat) : Int) - cI) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
          have hmain : ((k : Int) - cI) * A1 ≤ (((k - 1 : Nat) : Int) - cI) * A0 := by
            rw [hA0_decomp, Int.mul_add]
            have hdiff : ((k : Int) - cI) * A1 = (((k - 1 : Nat) : Int) - cI) * A1 + A1 := by
              rw [show (k : Int) - cI = (((k - 1 : Nat) : Int) - cI) + 1 by omega, Int.add_mul, Int.one_mul]
            omega
          have hsplit := Int.sub_mul ((k - 1 : Nat) : Int) cI A0
          change 0 ≤ ((k - 1 : Nat) : Int) * A0 - (cI * A0 + ((k : Int) - cI - cJ) * A1)
          omega
        · have hA1_zero : A1 = 0 := by
            dsimp only [A1]; rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]; simp [hu]
          change 0 ≤ ((k - 1 : Nat) : Int) * A0 - (cI * A0 + ((k : Int) - cI - cJ) * A1)
          rw [hA1_zero, Int.mul_zero, Int.add_zero]
          by_cases hu0 : I.length ≤ k - 1
          · have h1 := Int.mul_nonneg (by omega : 0 ≤ ((k - 1 : Nat) : Int) - cI) hA0_nn
            rw [Int.sub_mul] at h1; omega
          · have hA0_zero : A0 = 0 := by
              rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]; simp [hu0]
            rw [hA0_zero, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
      y_perm := fun L₁ L₂ h1 h2 heq => by unfold rookY; rw [nodup_length_eq_of_equiv h1 h2 heq]
    }
  · have hsingle : ∀ i : Nat, rookY k r [i] = (rookNum k r : Int) := by
      intro i
      simp only [rookY, rookMoment, List.length_cons, List.length_nil, rookNum]
      have h1 : 1 ≤ k - 1 := by omega
      have h2 : 1 ≤ r + 1 := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hff : fallingFact (k - 1) 1 = k - 1 := by simp [fallingFact]
      rw [hff, show k - 1 - 1 = k - 2 by omega, show r + 1 - 1 = r by omega]
    rw [sumR_congr (fun i _ => hsingle i), sumR_const_val, Int.mul_comm]

end SAHierarchy
