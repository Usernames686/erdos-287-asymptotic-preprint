import Successor22
import TernaryCarry
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases

namespace Erdos287.MarkedCofactor953

open Finset

private abbrev K := ZMod 953

private def residue (j : ℕ) : K := (j : K)⁻¹

/-- All residues from selecting an arbitrary subset of the given optional cofactors. -/
private def subsetResidues : List ℕ → List K
  | [] => [0]
  | j :: js =>
    let previous := subsetResidues js
    previous ++ previous.map (fun r => residue j + r)

private theorem sum_mem_subsetResidues (js : List ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ∈ js) : (∑ j ∈ J, residue j) ∈ subsetResidues js := by
  induction js generalizing J with
  | nil =>
    have hE : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hJ)
    simp [hE, subsetResidues]
  | cons j js ih =>
    by_cases hj : j ∈ J
    · have hrest : ∀ k ∈ J.erase j, k ∈ js := by
        intro k hk
        exact (List.mem_cons.mp (hJ k (mem_of_mem_erase hk))).resolve_left (ne_of_mem_erase hk)
      rw [← insert_erase hj, sum_insert (notMem_erase j J)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih _ hrest, rfl⟩)
    · have hrest : ∀ k ∈ J, k ∈ js := by
        intro k hk
        exact (List.mem_cons.mp (hJ k hk)).resolve_left (fun he => hj (he ▸ hk))
      exact List.mem_append_left _ (ih _ hrest)

private theorem sum_eq_marked_add_rest {J marks : Finset ℕ} (hmarks : marks ⊆ J) :
    (∑ j ∈ marks, residue j) + (∑ j ∈ J \ marks, residue j) = ∑ j ∈ J, residue j := by
  rw [add_comm, sum_sdiff hmarks]

private theorem no_marked_zero {J marks : Finset ℕ} {js : List ℕ} (hmarks : marks ⊆ J)
    (hrest : ∀ j ∈ J \ marks, j ∈ js)
    (hcert : -(∑ j ∈ marks, residue j) ∉ subsetResidues js) :
    (∑ j ∈ J, residue j) ≠ 0 := by
  intro hz
  have he := (sum_eq_marked_add_rest hmarks).trans hz
  have hEq := congrArg (fun r : K => -(∑ j ∈ marks, residue j) + r) he
  simp only [← add_assoc, neg_add_cancel, zero_add, add_zero] at hEq
  exact hcert (hEq ▸ sum_mem_subsetResidues js (J \ marks) hrest)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem cert_15 :
    -residue 15 ∉ subsetResidues [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide

private theorem cert_16 :
    -residue 16 ∉ subsetResidues [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide

private theorem cert_6 :
    -residue 6 ∉ subsetResidues [7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by decide

private theorem cert_7_20 :
    -(residue 7 + residue 20) ∉
      subsetResidues [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide

private theorem forbid_15 {J : Finset ℕ} (hJ : J ⊆ Icc 5 15) (h15 : 15 ∈ J) :
    (∑ j ∈ J, residue j) ≠ 0 := by
  apply no_marked_zero (marks := {15}) (singleton_subset_iff.mpr h15) _ (by simpa using cert_15)
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hJ (mem_sdiff.mp hj).1)
  have hne := (mem_sdiff.mp hj).2
  interval_cases j <;> simp_all

private theorem forbid_16 {J : Finset ℕ} (hJ : J ⊆ Icc 6 16) (h16 : 16 ∈ J) :
    (∑ j ∈ J, residue j) ≠ 0 := by
  apply no_marked_zero (marks := {16}) (singleton_subset_iff.mpr h16) _ (by simpa using cert_16)
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hJ (mem_sdiff.mp hj).1)
  have hne := (mem_sdiff.mp hj).2
  interval_cases j <;> simp_all

private theorem forbid_6 {J : Finset ℕ} (hJ : J ⊆ Icc 6 16) (h6 : 6 ∈ J) :
    (∑ j ∈ J, residue j) ≠ 0 := by
  apply no_marked_zero (marks := {6}) (singleton_subset_iff.mpr h6) _ (by simpa using cert_6)
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hJ (mem_sdiff.mp hj).1)
  have hne := (mem_sdiff.mp hj).2
  interval_cases j <;> simp_all

private theorem forbid_7_20 {J : Finset ℕ} (hJ : J ⊆ Icc 7 20)
    (h7 : 7 ∈ J) (h20 : 20 ∈ J) :
    (∑ j ∈ J, residue j) ≠ 0 := by
  have hm : ({7, 20} : Finset ℕ) ⊆ J := by simp [insert_subset_iff, h7, h20]
  apply no_marked_zero hm _
    (by simpa [sum_insert, show (7 : ℕ) ≠ 20 by decide] using cert_7_20)
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hJ (mem_sdiff.mp hj).1)
  have hne := (mem_sdiff.mp hj).2
  interval_cases j <;> simp_all

private theorem prime_953 : Nat.Prime 953 := by decide

private theorem primePower_pos (h : ℕ) : 0 < 953 ^ h := pow_pos prime_953.pos _

/-- The cofactors of the selected multiples of the prime power in the specified window. -/
private def cofactors (D : Finset ℕ) (T lo hi : ℕ) : Finset ℕ :=
  (Icc lo hi).filter (fun j => j * T ∈ D)

private theorem cofactor_mem {D : Finset ℕ} {T lo hi j : ℕ}
    (hlo : lo ≤ j) (hhi : j ≤ hi) (hj : j * T ∈ D) :
    j ∈ cofactors D T lo hi := mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hj⟩

private theorem cofactors_subset (D : Finset ℕ) (T lo hi : ℕ) :
    cofactors D T lo hi ⊆ Icc lo hi := filter_subset _ _

/-- An integer reciprocal sum forces a zero residue on its highest permitted layer. -/
private theorem cofactor_sum_zero {D : Finset ℕ} {h lo hi : ℕ} {z : ℤ}
    (hh : 0 < h) (hhi : hi < 953)
    (hD : ∀ n ∈ D, (lo - 1) * 953 ^ h < n ∧ n < (hi + 1) * 953 ^ h)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    (∑ j ∈ cofactors D (953 ^ h) lo hi, residue j) = 0 := by
  let T := 953 ^ h
  letI : Fact (Nat.Prime 953) := ⟨prime_953⟩
  have hT : 0 < T := primePower_pos h
  have hpos (n : ℕ) (hn : n ∈ D) : 0 < n := (Nat.zero_le _).trans_lt (hD n hn).1
  have hval (n : ℕ) (hn : n ∈ D) : padicValNat 953 n ≤ h := by
    by_contra! hlt
    have hd : 953 ^ (h + 1) ∣ n :=
      (padicValNat_dvd_iff_le (hpos n hn).ne').mpr hlt
    have hle := Nat.le_of_dvd (hpos n hn) hd
    rw [pow_succ, mul_comm (953 ^ h)] at hle
    have hbound : (hi + 1) * T ≤ 953 * T :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hhi)
    exact (not_lt_of_ge hle) ((hD n hn).2.trans_le hbound)
  have hpzero : (953 : K) = 0 := by decide
  have hproj : (∑ n ∈ D, (953 : K) ^ (h - padicValNat 953 n) *
      (Ternary.unitPart 953 n : K)⁻¹) = 0 := by
    have hpr := Ternary.projectReciprocalSum (k := 1) hpos hval hs
    generalize hm : (953 : ℕ) ^ (1 : ℕ) = m at hpr
    have hmp : m = 953 := hm.symm.trans (pow_one 953)
    clear hm
    subst m
    have hcastzero : ((953 : ℕ) : K) = 0 := hpzero
    simpa only [hpzero, hcastzero, zero_pow hh.ne', mul_zero] using hpr
  have hterm (n : ℕ) (hn : n ∈ D) :
      (953 : K) ^ (h - padicValNat 953 n) *
          (Ternary.unitPart 953 n : K)⁻¹ =
        if T ∣ n then residue (n / T) else 0 := by
    have hd : T ∣ n ↔ h ≤ padicValNat 953 n :=
      padicValNat_dvd_iff_le (hpos n hn).ne'
    by_cases hdiv : T ∣ n
    · have he := le_antisymm (hval n hn) (hd.mp hdiv)
      simp only [if_pos hdiv, he, Nat.sub_self, pow_zero, one_mul, Ternary.unitPart, residue, T]
    · have hsub : h - padicValNat 953 n ≠ 0 := by
        have := hd.not.mp hdiv
        omega
      simp only [if_neg hdiv, hpzero, zero_pow hsub, zero_mul]
  rw [sum_congr rfl hterm, ← sum_filter] at hproj
  have hindex :
      (∑ n ∈ D.filter (fun n => T ∣ n), residue (n / T)) =
        ∑ j ∈ cofactors D T lo hi, residue j := by
    refine sum_bij' (fun n _ => n / T) (fun j _ => j * T) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn, hd⟩ := mem_filter.mp hn
      have hmul : (n / T) * T = n := Nat.div_mul_cancel hd
      have hlow : lo ≤ n / T := by
        have hprod : (lo - 1) * T < (n / T) * T := by simpa only [hmul] using (hD n hn).1
        have := Nat.lt_of_mul_lt_mul_right hprod
        omega
      have hhigh := (Nat.div_lt_iff_lt_mul hT).mpr (hD n hn).2
      exact cofactor_mem hlow (Nat.lt_succ_iff.mp hhigh) (by rwa [hmul])
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, dvd_mul_left T j⟩
    · intro n hn
      exact Nat.div_mul_cancel (mem_filter.mp hn).2
    · intro j _
      exact Nat.mul_div_cancel j hT
    · intros
      rfl
  exact hindex.symm.trans hproj

private def cofactorWindow : List ℕ := List.range' 6 11

private def zeroCofactorSublists : List (List ℕ) :=
  cofactorWindow.sublists.filter (fun js => decide ((js.map residue).sum = 0))

private theorem zero_cofactor_sublists :
    zeroCofactorSublists = [[], [7, 8, 9, 10, 11, 12]] := by decide

private theorem zero_cofactors_6_16 {J : Finset ℕ} (hJ : J ⊆ Icc 6 16)
    (hs : ∑ j ∈ J, residue j = 0) : J = ∅ ∨ J = Icc 7 12 := by
  let selected := cofactorWindow.filter (fun j => decide (j ∈ J))
  have hselected : selected.toFinset = J := by
    rw [show selected.toFinset = cofactorWindow.toFinset.filter (fun j => j ∈ J) by
      simp [selected], show cofactorWindow.toFinset = Icc 6 16 by decide]
    ext j
    exact ⟨fun hj => (mem_filter.mp hj).2, fun hj => mem_filter.mpr ⟨hJ hj, hj⟩⟩
  have hsub : List.Sublist selected cofactorWindow := List.filter_sublist
  have hnodup := hsub.nodup (by decide : cofactorWindow.Nodup)
  have hsum : (selected.map residue).sum = 0 := by
    rw [← List.sum_toFinset residue hnodup, hselected]
    exact hs
  have hmem : selected ∈ zeroCofactorSublists :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, decide_eq_true hsum⟩
  rw [zero_cofactor_sublists] at hmem
  have hcases : selected = [] ∨ selected = [7, 8, 9, 10, 11, 12] := by simpa using hmem
  rw [← hselected]
  rcases hcases with hE | hfull
  · exact Or.inl (by simp [hE])
  · exact Or.inr (by rw [hfull]; decide)

/-- An integer reciprocal sum supported between 5T and 17T has one of two top-layer patterns. -/
theorem top_layer_patterns_6_16 {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hD : ∀ n ∈ D, 5 * 953 ^ h < n ∧ n < 17 * 953 ^ h)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    (∀ j : ℕ, j * 953 ^ h ∉ D) ∨
      (∀ j : ℕ, j * 953 ^ h ∈ D ↔ j ∈ Icc 7 12) := by
  let J := cofactors D (953 ^ h) 6 16
  have hmem (j : ℕ) : j ∈ J ↔ j * 953 ^ h ∈ D := by
    constructor
    · intro hj
      exact (mem_filter.mp hj).2
    · intro hj
      obtain ⟨hlo, hhi⟩ := hD (j * 953 ^ h) hj
      exact cofactor_mem (Nat.lt_of_mul_lt_mul_right hlo)
        (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hhi)) hj
  have hJ : J ⊆ Icc 6 16 := cofactors_subset D (953 ^ h) 6 16
  rcases zero_cofactors_6_16 hJ (cofactor_sum_zero hh (by decide : 16 < 953) hD hs)
    with hE | hfull
  · exact Or.inl (fun j hj => notMem_empty _ (hE ▸ (hmem j).mpr hj))
  · exact Or.inr (fun j => (hmem j).symm.trans (by rw [hfull]))

/-- An integer sum with maximum 15 * 953^h has a denominator at most 4 * 953^h. -/
theorem max15_has_small_denominator {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hM : 15 * 953 ^ h ∈ D) (hupper : ∀ n ∈ D, n ≤ 15 * 953 ^ h)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    ∃ n ∈ D, n ≤ 4 * 953 ^ h := by
  by_contra! hlow
  have hD (n : ℕ) (hn : n ∈ D) : (5 - 1) * 953 ^ h < n ∧ n < (15 + 1) * 953 ^ h :=
    ⟨hlow n hn, (hupper n hn).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (primePower_pos h))⟩
  exact forbid_15 (cofactors_subset _ _ _ _) (cofactor_mem (by decide) (by decide) hM)
    (cofactor_sum_zero hh (by decide) hD hs)

/-- An integer sum with maximum 16 * 953^h has a denominator at most 5 * 953^h. -/
theorem max16_has_small_denominator {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hM : 16 * 953 ^ h ∈ D) (hupper : ∀ n ∈ D, n ≤ 16 * 953 ^ h)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    ∃ n ∈ D, n ≤ 5 * 953 ^ h := by
  by_contra! hlow
  have hD (n : ℕ) (hn : n ∈ D) : (6 - 1) * 953 ^ h < n ∧ n < (16 + 1) * 953 ^ h :=
    ⟨hlow n hn, (hupper n hn).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (primePower_pos h))⟩
  exact forbid_16 (cofactors_subset _ _ _ _) (cofactor_mem (by decide) (by decide) hM)
    (cofactor_sum_zero hh (by decide) hD hs)

/-- A set in [6 * 953^h, 17 * 953^h) containing its lower endpoint has noninteger sum. -/
theorem min6_below17_sum_ne_integer {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (ha : 6 * 953 ^ h ∈ D) (hD : ∀ n ∈ D, 6 * 953 ^ h ≤ n ∧ n < 17 * 953 ^ h) :
    ∑ n ∈ D, (n : ℚ)⁻¹ ≠ (z : ℚ) := by
  intro hs
  have hw (n : ℕ) (hn : n ∈ D) : (6 - 1) * 953 ^ h < n ∧ n < (16 + 1) * 953 ^ h :=
    ⟨(Nat.mul_lt_mul_of_pos_right (by decide) (primePower_pos h)).trans_le (hD n hn).1, (hD n hn).2⟩
  exact forbid_6 (cofactors_subset _ _ _ _) (cofactor_mem (by decide) (by decide) ha)
    (cofactor_sum_zero hh (by decide) hw hs)

/-- A set in [7 * 953^h, 20 * 953^h] containing both endpoints has noninteger sum. -/
theorem min7_max20_sum_ne_integer {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (ha : 7 * 953 ^ h ∈ D) (hM : 20 * 953 ^ h ∈ D)
    (hD : ∀ n ∈ D, 7 * 953 ^ h ≤ n ∧ n ≤ 20 * 953 ^ h) :
    ∑ n ∈ D, (n : ℚ)⁻¹ ≠ (z : ℚ) := by
  intro hs
  have hw (n : ℕ) (hn : n ∈ D) : (7 - 1) * 953 ^ h < n ∧ n < (20 + 1) * 953 ^ h :=
    ⟨(Nat.mul_lt_mul_of_pos_right (by decide) (primePower_pos h)).trans_le (hD n hn).1,
      (hD n hn).2.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (primePower_pos h))⟩
  exact forbid_7_20 (cofactors_subset _ _ _ _) (cofactor_mem (by decide) (by decide) ha)
    (cofactor_mem (by decide) (by decide) hM) (cofactor_sum_zero hh (by decide) hw hs)

open SixRung (GapAt)
open IntegralWindow2110 (p q)
open Successor22 (r R)

set_option exponentiation.threshold 10000

/-- The prime power used in the first gap after the continuous finite coverage. -/
def T338 : ℕ := 953 ^ 338

def W2 : ℕ := 2729283 * r / 1000000

theorem first_gap_comparisons :
    5 * T338 < r ∧ r < 6 * T338 ∧
    W2 < 15 * T338 ∧ 15 * T338 < R ∧ R < 16 * T338 ∧
    16 * T338 < 17 * T338 ∧ 17 * T338 < 20 * T338 ∧ 20 * T338 < 152 * q := by decide

/-- The range with a fixed minimum 6 * T338 lies strictly inside the stated first gap. -/
theorem min6_first_gap_range {M : ℕ}
    (hlo : (33 * T338 + 1) / 2 ≤ M) (hhi : M < 17 * T338) :
    r < 6 * T338 ∧ R < M ∧ M < 152 * q ∧
      2729283 * (6 * T338 - 1) < 1000000 * M :=
  ⟨first_gap_comparisons.2.1,
    (by decide : R < (33 * T338 + 1) / 2).trans_le hlo,
    hhi.trans (by decide),
    (by decide : 2729283 * (6 * T338 - 1) < 1000000 * ((33 * T338 + 1) / 2)).trans_le
      (Nat.mul_le_mul_left _ hlo)⟩

/-- The only possible cofactors at the successor are 6 through 15. The neighbors of
    those multiples lie strictly between the two endpoints. -/
theorem successor_window_bounds :
    5 * T338 < r + 1 ∧ r + 1 < 6 * T338 - 1 ∧
      15 * T338 + 1 < R + 1 ∧ R + 1 < 16 * T338 := by decide

/-- At (r + 1, R + 1), exactly the two stated top-layer patterns are compatible with the
    congruence forced by an integer reciprocal sum. -/
theorem successor_top_layer_patterns {D : Finset ℕ} {z : ℤ}
    (hD : D ⊆ Icc (r + 1) (R + 1)) (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    (∀ j : ℕ, j * T338 ∉ D) ∨ (∀ j : ℕ, j * T338 ∈ D ↔ j ∈ Icc 7 12) := by
  apply top_layer_patterns_6_16 (by decide : 0 < 338) _ hs
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hD hn)
  exact ⟨successor_window_bounds.1.trans_le hlo,
    hhi.trans_lt (by decide : R + 1 < 17 * T338)⟩

/-- The omissions shared by the two patterns at (r + 1, R + 1). -/
theorem successor_common_omissions {D : Finset ℕ} {z : ℤ}
    (hD : D ⊆ Icc (r + 1) (R + 1)) (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ))
    {j : ℕ} (hj : j ∈ ({6, 13, 14, 15} : Finset ℕ)) : j * T338 ∉ D := by
  rcases successor_top_layer_patterns hD hs with hnone | hsome
  · exact hnone j
  · have hnot : j ∉ Icc (7 : ℕ) 12 :=
      (Finset.disjoint_left.mp (by decide :
        Disjoint ({6, 13, 14, 15} : Finset ℕ) (Icc 7 12))) hj
    exact fun hmem => hnot ((hsome j).mp hmem)

/-- If no pair of adjacent integers in the window is omitted, each common omission
    forces its two neighbors to occur. -/
theorem successor_common_neighbors {D : Finset ℕ} {z : ℤ}
    (hD : D ⊆ Icc (r + 1) (R + 1)) (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ))
    (hcover : ∀ i : ℕ, r + 1 ≤ i → i < R + 1 → i ∈ D ∨ i + 1 ∈ D)
    {j : ℕ} (hj : j ∈ ({6, 13, 14, 15} : Finset ℕ)) :
    j * T338 - 1 ∈ D ∧ j * T338 + 1 ∈ D := by
  have hmiss := successor_common_omissions hD hs hj
  have hjbounds : j ∈ Icc (6 : ℕ) 15 := (by decide :
    ({6, 13, 14, 15} : Finset ℕ) ⊆ Icc 6 15) hj
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hjbounds
  have hlo := successor_window_bounds.2.1.trans_le
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hjlo) _)
  have hhi := (Nat.add_le_add_right (Nat.mul_le_mul_right T338 hjhi) 1).trans_lt
    successor_window_bounds.2.2.1
  have hsucc : j * T338 - 1 + 1 = j * T338 := Nat.sub_add_cancel (by omega)
  exact ⟨(hcover (j * T338 - 1) hlo.le (by omega)).resolve_right (by simpa [hsucc] using hmiss),
    (hcover (j * T338) (by omega) (by omega)).resolve_left hmiss⟩

private def sequenceSet {k : ℕ} (seq : Fin k → ℕ) (hmono : StrictMono seq) : Finset ℕ :=
  Finset.univ.map ⟨seq, hmono.injective⟩

private theorem mem_sequenceSet {k : ℕ} (seq : Fin k → ℕ) (hmono : StrictMono seq) (n : ℕ) :
    n ∈ sequenceSet seq hmono ↔ ∃ i : Fin k, seq i = n := by
  simp [sequenceSet]

private theorem sum_sequenceSet {k : ℕ} (seq : Fin k → ℕ) (hmono : StrictMono seq) :
    (∑ n ∈ sequenceSet seq hmono, (n : ℚ)⁻¹) = ∑ i : Fin k, (seq i : ℚ)⁻¹ := by
  rw [sequenceSet, sum_map]
  rfl

private theorem sequence_entry_bounds {k : ℕ} (hk : 2 ≤ k)
    {seq : Fin k → ℕ} (hmono : StrictMono seq) (i : Fin k) :
    seq ⟨0, by omega⟩ ≤ seq i ∧ seq i ≤ seq ⟨k - 1, by omega⟩ := by
  refine ⟨hmono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val)), ?_⟩
  apply hmono.monotone
  apply Fin.le_iff_val_le_val.mpr
  change i.val ≤ k - 1
  have := i.isLt
  omega

/-- The eight neighbors are mandatory in the project's strictly increasing sequence
    formulation with maximum gap at most two. -/
theorem successor_common_neighbors_of_max_gap {k : ℕ} (hk : 2 ≤ k)
    (seq : Fin k → ℕ) (hmono : StrictMono seq)
    (hfirst : seq ⟨0, by omega⟩ = r + 1) (hlast : seq ⟨k - 1, by omega⟩ = R + 1)
    (hgap : PCI.max_gap k seq ≤ 2) (hs : ∑ i : Fin k, (seq i : ℚ)⁻¹ = 1)
    {j : ℕ} (hj : j ∈ ({6, 13, 14, 15} : Finset ℕ)) :
    (∃ i : Fin k, seq i = j * T338 - 1) ∧ (∃ i : Fin k, seq i = j * T338 + 1) := by
  let D := sequenceSet seq hmono
  have hmem (n : ℕ) : n ∈ D ↔ ∃ i : Fin k, seq i = n := mem_sequenceSet seq hmono n
  have hD : D ⊆ Icc (r + 1) (R + 1) := by
    intro n hn
    obtain ⟨i, rfl⟩ := (hmem n).mp hn
    apply mem_Icc.mpr
    rw [← hfirst, ← hlast]
    exact sequence_entry_bounds hk hmono i
  have hDsum : ∑ n ∈ D, (n : ℚ)⁻¹ = ((1 : ℤ) : ℚ) := by
    rw [sum_sequenceSet]
    simpa using hs
  have hcover (i : ℕ) (hlo : r + 1 ≤ i) (hhi : i < R + 1) : i ∈ D ∨ i + 1 ∈ D := by
    by_contra! hmiss
    have hleft (t : Fin k) : seq t ≠ i := fun he => hmiss.1 ((hmem _).mpr ⟨t, he⟩)
    have hright (t : Fin k) : seq t ≠ i + 1 := fun he => hmiss.2 ((hmem _).mpr ⟨t, he⟩)
    have hlarge := PCI.gap_three_of_two_missing hk seq (hfirst ▸ hlo)
      (hlast ▸ Nat.succ_le_of_lt hhi) hleft hright
    omega
  obtain ⟨hleft, hright⟩ := successor_common_neighbors hD hDsum hcover hj
  exact ⟨(hmem _).mp hleft, (hmem _).mp hright⟩

private theorem gap_of_integer_forces_small {M : ℕ}
    (hMlo : r ≤ M) (hMhi : M ≤ 16 * T338)
    (hsmall : ∀ D : Finset ℕ, M ∈ D → (∀ n ∈ D, n ≤ M) →
      (∑ n ∈ D, (n : ℚ)⁻¹ = 1) → ∃ n ∈ D, n ≤ 5 * T338) :
    GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  have hpmiss := StepG3C.notTermA_sharp Successor22.p_prime (t := 66) (by decide) (by decide)
    (show 22 * p = 22 * p from rfl) hk seq hmono hfirst hsum
    (hlast ▸ hMhi.trans_lt (by decide : 16 * T338 < 67 * p))
  have hrmiss := StepG3C.notTermA_sharp Successor22.r_prime (t := 3) (by decide) (by decide)
    (show r = 1 * r from (one_mul r).symm) hk seq hmono hfirst hsum
    (hlast ▸ hMhi.trans_lt (by decide : 16 * T338 < 4 * r))
  have hfirst_small : seq ⟨0, by omega⟩ ≤ 5 * T338 := by
    let D := sequenceSet seq hmono
    have hmem (n : ℕ) : n ∈ D ↔ ∃ i : Fin k, seq i = n := mem_sequenceSet seq hmono n
    have hM : M ∈ D := (hmem M).mpr ⟨_, hlast⟩
    have hupper (n : ℕ) (hn : n ∈ D) : n ≤ M := by
      obtain ⟨i, rfl⟩ := (hmem n).mp hn
      rw [← hlast]
      exact (sequence_entry_bounds hk hmono i).2
    have hDsum : ∑ n ∈ D, (n : ℚ)⁻¹ = 1 := (sum_sequenceSet seq hmono).trans hsum
    obtain ⟨n, hn, hnSmall⟩ := hsmall D hM hupper hDsum
    obtain ⟨i, rfl⟩ := (hmem n).mp hn
    exact (sequence_entry_bounds hk hmono i).1.trans hnSmall
  have hfirst_le : seq ⟨0, by omega⟩ ≤ 22 * p :=
    hfirst_small.trans (by decide)
  exact PCI.gap_three_of_two_missing hk seq hfirst_le (hlast ▸ hMlo) hpmiss hrmiss

/-- For maximum 15 * 953^338, every solution with sum 1 would have a gap of at least 3. -/
theorem gapAt_max15 : GapAt (15 * T338) := by
  apply gap_of_integer_forces_small (by decide) (by decide)
  intro D hM hupper hs
  have hs' : ∑ n ∈ D, (n : ℚ)⁻¹ = ((1 : ℤ) : ℚ) := by simpa using hs
  obtain ⟨n, hn, hsmall⟩ := max15_has_small_denominator (by decide : 0 < 338) hM hupper hs'
  exact ⟨n, hn, hsmall.trans (by decide)⟩

/-- For maximum 16 * 953^338, every solution with sum 1 would have a gap of at least 3. -/
theorem gapAt_max16 : GapAt (16 * T338) := by
  apply gap_of_integer_forces_small (by decide) le_rfl
  intro D hM hupper hs
  have hs' : ∑ n ∈ D, (n : ℚ)⁻¹ = ((1 : ℤ) : ℚ) := by simpa using hs
  exact max16_has_small_denominator (by decide : 0 < 338) hM hupper hs'

#print axioms top_layer_patterns_6_16
#print axioms successor_window_bounds
#print axioms successor_top_layer_patterns
#print axioms successor_common_omissions
#print axioms successor_common_neighbors
#print axioms successor_common_neighbors_of_max_gap
#print axioms max15_has_small_denominator
#print axioms max16_has_small_denominator
#print axioms min6_below17_sum_ne_integer
#print axioms min7_max20_sum_ne_integer
#print axioms first_gap_comparisons
#print axioms min6_first_gap_range
#print axioms gapAt_max15
#print axioms gapAt_max16

end Erdos287.MarkedCofactor953
