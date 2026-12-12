import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos287.Edge

open Finset

/-- A positive prime power dividing exactly one selected denominator rules out
    an integral reciprocal sum. The exponent need not be its exact valuation. -/
theorem onlyMultipleExcluded {D : Finset ℕ} {p e j : ℕ} {z : ℤ}
    (hp : p.Prime) (he : 0 < e) (hpos : ∀ n ∈ D, 0 < n)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) (hd : p ^ e ∣ j)
    (hu : ∀ n ∈ D, n ≠ j → ¬p ^ e ∣ n) : j ∉ D := by
  classical
  intro hj
  letI : Fact p.Prime := ⟨hp⟩
  -- Mathlib's finite-sum valuation lemma asks for a positive function on all naturals.
  let F (n : ℕ) : ℚ := if n = 0 then 1 else (n : ℚ)⁻¹
  have hF (n : ℕ) : 0 < F n := by
    by_cases h : n = 0
    · simp [F, h]
    · have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
      simpa [F, h] using inv_pos.mpr hn
  have hval (n : ℕ) (hn : n ∈ D) : padicValRat p (F n) = -(padicValNat p n : ℤ) := by
    simp only [F, if_neg (hpos n hn).ne', padicValRat.inv, padicValRat.of_nat]
  have hjv := (padicValNat_dvd_iff_le (p := p) (hpos j hj).ne').mp hd
  have hneg : padicValRat p (F j) < 0 := by rw [hval j hj]; omega
  have hsF : ∑ n ∈ D, F n = (z : ℚ) := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro n hn
    simp [F, (hpos n hn).ne']
  have htotal : padicValRat p (∑ n ∈ D, F n) = padicValRat p (F j) := by
    rw [← Finset.add_sum_erase D F hj]
    rcases (D.erase j).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hlt : ∀ n ∈ D.erase j, padicValRat p (F j) < padicValRat p (F n) := by
        intro n hn
        obtain ⟨hnj, hnD⟩ := Finset.mem_erase.mp hn
        have hv : padicValNat p n < e := by
          exact lt_of_not_ge fun hle => hu n hnD hnj
            ((padicValNat_dvd_iff_le (p := p) (hpos n hnD).ne').mpr hle)
        rw [hval j hj, hval n hnD]
        omega
      have hsum := padicValRat.lt_sum_of_lt h hlt hF
      have hrest := Finset.sum_pos (fun i (_ : i ∈ D.erase j) => hF i) h
      rw [padicValRat.add_eq_min (add_pos (hF j) hrest).ne' (hF j).ne' hrest.ne'
        (ne_of_lt hsum), min_eq_left hsum.le]
  rw [hsF, padicValRat.of_int] at htotal
  omega

private theorem multipleIndex {d n b : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hb : n < b*d) (h : d ∣ n) : ∃ c, 0 < c ∧ c < b ∧ n = c*d := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_, ?_, by simpa [Nat.mul_comm] using h⟩
  · by_contra! hc
    simp [show c = 0 by omega] at h
    omega
  · rw [h, Nat.mul_comm b d] at hb
    exact (Nat.mul_lt_mul_left hd).mp hb

/-- The two successive ternary exclusions for every finite denominator set in
    the indicated window, for every integer value of the sum. -/
theorem ternaryOmissions {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hD : ∀ n ∈ D, 3^h < n ∧ n < 4*3^h) (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    2*3^h ∉ D ∧ 3*3^h ∉ D := by
  let T := 3^h
  have ht : 0 < T := pow_pos (by decide : 0 < 3) h
  have hpos : ∀ n ∈ D, 0 < n := fun n hn => lt_trans ht (hD n hn).1
  have hpow : 3^(h+1) = 3*T := by simp [T, pow_succ, Nat.mul_comm]
  have hthree : 3*T ∉ D := by
    apply onlyMultipleExcluded Nat.prime_three (Nat.zero_lt_succ h) hpos hs (hpow ▸ dvd_refl _)
    intro n hn hne hp
    rw [hpow] at hp
    have hn' : n < 4*T := (hD n hn).2
    obtain ⟨c, hc, hc', eq⟩ := multipleIndex (d := 3*T) (b := 2) (by omega)
      (hpos n hn) (by omega) hp
    exact hne (by simpa [show c = 1 by omega] using eq)
  refine ⟨?_, hthree⟩
  apply onlyMultipleExcluded Nat.prime_three hh hpos hs (dvd_mul_left T 2)
  intro n hn hne hp
  obtain ⟨c, hc, hc', eq⟩ := multipleIndex ht (hpos n hn) (hD n hn).2 hp
  have hlow : T < n := (hD n hn).1
  rcases (show c = 1 ∨ c = 2 ∨ c = 3 by omega) with h1 | h2 | h3
  · simp [h1] at eq
    omega
  · exact hne (by simpa [h2] using eq)
  · exact hthree ((by simpa [h3] using eq : n = 3*T) ▸ hn)

/-- A prime in the top half cannot belong to an integral reciprocal sum. -/
theorem upperPrimeOmission {D : Finset ℕ} {p : ℕ} {z : ℤ} (hp : p.Prime)
    (hD : ∀ n ∈ D, 0 < n ∧ n < 2*p) (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    p ∉ D := by
  apply onlyMultipleExcluded (e := 1) hp (by decide) (fun n hn => (hD n hn).1) hs (by simp)
  intro n hn hne hd
  obtain ⟨c, hc, hc', eq⟩ := multipleIndex hp.pos (hD n hn).1 (hD n hn).2 (by simpa using hd)
  exact hne (by simpa [show c = 1 by omega] using eq)

/-- The interval bounds alone suffice for the final branch. -/
theorem reciprocal_sum_lt_one_of_two_mul_lt
    (D : Finset ℕ) (T a M : ℕ) (hD : D ⊆ Finset.Icc a M)
    (ha : 2 * T < a) (hM : M < 4 * T) :
    (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) < 1 := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
  have hcard : D.card < a := by
    have hcard_le := Finset.card_le_card hD
    rw [Nat.card_Icc] at hcard_le
    omega
  calc
    (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) ≤ ∑ _d ∈ D, (1 : ℚ) / (a : ℚ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_left zero_le_one ha_pos
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (hD hd)).1)
    _ = (D.card : ℚ) / (a : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ < 1 := (div_lt_one ha_pos).2 (Nat.cast_lt.mpr hcard)

/-- At distance three the only interior selected edge starts at `u + 1`. -/
theorem interior_selected_edge_iff_of_distance_three
    (D : ℕ → Prop) (u v : ℕ) (distance : v - u = 3)
    (left : ¬ D u) (right : ¬ D v)
    (cover : ∀ j, u ≤ j → j < v → D j ∨ D (j + 1)) (i : ℕ) :
    (u < i ∧ i + 1 < v ∧ D i ∧ D (i + 1)) ↔ i = u + 1 := by
  have hv : u + 3 = v := by omega
  have h₁ : D (u + 1) := (cover u (Nat.le_refl u) (by omega)).resolve_left left
  have h₂ : D (u + 2) := (cover (u + 2) (by omega) (by omega)).resolve_right
    (fun h => right (hv ▸ h))
  constructor
  · rintro ⟨lo, hi, _, _⟩
    omega
  · intro hi
    subst i
    exact ⟨by omega, by omega, h₁, h₂⟩

/-- Endpoints and a gap bound rule out sum one on the entire ternary parameter family. -/
theorem ternaryFamily {D : Finset ℕ} {h a M : ℕ} (hh : 0 < h) (ha : 3^h < a)
    (hlo : 2*3^h ≤ M) (hhi : M < 4*3^h) (hp : (2*3^h+1).Prime)
    (hD : D ⊆ Finset.Icc a M) (hM : M ∈ D)
    (hcover : ∀ i, a ≤ i → i < M → i ∈ D ∨ i+1 ∈ D) :
    ∑ d ∈ D, (1 : ℚ)/(d : ℚ) ≠ 1 := by
  intro hs
  have hz : ∑ d ∈ D, (d : ℚ)⁻¹ = ((1 : ℤ) : ℚ) := by simpa [one_div] using hs
  have hwindow : ∀ n ∈ D, 3^h < n ∧ n < 4*3^h := by
    intro n hn
    obtain ⟨hleft, hright⟩ := Finset.mem_Icc.mp (hD hn)
    exact ⟨lt_of_lt_of_le ha hleft, lt_of_le_of_lt hright hhi⟩
  have htwo := (ternaryOmissions hh hwindow hz).1
  by_cases hfar : 2*3^h < a
  · exact (reciprocal_sum_lt_one_of_two_mul_lt D (3^h) a M hD hfar hhi).ne hs
  by_cases hend : M = 2*3^h
  · exact htwo (hend ▸ hM)
  have hprime := upperPrimeOmission hp (D := D) (fun n hn => by
    have hw := hwindow n hn
    omega) hz
  exact ((hcover (2*3^h) (by omega) (by omega)).elim htwo hprime)

#print axioms onlyMultipleExcluded
#print axioms ternaryOmissions
#print axioms upperPrimeOmission
#print axioms interior_selected_edge_iff_of_distance_three
#print axioms reciprocal_sum_lt_one_of_two_mul_lt
#print axioms ternaryFamily

end Erdos287.Edge
