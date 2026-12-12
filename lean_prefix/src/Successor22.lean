import RatioWindow2110

namespace Erdos287.Successor22

open SixRung CertifiedMaximum
open IntegralWindow2108 (endpointAt endpointAt_lt_exp exp_mul_minimum_le floor_eq_endpointAt)
open IntegralWindow2110 (p)
open RatioWindow2110 (RatioGapAt)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def r : ℕ := 22 * p + 1
def R : ℕ := (20 * (r + 1) - 1) / 7
def endpoint : ℕ := endpointAt (22 * p)

theorem p_prime : p.Prime :=
  prime_of_proth_certificate (s := 3309) (v := 3 * 2681322425) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem r_prime : r.Prime := by
  refine prime_of_lucas_certificate (fuel := 3450) (a := 5) (factors := [2, 11, p])
    (by decide) (by decide) (by rfl) ?_ (by rfl)
  intro q hq hdvd
  have hfactor : r - 1 = 2 * (11 * p) := by rfl
  rw [hfactor] at hdvd
  simp only [hq.dvd_mul] at hdvd
  rcases hdvd with htwo | heleven | hp
  · simp [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo]
  · simp [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp heleven]
  · simp [(Nat.prime_dvd_prime_iff_eq hq p_prime).mp hp]

/-- The two adjacent omissions force a gap or a minimum strictly above them. -/
theorem gap_or_minimum {M k : ℕ} (hlo : r ≤ M) (hhi : M ≤ R + 1)
    (hk : 2 ≤ k) (seq : Fin k → ℕ) (hmono : StrictMono seq)
    (hfirst : 1 < seq ⟨0, by omega⟩) (hsum : (∑ i : Fin k, ((seq i : ℚ))⁻¹) = 1)
    (hlast : seq ⟨k - 1, by omega⟩ = M) :
    3 ≤ PCI.max_gap k seq ∨ r + 1 ≤ seq ⟨0, by omega⟩ := by
  have hp := StepG3C.notTermA_sharp p_prime (t := 62) (by decide) (by decide)
    (show 22 * p = 22 * p from rfl) hk seq hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : R + 1 < (62 + 1) * p))
  have hr := StepG3C.notTermA_sharp r_prime (t := 2) (by decide) (by decide)
    (show r = 1 * r from (one_mul r).symm) hk seq hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : R + 1 < (2 + 1) * r))
  by_cases hsmall : seq ⟨0, by omega⟩ ≤ 22 * p
  · exact Or.inl (PCI.gap_three_of_two_missing hk seq hsmall (hlast ▸ hlo) hp hr)
  have hfirst_ne := hr ⟨0, by omega⟩
  change seq ⟨0, by omega⟩ ≠ 22 * p + 1 at hfirst_ne
  change 3 ≤ PCI.max_gap k seq ∨ 22 * p + 1 + 1 ≤ seq ⟨0, by omega⟩
  exact Or.inr (by omega)

theorem ratio_boundary : 7 * R < 20 * (r + 1) ∧
    20 * (r + 1) ≤ 7 * (R + 1) ∧ 7 * (R + 1) < 20 * (r + 2) := by decide

theorem all_ratio_maxima {M : ℕ} (hlo : r ≤ M) (hhi : M ≤ R) : RatioGapAt M := by
  intro k hk seq hmono hfirst hsum hlast hratio
  rcases gap_or_minimum hlo (hhi.trans (Nat.le_succ R)) hk seq hmono hfirst hsum hlast with
    hgap | hminimum
  · exact hgap
  have hupper := hratio.trans_lt ((Nat.mul_le_mul_left 7 hhi).trans_lt ratio_boundary.1)
  omega

theorem successor_gap_or_minimum {k : ℕ} (hk : 2 ≤ k) (seq : Fin k → ℕ)
    (hmono : StrictMono seq) (hfirst : 1 < seq ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((seq i : ℚ))⁻¹) = 1)
    (hlast : seq ⟨k - 1, by omega⟩ = R + 1)
    (hratio : 20 * seq ⟨0, by omega⟩ ≤ 7 * (R + 1)) :
    3 ≤ PCI.max_gap k seq ∨ seq ⟨0, by omega⟩ = r + 1 := by
  rcases gap_or_minimum (by decide : r ≤ R + 1) le_rfl hk seq hmono hfirst hsum hlast with
    hgap | hminimum
  · exact Or.inl hgap
  have hupper := hratio.trans_lt ratio_boundary.2.2
  exact Or.inr (by omega)

theorem floor_eq_endpoint : ⌊Real.exp 1 * (r : ℝ)⌋₊ = endpoint := by
  rw [r, Nat.cast_add, Nat.cast_one]
  exact floor_eq_endpointAt (22 * p) (by decide) (by decide)

theorem endpoint_range : r ≤ endpoint ∧ endpoint ≤ R := by decide

theorem all_maxima {M : ℕ} (hlo : r ≤ M) (hhi : M ≤ endpoint) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  rcases gap_or_minimum hlo ((hhi.trans endpoint_range.2).trans (Nat.le_succ R))
      hk seq hmono hfirst hsum hlast with hgap | hminimum
  · exact hgap
  have ha : (r : ℝ) ≤ (seq ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hminimum
  have bound := exp_mul_minimum_le hk seq hmono hfirst hsum
  rw [hlast] at bound
  have hlower := (mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le).trans bound
  have hstrict : (endpoint : ℝ) < Real.exp 1 * (r : ℝ) := by
    rw [r, Nat.cast_add, Nat.cast_one]
    exact endpointAt_lt_exp (22 * p) (by decide)
  exact False.elim ((not_lt_of_ge (hlower.trans (by exact_mod_cast hhi))) hstrict)

#print axioms p_prime
#print axioms r_prime
#print axioms gap_or_minimum
#print axioms ratio_boundary
#print axioms all_ratio_maxima
#print axioms successor_gap_or_minimum
#print axioms floor_eq_endpoint
#print axioms endpoint_range
#print axioms all_maxima

end Erdos287.Successor22
