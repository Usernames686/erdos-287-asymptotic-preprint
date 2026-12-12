import RatioWindow2110

namespace Erdos287.Successor328

open SixRung CertifiedMaximum
open IntegralWindow2108 (endpointAt endpointAt_lt_exp exp_mul_minimum_le floor_eq_endpointAt)
open IntegralWindow2110 (q)
open RatioWindow2110 (RatioGapAt)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def b : ℕ := 9 * q - 1
def s : ℕ := b / 328
def endpoint : ℕ := endpointAt b
def Q : ℕ := (20 * (b + 2) - 1) / 7

theorem adjacent_products : b = 328 * s ∧ b + 1 = 9 * q := by decide

theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3308) (v := 7 * 2681322425) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem floor_eq_endpoint : ⌊Real.exp 1 * ((b : ℝ) + 1)⌋₊ = endpoint :=
  floor_eq_endpointAt b (by decide) (by decide)

theorem endpoint_extension : b + 1 ≤ IntegralWindow2110.endpoint ∧
    IntegralWindow2110.endpoint < endpoint ∧ endpoint < Q ∧ Q < 5 * 3 ^ 2111 := by decide

/-- Both omissions hold through `Q + 1` given the primality of `s`. -/
private theorem gap_or_minimum {M k : ℕ} (hs : s.Prime)
    (hlo : IntegralWindow2110.endpoint < M) (hhi : M ≤ Q + 1)
    (hk : 2 ≤ k) (seq : Fin k → ℕ) (hmono : StrictMono seq)
    (hfirst : 1 < seq ⟨0, by omega⟩) (hsum : (∑ i : Fin k, ((seq i : ℚ))⁻¹) = 1)
    (hlast : seq ⟨k - 1, by omega⟩ = M) :
    3 ≤ PCI.max_gap k seq ∨ b + 2 ≤ seq ⟨0, by omega⟩ := by
  have hb := StepG3C.notTermA_sharp hs (t := 937) (by decide) (by decide)
    adjacent_products.1 hk seq hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : Q + 1 < (937 + 1) * s))
  have hb1 := StepG3C.notTermA_sharp q_prime (t := 25) (by decide) (by decide)
    adjacent_products.2 hk seq hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : Q + 1 < (25 + 1) * q))
  have hin : b + 1 ≤ M := endpoint_extension.1.trans hlo.le
  by_cases hsmall : seq ⟨0, by omega⟩ ≤ b
  · exact Or.inl (PCI.gap_three_of_two_missing hk seq hsmall (hlast ▸ hin) hb hb1)
  have hne := hb1 ⟨0, by omega⟩
  exact Or.inr (by omega)

theorem all_maxima_of_s_prime {M : ℕ} (hs : s.Prime) (hhi : M ≤ endpoint) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  by_cases hold : M ≤ IntegralWindow2110.endpoint
  · exact IntegralWindow2110.all_maxima hold hk seq hmono hfirst hsum hlast
  rcases gap_or_minimum hs (Nat.lt_of_not_ge hold)
      (hhi.trans (endpoint_extension.2.2.1.le.trans (Nat.le_succ Q)))
      hk seq hmono hfirst hsum hlast with hgap | hminimum
  · exact hgap
  have ha : (b : ℝ) + 1 ≤ (seq ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hminimum
  have bound := exp_mul_minimum_le hk seq hmono hfirst hsum
  rw [hlast] at bound
  have hlower := (mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le).trans bound
  exact False.elim ((not_lt_of_ge (hlower.trans (by exact_mod_cast hhi)))
    (endpointAt_lt_exp b (by decide)))

theorem ratio_boundary : 7 * Q < 20 * (b + 2) ∧
    20 * (b + 2) ≤ 7 * (Q + 1) ∧ 7 * (Q + 1) < 20 * (b + 3) := by decide

theorem all_ratio_maxima_of_s_prime {M : ℕ} (hs : s.Prime) (hhi : M ≤ Q) : RatioGapAt M := by
  intro k hk seq hmono hfirst hsum hlast hratio
  by_cases hold : M ≤ IntegralWindow2110.endpoint
  · exact IntegralWindow2110.all_maxima hold hk seq hmono hfirst hsum hlast
  rcases gap_or_minimum hs (Nat.lt_of_not_ge hold) (hhi.trans (Nat.le_succ Q))
      hk seq hmono hfirst hsum hlast with hgap | hminimum
  · exact hgap
  have hupper := hratio.trans_lt ((Nat.mul_le_mul_left 7 hhi).trans_lt ratio_boundary.1)
  omega

theorem successor_gap_or_minimum_of_s_prime {k : ℕ} (hs : s.Prime) (hk : 2 ≤ k) (seq : Fin k → ℕ)
    (hmono : StrictMono seq) (hfirst : 1 < seq ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((seq i : ℚ))⁻¹) = 1)
    (hlast : seq ⟨k - 1, by omega⟩ = Q + 1)
    (hratio : 20 * seq ⟨0, by omega⟩ ≤ 7 * (Q + 1)) :
    3 ≤ PCI.max_gap k seq ∨ seq ⟨0, by omega⟩ = b + 2 := by
  have hlo : IntegralWindow2110.endpoint < Q + 1 :=
    (endpoint_extension.2.1.trans endpoint_extension.2.2.1).trans_le (Nat.le_succ Q)
  rcases gap_or_minimum hs hlo le_rfl hk seq hmono hfirst hsum hlast with hgap | hminimum
  · exact Or.inl hgap
  have hupper := hratio.trans_lt ratio_boundary.2.2
  exact Or.inr (by omega)

#print axioms adjacent_products
#print axioms q_prime
#print axioms floor_eq_endpoint
#print axioms endpoint_extension
#print axioms all_maxima_of_s_prime
#print axioms ratio_boundary
#print axioms all_ratio_maxima_of_s_prime
#print axioms successor_gap_or_minimum_of_s_prime

end Erdos287.Successor328
