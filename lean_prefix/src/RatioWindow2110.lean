import IntegralWindow2110

namespace Erdos287.RatioWindow2110

open SixRung CertifiedMaximum
open IntegralWindow2110 (p q n)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- The original sequence conclusion for minima at most `7 * M / 20`. -/
def RatioGapAt (M : ℕ) : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
    1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
    s ⟨k - 1, by omega⟩ = M → 20 * s ⟨0, by omega⟩ ≤ 7 * M → 3 ≤ PCI.max_gap k s

def Q : ℕ := 20 * p + 2

private theorem p_prime : p.Prime :=
  prime_of_proth_certificate (s := 3309) (v := 3 * 2681322425) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3308) (v := 7 * 2681322425) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

/-- The two certified omissions force a gap or a minimum above both omissions. -/
private theorem gap_or_lower_minimum {M k : ℕ}
    (hlo : IntegralWindow2110.endpoint < M) (hhi : M ≤ Q + 1)
    (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1)
    (hlast : s ⟨k - 1, by omega⟩ = M) :
    3 ≤ PCI.max_gap k s ∨ n + 2 ≤ s ⟨0, by omega⟩ := by
  have hin : n + 1 ≤ M := (by decide : n + 1 ≤ IntegralWindow2110.endpoint).trans hlo.le
  have hq := StepG3C.notTermA_sharp q_prime (t := 17) (by decide) (by decide)
    (show n = 6 * q from rfl) hk s hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : Q + 1 < (17 + 1) * q))
  have hp := StepG3C.notTermA_sharp p_prime (t := 20) (by decide) (by decide)
    (show n + 1 = 7 * p by decide) hk s hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : Q + 1 < (20 + 1) * p))
  by_cases hsmall : s ⟨0, by omega⟩ ≤ n
  · exact Or.inl (PCI.gap_three_of_two_missing hk s hsmall (hlast ▸ hin) hq hp)
  have hfirst_ne := hp ⟨0, by omega⟩
  exact Or.inr (by omega)

theorem ratio_endpoint_extension : IntegralWindow2110.endpoint < Q ∧
    7 * Q < 20 * (n + 2) := by decide

theorem all_ratio_maxima {M : ℕ} (hhi : M ≤ Q) : RatioGapAt M := by
  intro k hk s hmono hfirst hsum hlast hratio
  by_cases hold : M ≤ IntegralWindow2110.endpoint
  · exact IntegralWindow2110.all_maxima hold hk s hmono hfirst hsum hlast
  rcases gap_or_lower_minimum (Nat.lt_of_not_ge hold) (hhi.trans (Nat.le_succ Q))
      hk s hmono hfirst hsum hlast with hgap | hmin
  · exact hgap
  have htoo_small := hratio.trans_lt ((Nat.mul_le_mul_left 7 hhi).trans_lt ratio_endpoint_extension.2)
  omega

theorem successor_ratio_boundary : 20 * (n + 2) ≤ 7 * (Q + 1) ∧
    7 * (Q + 1) < 20 * (n + 3) := by decide

theorem successor_gap_or_minimum {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1)
    (hlast : s ⟨k - 1, by omega⟩ = Q + 1)
    (hratio : 20 * s ⟨0, by omega⟩ ≤ 7 * (Q + 1)) :
    3 ≤ PCI.max_gap k s ∨ s ⟨0, by omega⟩ = n + 2 := by
  rcases gap_or_lower_minimum (ratio_endpoint_extension.1.trans_le (Nat.le_succ Q))
      le_rfl hk s hmono hfirst hsum hlast with hgap | hmin
  · exact Or.inl hgap
  have hupper := hratio.trans_lt successor_ratio_boundary.2
  exact Or.inr (by omega)

#print axioms ratio_endpoint_extension
#print axioms all_ratio_maxima
#print axioms successor_ratio_boundary
#print axioms successor_gap_or_minimum

end Erdos287.RatioWindow2110
