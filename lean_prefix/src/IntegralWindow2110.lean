import IntegralWindow2109

namespace Erdos287.IntegralWindow2110

open SixRung CertifiedMaximum
open IntegralWindow2108 (endpointAt endpointAt_lt_exp exp_mul_minimum_le floor_eq_endpointAt)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p : ℕ := (3 * 2681322425) * 2^3310 + 1
def q : ℕ := (7 * 2681322425) * 2^3309 + 1
def n : ℕ := 6*q
def endpoint : ℕ := endpointAt n

theorem floor_eq_endpoint : ⌊Real.exp 1 * ((n : ℝ) + 1)⌋₊ = endpoint :=
  floor_eq_endpointAt n (by decide) (by decide)

private theorem p_prime : p.Prime :=
  prime_of_proth_certificate (s := 3309) (v := 3 * 2681322425) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3308) (v := 7 * 2681322425) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem all_maxima {M : ℕ} (hhi : M ≤ endpoint) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  by_cases hold : M ≤ IntegralWindow2109.endpoint
  · exact IntegralWindow2109.all_maxima hold hk s hmono hfirst hsum hlast
  have hnlo : n + 1 ≤ M :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (by decide : n ≤ IntegralWindow2109.endpoint)
      (Nat.lt_of_not_ge hold))
  have hq := StepG3C.notTermA_sharp q_prime (t := 16) (by decide) (by decide)
    (show n = 6*q from rfl) hk s hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : endpoint < (16+1)*q))
  have hp := StepG3C.notTermA_sharp p_prime (t := 19) (by decide) (by decide)
    (show n+1 = 7*p by decide) hk s hmono hfirst hsum
    (hlast ▸ hhi.trans_lt (by decide : endpoint < (19+1)*p))
  by_cases hsmall : s ⟨0, by omega⟩ ≤ n
  · exact PCI.gap_three_of_two_missing hk s hsmall (hlast ▸ hnlo) hq hp
  have hfirst_ne := hp ⟨0, by omega⟩
  have ha : n+1+1 ≤ s ⟨0, by omega⟩ := by omega
  have haR : (n : ℝ)+1 ≤ (s ⟨0, by omega⟩ : ℝ)-1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast ha
  have bound := exp_mul_minimum_le hk s hmono hfirst hsum
  rw [hlast] at bound
  have hlow := (mul_le_mul_of_nonneg_left haR (Real.exp_pos 1).le).trans bound
  exact False.elim ((not_lt_of_ge (hlow.trans (by exact_mod_cast hhi)))
    (endpointAt_lt_exp n (by decide)))

theorem five_2110 : GapAt (5 * 3^2110) := all_maxima (by decide)
theorem next_five : 5 * 3^2110 ≤ endpoint ∧ endpoint < 5 * 3^2111 := by decide

#print axioms floor_eq_endpoint
#print axioms all_maxima
#print axioms five_2110
#print axioms next_five

end Erdos287.IntegralWindow2110
