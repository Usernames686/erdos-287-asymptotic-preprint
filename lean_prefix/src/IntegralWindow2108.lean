import FivePowerWindow2107

namespace Erdos287.IntegralWindow2108

open Finset SixRung CertifiedMaximum

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p : ℕ := (3 * 2959603135) * 2^3307 + 1
def q : ℕ := (7 * 2959603135) * 2^3306 + 1
def n : ℕ := 6*q

/-- Numerator of the Taylor sum through degree d with denominator d!. -/
def numerator : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1)*numerator d + 1

def endpointAt (anchor : ℕ) : ℕ := ((anchor+1)*numerator 510 - 1) / Nat.factorial 510

def endpoint : ℕ := endpointAt n

private theorem taylor (d : ℕ) :
    (numerator d : ℝ) / (d.factorial : ℝ) =
      ∑ j ∈ range (d+1), (1 : ℝ)^j / (j.factorial : ℝ) := by
  induction d with
  | zero => simp [numerator]
  | succ d ih =>
    rw [sum_range_succ, ← ih, numerator, Nat.factorial_succ]
    push_cast
    have hf : (d.factorial : ℝ) ≠ 0 := by positivity
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    simp only [one_pow]
    field_simp

theorem endpointAt_lt_exp (anchor : ℕ)
    (hn : endpointAt anchor * (Nat.factorial 510) < numerator 510 * (anchor+1)) :
    (endpointAt anchor : ℝ) < Real.exp 1 * ((anchor : ℝ) + 1) := by
  have hc : (endpointAt anchor : ℝ) * ((Nat.factorial 510 : ℕ) : ℝ) <
      (numerator 510 : ℝ) * ((anchor : ℝ) + 1) := by exact_mod_cast hn
  have hf : (0 : ℝ) < ((Nat.factorial 510 : ℕ) : ℝ) := by positivity
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 511
  rw [← taylor 510] at he
  calc
    (endpointAt anchor : ℝ) < (numerator 510 : ℝ) * ((anchor : ℝ) + 1) / (Nat.factorial 510 : ℕ) :=
      (lt_div_iff₀ hf).mpr hc
    _ = ((numerator 510 : ℝ) / (Nat.factorial 510 : ℕ)) * ((anchor : ℝ)+1) := by ring
    _ ≤ Real.exp 1 * ((anchor : ℝ)+1) := mul_le_mul_of_nonneg_right he (by positivity)

/-- Both Taylor bounds locate the exact natural floor of the real endpoint. -/
theorem floor_eq_endpointAt (anchor : ℕ)
    (hlower : endpointAt anchor * (Nat.factorial 510) < numerator 510 * (anchor+1))
    (hi : (anchor+1) * (numerator 510 * (Nat.factorial 511 * 511) +
        512 * Nat.factorial 510) <
        (endpointAt anchor+1) * (Nat.factorial 510 * (Nat.factorial 511 * 511))) :
    ⌊Real.exp 1 * ((anchor : ℝ) + 1)⌋₊ = endpointAt anchor := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  refine ⟨(endpointAt_lt_exp anchor hlower).le, ?_⟩
  have he := Real.exp_bound' (x := 1) (n := 511) (by norm_num) (by norm_num) (by decide)
  rw [← taylor 510] at he
  change Real.exp 1 ≤ (numerator 510 : ℝ) / (Nat.factorial 510 : ℕ) +
    1^511 * (511+1) / ((Nat.factorial 511 : ℕ) * (511 : ℝ)) at he
  rw [one_pow, one_mul] at he
  have hr : ((anchor : ℝ)+1) * ((numerator 510 : ℝ) * ((Nat.factorial 511 : ℕ) * (511 : ℝ)) +
        512 * (Nat.factorial 510 : ℕ)) <
        ((endpointAt anchor : ℝ)+1) * ((Nat.factorial 510 : ℕ) * ((Nat.factorial 511 : ℕ) * (511 : ℝ))) := by
    exact_mod_cast hi
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (anchor : ℝ)+1)).trans_lt ?_
  have h510 : (0 : ℝ) < (Nat.factorial 510 : ℕ) := by positivity
  have h511 : (0 : ℝ) < (Nat.factorial 511 : ℕ) := by positivity
  field_simp
  linarith only [hr]

theorem floor_eq_endpoint : ⌊Real.exp 1 * ((n : ℝ) + 1)⌋₊ = endpoint :=
  floor_eq_endpointAt n (by decide) (by decide)

private theorem p_prime : p.Prime :=
  prime_of_proth_certificate (s := 3306) (v := 3 * 2959603135) (b := 11) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3305) (v := 7 * 2959603135) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem exp_mul_minimum_le {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1) :
    Real.exp 1 * ((s ⟨0, by omega⟩ : ℝ) - 1) ≤ (s ⟨k - 1, by omega⟩ : ℝ) := by
  let a := s ⟨0, by omega⟩
  have ha : 1 < (a : ℝ) := by exact_mod_cast hfirst
  have hsumR : (∑ i : Fin k, (1 : ℝ) / s i) = 1 := by
    simpa [one_div] using congrArg (fun z : ℚ => (z : ℝ)) hsum
  have hterm : (1 : ℝ) ≤ ∑ i ∈ range k, (1 : ℝ) / ((a : ℝ) + i) := by
    calc
      1 = ∑ i : Fin k, (1 : ℝ) / s i := hsumR.symm
      _ ≤ ∑ i : Fin k, (1 : ℝ) / ((a : ℝ) + i) := by
        apply sum_le_sum
        intro i _
        have hge := Lower.term_ge s hmono hk i.val i.isLt
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((a : ℝ) + i)) k
  have htel := Lower3.tele a hfirst k
  have hadd : (0 : ℝ) < (a : ℝ) + k - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : (1 : ℝ) ≤ Real.log (((a : ℝ) + k - 1) / ((a : ℝ) - 1)) := by
    rw [Real.log_div hadd.ne' (sub_pos.mpr ha).ne']
    linarith
  have he := (Real.le_log_iff_exp_le (div_pos hadd (sub_pos.mpr ha))).mp hlog
  have hlast := Lower.term_ge s hmono hk (k - 1) (by omega)
  refine ((le_div_iff₀ (sub_pos.mpr ha)).mp he).trans ?_
  have hcast : ↑(a + (k - 1)) ≤ (s ⟨k - 1, by omega⟩ : ℝ) := by exact_mod_cast hlast
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hcast
  linarith

/-- The full sequence theorem through the integer Taylor endpoint. -/
theorem all_maxima {M : ℕ} (hhi : M ≤ endpoint) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  by_cases hold : M ≤ FivePowerWindow2107.upper 3305 2196559665
  · exact FivePowerWindow2107.all_maxima hold hk s hmono hfirst hsum hlast
  have hnlo : n + 1 ≤ M :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (by decide : n ≤ FivePowerWindow2107.upper 3305 2196559665)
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

theorem five_2108 : GapAt (5 * 3^2108) := all_maxima (by decide)

theorem next_five : 5 * 3^2108 ≤ endpoint ∧ endpoint < 5 * 3^2109 := by decide

#print axioms floor_eq_endpoint
#print axioms all_maxima
#print axioms five_2108
#print axioms next_five

end Erdos287.IntegralWindow2108
