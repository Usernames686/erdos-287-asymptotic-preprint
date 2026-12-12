import RatioWindow2110

namespace Erdos287.SuccessorAdjacentIntervals

open SixRung CertifiedMaximum
open IntegralWindow2110 (q p)
open IntegralWindow2108 (exp_mul_minimum_le endpointAt endpointAt_lt_exp floor_eq_endpointAt)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def anchor (m : ℕ) : ℕ := m * q + 1
def endpoint (m : ℕ) : ℕ := 2729258 * anchor m / 1000000
def integralEndpoint (m : ℕ) : ℕ := endpointAt (m * q)
def z : ℕ := 2681322425 * 2 ^ 3309
def r : ℕ := 22 * p + 1
def E : ℕ := 106 * r - 1
def previousAllEndpoint : ℕ := 68231 * (9 * q) / 25000
def W1 : ℕ := 272928105 * r / 100000000
def ratioEndpoint : ℕ := (20 * (r + 1) - 1) / 7

/-- The unformalized pointwise analytic estimate, stated with integer arithmetic. -/
def RatioLowerAt (M : ℕ) : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
    1 < s ⟨0, by omega⟩ →
    (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
    s ⟨k - 1, by omega⟩ = M →
    2729258 * (s ⟨0, by omega⟩ - 1) < 1000000 * M

theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3308) (v := 7 * 2681322425) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem prime_factor_cover {ell m e f : ℕ} (hell : ell.Prime)
    (hf : f.Prime) (hm : m = 2 ^ e * (f * q)) (hdiv : ell ∣ m) :
    ell ∈ [2, f, q] := by
  rw [hm] at hdiv
  rcases (hell.dvd_mul).mp hdiv with htwo | hrest
  · have htwo : ell ∣ 2 := hell.dvd_of_dvd_pow htwo
    simp [(Nat.prime_dvd_prime_iff_eq hell Nat.prime_two).mp htwo]
  · rcases (hell.dvd_mul).mp hrest with hfalse | hq
    · simp [(Nat.prime_dvd_prime_iff_eq hell hf).mp hfalse]
    · simp [(Nat.prime_dvd_prime_iff_eq hell q_prime).mp hq]

theorem n152_prime : (anchor 152).Prime := by
  refine prime_of_lucas_certificate (fuel := 3450) (a := 3)
    (factors := [2, 19, q]) (by decide) (by decide) (by rfl) ?_ (by rfl)
  intro ell hell hdiv
  exact prime_factor_cover (e := 3) hell (by decide) rfl hdiv

theorem n788_prime : (anchor 788).Prime := by
  refine prime_of_lucas_certificate (fuel := 3450) (a := 2)
    (factors := [2, 197, q]) (by decide) (by decide) (by rfl) ?_ (by rfl)
  intro ell hell hdiv
  exact prime_factor_cover (e := 2) hell (by decide) rfl hdiv

/-- Two adjacent omitted integers force either a gap or a larger minimum. -/
theorem gap_or_large_minimum {M N k : ℕ}
    (hN : N ≤ M) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hlast : s ⟨k - 1, by omega⟩ = M)
    (hmiss : ∀ i, s i ≠ N) (hmissNext : ∀ i, s i ≠ N + 1) :
    3 ≤ PCI.max_gap k s ∨ N + 2 ≤ s ⟨0, by omega⟩ := by
  have hnext : N + 1 ≤ s ⟨k - 1, by omega⟩ := by
    have hne := hmiss ⟨k - 1, by omega⟩
    omega
  by_cases hsmall : s ⟨0, by omega⟩ ≤ N
  · exact Or.inl (PCI.gap_three_of_two_missing hk s hsmall hnext hmiss hmissNext)
  · have hne := hmissNext ⟨0, by omega⟩
    exact Or.inr (by omega)

/-- Add the previously proved pointwise ratio estimate to the adjacent omissions. -/
theorem all_maxima_of_ratio_lower {M N : ℕ}
    (hN : N ≤ M) (hcap : 1000000 * M ≤ 2729258 * (N + 1))
    (hratio : RatioLowerAt M)
    (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1)
    (hlast : s ⟨k - 1, by omega⟩ = M)
    (hmiss : ∀ i, s i ≠ N) (hmissNext : ∀ i, s i ≠ N + 1) :
    3 ≤ PCI.max_gap k s := by
  rcases gap_or_large_minimum hN hk s hlast hmiss hmissNext with
    hgap | hlarge
  · exact hgap
  have hstrict := hratio hk s hmono hfirst hsum hlast
  omega

theorem endpoint_bounds : endpoint 152 / q = 414 ∧ endpoint 788 / q = 2150 ∧
    endpoint 152 / anchor 152 = 2 ∧ endpoint 788 / anchor 788 = 2 := by decide

private theorem two_omissions {m M k : ℕ} (hprime : (anchor m).Prime)
    (hQwindow : M < 2151 * q) (hNwindow : M < 3 * anchor m)
    (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1)
    (hlast : s ⟨k - 1, by omega⟩ = M) :
    (∀ i, s i ≠ m * q) ∧ (∀ i, s i ≠ anchor m) := by
  have hNbudget : 2 * LemAGen.lcmUpto 2 < anchor m := by
    rw [show 2 * LemAGen.lcmUpto 2 = 4 by decide, anchor]
    have hq : 4 < q := by decide
    have hm : 0 < m := by
      by_contra hzero
      have heq : m = 0 := by omega
      have hone : anchor m = 1 := by simp [heq, anchor]
      exact (hprime.ne_one hone)
    have hle : q ≤ m * q := by
      simpa using Nat.mul_le_mul_right q hm
    omega
  exact ⟨StepG3C.notTermA_sharp q_prime (t := 2150) (by decide) (by decide) rfl
      hk s hmono hfirst hsum (hlast ▸ hQwindow),
    StepG3C.notTermA_sharp hprime (t := 2) (by decide) hNbudget (a := 1)
      (by simp) hk s hmono hfirst hsum (hlast ▸ hNwindow)⟩

private theorem interval {m M : ℕ} (hprime : (anchor m).Prime)
    (hQwindow : endpoint m < 2151 * q) (hNwindow : endpoint m < 3 * anchor m)
    (hlo : m * q ≤ M) (hhi : M ≤ endpoint m) (hratio : RatioLowerAt M) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  obtain ⟨hQmiss, hNmiss⟩ := two_omissions hprime (hhi.trans_lt hQwindow)
    (hhi.trans_lt hNwindow) hk s hmono hfirst hsum hlast
  have hcap := (Nat.mul_le_mul_right 1000000 hhi).trans
    (Nat.div_mul_le_self (2729258 * anchor m) 1000000)
  exact all_maxima_of_ratio_lower hlo (by simpa [mul_comm, anchor] using hcap)
    hratio hk s hmono hfirst hsum hlast hQmiss hNmiss

theorem first_interval {M : ℕ} (hlo : 152 * q ≤ M)
    (hhi : M ≤ endpoint 152) (hratio : RatioLowerAt M) : GapAt M :=
  interval n152_prime (by decide) (by decide) hlo hhi hratio

theorem second_interval {M : ℕ} (hlo : 788 * q ≤ M)
    (hhi : M ≤ endpoint 788) (hratio : RatioLowerAt M) : GapAt M :=
  interval n788_prime (by decide) (by decide) hlo hhi hratio

private theorem interval_of_integral_bound {m M : ℕ} (hprime : (anchor m).Prime)
    (hQwindow : M < 2151 * q) (hNwindow : M < 3 * anchor m)
    (hlo : m * q ≤ M) (hhi : (M : ℝ) < Real.exp 1 * (anchor m : ℝ)) :
    GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  obtain ⟨hQmiss, hNmiss⟩ := two_omissions hprime hQwindow hNwindow
    hk s hmono hfirst hsum hlast
  rcases gap_or_large_minimum hlo hk s hlast hQmiss hNmiss with hgap | hmin
  · exact hgap
  have hminReal : (anchor m : ℝ) ≤ (s ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hmin
  have hexpbound := exp_mul_minimum_le hk s hmono hfirst hsum
  rw [hlast] at hexpbound
  have hexplower := (mul_le_mul_of_nonneg_left hminReal (Real.exp_pos 1).le).trans hexpbound
  exact False.elim ((not_lt_of_ge hexplower) hhi)

theorem integralEndpoint152_eq : ⌊Real.exp 1 * (anchor 152 : ℝ)⌋₊ =
    integralEndpoint 152 := by
  simpa only [anchor, Nat.cast_add, Nat.cast_one, integralEndpoint] using
    floor_eq_endpointAt (152 * q) (by decide) (by decide)

theorem integralEndpoint788_eq : ⌊Real.exp 1 * (anchor 788 : ℝ)⌋₊ =
    integralEndpoint 788 := by
  simpa only [anchor, Nat.cast_add, Nat.cast_one, integralEndpoint] using
    floor_eq_endpointAt (788 * q) (by decide) (by decide)

theorem first_integral_interval {M : ℕ} (hlo : 152 * q ≤ M)
    (hhi : M ≤ integralEndpoint 152) : GapAt M := by
  apply interval_of_integral_bound n152_prime
    (hhi.trans_lt (by decide)) (hhi.trans_lt (by decide)) hlo
  have hstrict := endpointAt_lt_exp (152 * q) (by decide)
  rw [anchor, Nat.cast_add, Nat.cast_one]
  exact (by exact_mod_cast hhi : (M : ℝ) ≤ (integralEndpoint 152 : ℝ)).trans_lt hstrict

theorem second_integral_interval {M : ℕ} (hlo : 788 * q ≤ M)
    (hhi : M ≤ integralEndpoint 788) : GapAt M := by
  apply interval_of_integral_bound n788_prime
    (hhi.trans_lt (by decide)) (hhi.trans_lt (by decide)) hlo
  have hstrict := endpointAt_lt_exp (788 * q) (by decide)
  rw [anchor, Nat.cast_add, Nat.cast_one]
  exact (by exact_mod_cast hhi : (M : ℝ) ≤ (integralEndpoint 788 : ℝ)).trans_lt hstrict

theorem E_bounds : 788 * q < E ∧ E < integralEndpoint 788 ∧ 3 * E < 8 * anchor 788 := by
  decide

theorem prime_anchor_endpoint_order :
    previousAllEndpoint < W1 ∧ W1 < ratioEndpoint ∧
    ratioEndpoint < 152 * q ∧ 152 * q < endpoint 152 ∧
    endpoint 152 < 788 * q ∧ 788 * q < E ∧
    E < endpoint 788 ∧ endpoint 788 < 10 ^ 1010 := by
  decide

theorem exact_E_margin :
    8 * anchor 788 + 999 = 3 * E + 2152 * z := by
  rfl

/-- The old point E lies in the second unconditional integral interval. -/
theorem E_not_solution : GapAt E :=
  second_integral_interval E_bounds.1.le E_bounds.2.1.le

#print axioms q_prime
#print axioms n152_prime
#print axioms n788_prime
#print axioms gap_or_large_minimum
#print axioms all_maxima_of_ratio_lower
#print axioms endpoint_bounds
#print axioms first_interval
#print axioms second_interval
#print axioms integralEndpoint152_eq
#print axioms integralEndpoint788_eq
#print axioms first_integral_interval
#print axioms second_integral_interval
#print axioms E_bounds
#print axioms prime_anchor_endpoint_order
#print axioms exact_E_margin
#print axioms E_not_solution

end Erdos287.SuccessorAdjacentIntervals
