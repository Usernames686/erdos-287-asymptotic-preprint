import ExceptionalEndpoint
import FourFivePair

namespace Erdos287.FinalPairEndpoint

open Finset Erdos287.SixRung Erdos287.FourFivePair Erdos287.ExceptionalEndpoint

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Closed endpoint on the final four/five-times-prime row. -/
def finalEnd : ℕ := 272919 * n₂ / 100000

private def scaledHarmonic : ℕ → ℕ
  | 0 => 0
  | j + 1 => scaledHarmonic j + 100000000 / (j + 1)

private theorem scaledHarmonic_lower (t : ℕ) : (scaledHarmonic t : ℝ) / 100000000 ≤ harmonic t := by
  have hrepr (v : ℕ) : harmonic v = ∑ j ∈ range v, (1 : ℝ) / (1 + j : ℕ) := by
    unfold harmonic
    rw [show Icc 1 v = Ico 1 (v + 1) by ext j; simp, sum_Ico_eq_sum_range]
    simp
  rw [hrepr]
  induction t with
  | zero => simp [scaledHarmonic]
  | succ j ih =>
    rw [scaledHarmonic, Nat.cast_add, add_div, sum_range_succ]
    apply add_le_add ih
    calc
      _ ≤ (100000000 : ℝ) / ((j : ℝ) + 1) / 100000000 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 100000000) (n := j + 1))
      _ = _ := by push_cast; ring

private theorem harmonic_9400_lower : (972568845 / 100000000 : ℝ) ≤ harmonic 9400 := by
  have h : scaledHarmonic 9400 = 972568845 := rfl
  simpa only [h, Nat.cast_ofNat] using scaledHarmonic_lower 9400

private theorem exp_lt_ratio_of_certificate {k M t : ℕ}
    (ht : 0 < t) (h : t * 2718282 ^ k < M * 1000000 ^ k) : Real.exp k < (M : ℝ) / t := by
  have he : Real.exp 1 < (2718282 : ℝ) / 1000000 := by linarith [Real.exp_one_lt_d9]
  have he' : Real.exp (k : ℝ) ≤ ((2718282 : ℝ) / 1000000) ^ k := by
    have hp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by simpa using Real.exp_nat_mul 1 k
    rw [hp]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he.le _
  refine he'.trans_lt ?_
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < t), mul_comm]
  exact_mod_cast h

private theorem below_exp_of_certificate {k M : ℕ}
    (h : M * 1000000 ^ k < 2718281 ^ k) : (M : ℝ) < Real.exp k := by
  have he : (2718281 : ℝ) / 1000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he' : ((2718281 : ℝ) / 1000000) ^ k ≤ Real.exp (k : ℝ) := by
    have hp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by simpa using Real.exp_nat_mul 1 k
    rw [hp]
    exact pow_le_pow_left₀ (by positivity) he.le _
  refine lt_of_lt_of_le ?_ he'
  rw [div_pow, lt_div_iff₀ (by positivity)]
  exact_mod_cast h

private theorem finite_log_bounds {M : ℕ} (hlo : e₂ < M) (hhi : M ≤ finalEnd) :
    (2301 : ℝ) < Real.log M ∧ Real.log (M : ℝ) < 2302 ∧
      (2292 : ℝ) < Real.log M - Real.log 9400 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨(Real.lt_log_iff_exp_lt hM).mpr ?_, (Real.log_lt_iff_lt_exp hM).mpr ?_, ?_⟩
  · have h := exp_lt_ratio_of_certificate (k := 2301) (M := e₂ + 1) (t := 1) (by decide) (by decide)
    exact (by simpa using h : Real.exp 2301 < ((e₂ + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast hlo)
  · exact lt_of_le_of_lt (by exact_mod_cast hhi) (below_exp_of_certificate (k := 2302) (M := finalEnd) (by decide))
  · rw [← Real.log_div hM.ne' (by norm_num)]
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    have h := exp_lt_ratio_of_certificate (k := 2292) (M := e₂ + 1) (t := 9400) (by decide) (by decide)
    exact (by simpa using h : Real.exp 2292 < ((e₂ + 1 : ℕ) : ℝ) / 9400).trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num))

private theorem finite_window_margin {x : ℝ} (hx1 : 2301 < x) (hx2 : x < 2302)
    (hs : 2292 < x - Real.log 9400) :
    (4006 / 1000000 : ℝ) < windowBound 9400 x - 1 / (1000 * x) := by
  let H := harmonic 9400
  have hH : (972568845 / 100000000 : ℝ) ≤ H := harmonic_9400_lower
  have hH0 : 0 ≤ H := by linarith
  have hx : 0 < x := by linarith
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hEe : Real.exp 1 / (9400 - Real.exp 1) ≤ (3 / 9397 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hnum : 0 ≤ H - 1 / 2 - 3 / 9397 := by linarith
  have hmain : (H - 1 / 2 - 3 / 9397) / 2302 ≤
      (H - 1 / 2 - Real.exp 1 / (9400 - Real.exp 1)) / x := by
    calc
      _ ≤ (H - 1 / 2 - 3 / 9397) / x := div_le_div_of_nonneg_left hnum hx hx2.le
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  have herr : H / (4 * (x - Real.log 9400) ^ 2) ≤ H / (4 * 2292 ^ 2) := by
    apply div_le_div_of_nonneg_left hH0 (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs.le _) (by norm_num)
  have hloss : (1 : ℝ) / (1000 * x) ≤ 1 / (1000 * 2301) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul_of_nonneg_left hx1.le (by norm_num))
  have hconst : (4006 / 1000000 : ℝ) <
      (H - 1 / 2 - 3 / 9397) / 2302 - H / (4 * 2292 ^ 2) - 1 / (1000 * 2301) := by
    linarith
  unfold windowBound
  change (4006 / 1000000 : ℝ) < (H - 1 / 2 - Real.exp 1 / (9400 - Real.exp 1)) / x -
    H / (4 * (x - Real.log 9400) ^ 2) - 1 / (1000 * x)
  linarith

private theorem exp_final_margin : (272919 / 100000 : ℝ) < Real.exp (1 + (4006 / 1000000 : ℝ)) := by
  have hb := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4006 / 1000000 by norm_num)
  rw [Real.exp_add]
  calc
    _ < ((2718281 : ℝ) / 1000000) * (1 + (4006 / 1000000 : ℝ) + (4006 / 1000000 : ℝ) ^ 2 / 2) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith [Real.exp_one_gt_d9]) hb (by norm_num) (Real.exp_pos _).le

/-- Once the analytic window estimate implies `a ≤ n₂`, the exact omission
certificates give the stated gap for the entire additional finite interval. -/
theorem gap_of_minimum_bound
    (hminimum : ∀ {M k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
      s ⟨k - 1, by omega⟩ = M → e₂ < M → M ≤ finalEnd → PCI.max_gap k s ≤ 2 →
      s ⟨0, by omega⟩ ≤ n₂)
    {M : ℕ} (hlo : end6 < M) (hhi : M ≤ finalEnd) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  by_cases hearly : M ≤ e₂
  · exact from_G3 hlo hearly hk s hmono hfirst hsum hlast
  by_contra hgap
  have hlo' : e₂ < M := Nat.lt_of_not_ge hearly
  have hn := hminimum hk s hmono hfirst hsum hlast hlo' hhi (by omega)
  have hqMiss := StepG3C.notTermA_sharp q₂_prime (t := 10) (by decide) (by decide)
    (show n₂ = 4 * q₂ from rfl) hk s hmono hfirst hsum (hlast ▸ hhi.trans_lt (by decide))
  have hpMiss := StepG3C.notTermA_sharp p₂_prime (t := 13) (by decide) (by decide)
    (show n₂ + 1 = 5 * p₂ by decide) hk s hmono hfirst hsum (hlast ▸ hhi.trans_lt (by decide))
  exact hgap (PCI.gap_three_of_two_missing hk s hn
    (hlast ▸ (show n₂ + 1 ≤ e₂ by decide).trans hlo'.le) hqMiss hpMiss)

/-- Precise sequence form of the analytic omission estimate (6) on the final interval. -/
def FinalWindowEstimate : Prop :=
  ∀ {M k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
    s ⟨k - 1, by omega⟩ = M → e₂ < M → M ≤ finalEnd → PCI.max_gap k s ≤ 2 →
    1 + windowBound 9400 (Real.log M) - 1 / (1000 * Real.log M) <
      Real.log ((M : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1))

/-- The analytic estimate (6) closes the certified interval through its integer endpoint. -/
theorem gap_of_final_window (hwindow : FinalWindowEstimate)
    {M : ℕ} (hlo : end6 < M) (hhi : M ≤ finalEnd) : GapAt M := by
  refine gap_of_minimum_bound (M := M) ?_ hlo hhi
  intro N k hk s hmono hfirst hsum hlast hNlo hNhi hgap
  by_contra hmin
  have ha : 0 < (s ⟨0, by omega⟩ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hfirst)
  have hn : (0 : ℝ) < n₂ := by exact_mod_cast (show 0 < n₂ by decide)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have han' : (n₂ : ℝ) ≤ (s ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show n₂ + 1 ≤ s ⟨0, by omega⟩ by omega)
  have hfloor : (finalEnd : ℝ) ≤ (272919 : ℝ) * n₂ / 100000 := by
    unfold finalEnd
    simpa using (Nat.cast_div_le (α := ℝ) (m := 272919 * n₂) (n := 100000))
  have hratio : (N : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1) ≤ 272919 / 100000 := by
    calc
      _ ≤ (N : ℝ) / n₂ := div_le_div_of_nonneg_left hN.le hn han'
      _ ≤ (finalEnd : ℝ) / n₂ := div_le_div_of_nonneg_right (by exact_mod_cast hNhi) hn.le
      _ ≤ _ := by
        apply (div_le_iff₀ hn).mpr
        convert hfloor using 1
        ring
  obtain ⟨hx1, hx2, hs⟩ := finite_log_bounds hNlo hNhi
  have hb := finite_window_margin hx1 hx2 hs
  have hl := hwindow hk s hmono hfirst hsum hlast hNlo hNhi hgap
  have hlarge : 1 + (4006 / 1000000 : ℝ) < Real.log ((N : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1)) := by
    linarith
  have he := (Real.lt_log_iff_exp_lt (div_pos hN ha)).mp hlarge
  linarith [exp_final_margin]

theorem endpoint_certificate :
    e₂ < finalEnd ∧ 272919 * n₂ - 100000 * finalEnd = 97596 ∧
      5 * 3 ^ 2093 ≤ finalEnd ∧ finalEnd < 5 * 3 ^ 2094 := by decide


/-- Independently selected row with its left endpoint inside the old elementary chain. -/
def p₃ : ℕ := 824757615 * 2 ^ 3288 + 1
def q₃ : ℕ := 4123788075 * 2 ^ 3286 + 1
def n₃ : ℕ := 4 * q₃
def e₃ : ℕ := 27 * n₃ / 10

theorem p₃_prime : p₃.Prime :=
  prime_of_proth_certificate (s := 3287) (v := 824757615) (b := 13) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q₃_prime : q₃.Prime :=
  prime_of_proth_certificate (s := 3285) (v := 4123788075) (b := 7) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

/-- This new pair closes the whole additional interval using elementary omissions. -/
theorem third_interval {M : ℕ} (hlo : e₂ < M) (hhi : M ≤ e₃) : GapAt M := by
  apply gapAt_of_pair (p := q₃) (q := p₃) (n := n₃) (d := 4) (e := 5)
    (t := 10) (u := 13) q₃_prime p₃_prime rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)
  · exact (show n₃ + 1 ≤ e₂ + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

theorem from_G3_through_third {M : ℕ} (hlo : end6 < M) (hhi : M ≤ e₃) : GapAt M := by
  by_cases hearly : M ≤ e₂
  · exact FourFivePair.from_G3 hlo hearly
  · exact third_interval (Nat.lt_of_not_ge hearly) hhi

theorem bracket_third : e₂ < finalEnd ∧ finalEnd < 5 * 3 ^ 2094 ∧
    5 * 3 ^ 2094 ≤ e₃ ∧ e₃ < 5 * 3 ^ 2095 := by decide

theorem frozen_successor : GapAt (finalEnd + 1) := third_interval (by decide) (by decide)

theorem five_2094 : GapAt (5 * 3 ^ 2094) := third_interval (by decide) (by decide)

end

#print axioms endpoint_certificate
#print axioms gap_of_minimum_bound
#print axioms gap_of_final_window

#print axioms p₃_prime
#print axioms q₃_prime
#print axioms third_interval
#print axioms from_G3_through_third
#print axioms bracket_third
#print axioms frozen_successor
#print axioms five_2094

end Erdos287.FinalPairEndpoint
