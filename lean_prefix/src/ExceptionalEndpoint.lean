import QuarterPrimePair
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset

namespace Erdos287.ExceptionalEndpoint

open Finset Erdos287.SixRung Erdos287.QuarterPrimePair

/-- In the permitted cofactor interval, compress contributions with a common
small denominator to a single bounded integer. -/
theorem distinct_compressed_subsums_le (I : Finset ℕ) (L t : ℕ) (hL : L ≠ 0)
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ t) :
    ((I.powerset).image (fun (S : Finset ℕ) => ∑ i ∈ S, (1 : ℚ) / (i : ℚ))).card ≤
      (1 + L * t) * 2 ^ (I.filter (fun i => ¬ i ∣ L)).card := by
  classical
  let B := I.filter (fun i => ¬ i ∣ L)
  let f : ℕ × Finset ℕ → ℚ := fun (m, V) => (m : ℚ) / L + ∑ i ∈ V, (1 : ℚ) / i
  have hc : ((I.powerset).image (fun (S : Finset ℕ) => ∑ i ∈ S, (1 : ℚ) / (i : ℚ))) ⊆
      ((range (1 + L * t) ×ˢ B.powerset).image f) := by
    intro z hz
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hz
    have hSI := mem_powerset.mp hS
    let U := S.filter (fun i => i ∣ L)
    let V := S.filter (fun i => ¬ i ∣ L)
    let m := ∑ i ∈ U, L / i
    have hm : m ≤ L * t := by
      calc
        m ≤ ∑ i ∈ U, L := sum_le_sum (fun i _ => Nat.div_le_self _ _)
        _ = L * U.card := by simp [Nat.mul_comm]
        _ ≤ L * t := Nat.mul_le_mul_left L (by
          calc
            U.card ≤ (Icc 1 t).card := card_le_card (by
              intro i hi
              exact mem_Icc.mpr (hI i (hSI (mem_filter.mp hi).1)))
            _ = t := by simp)
    have hV : V ∈ B.powerset := mem_powerset.mpr (by
      intro i hi
      exact mem_filter.mpr ⟨hSI (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)
    refine mem_image.mpr ⟨(m, V), mem_product.mpr ⟨mem_range.mpr (by omega), hV⟩, ?_⟩
    have hf : (m : ℚ) / L = ∑ i ∈ U, (1 : ℚ) / i := by
      simp only [m, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have hd := (mem_filter.mp hi).2
      have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hI i (hSI (mem_filter.mp hi).1)).1)
      have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast hL
      rw [Nat.cast_div hd (by exact_mod_cast hi0)]
      field_simp
    change ((m : ℚ) / L + ∑ i ∈ V, (1 : ℚ) / i) = _
    rw [hf]
    exact sum_filter_add_sum_filter_not S (fun i => i ∣ L) (fun i => (1 : ℚ) / i)
  calc
    _ ≤ (((range (1 + L * t)) ×ˢ B.powerset).image f).card := card_le_card hc
    _ ≤ ((range (1 + L * t)) ×ˢ B.powerset).card := card_image_le
    _ = _ := by simp [B]

section

set_option exponentiation.threshold 20000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def endStar : ℕ := 272920 * n / 100000

/-- Irregular coordinates in the interval `ceil(v/3) ≤ i ≤ v`. -/
def irregulars (L v : ℕ) : Finset ℕ :=
  (Icc 1 v).filter (fun i => v ≤ 3 * i ∧ L % i ≠ 0)

private theorem irregulars_succ (L v : ℕ) :
    (irregulars L (v + 1)).card = (irregulars L v).card +
      (if L % (v + 1) ≠ 0 then 1 else 0) -
      (if v % 3 = 0 ∧ 0 < v / 3 ∧ L % (v / 3) ≠ 0 then 1 else 0) := by
  let A := if L % (v + 1) ≠ 0 then insert (v + 1) (irregulars L v) else irregulars L v
  have hav : v + 1 ∉ irregulars L v := by simp [irregulars]
  have hA : A.card = (irregulars L v).card + (if L % (v + 1) ≠ 0 then 1 else 0) := by
    by_cases h : L % (v + 1) ≠ 0
    · simp [A, h, card_insert_of_notMem hav]
    · simp [A, not_not.mp h]
  rw [← hA]
  by_cases hdel : v % 3 = 0 ∧ 0 < v / 3 ∧ L % (v / 3) ≠ 0
  · have hmem : v / 3 ∈ A := by
      have hm : v / 3 ∈ irregulars L v := by
        simp only [irregulars, mem_filter, mem_Icc]
        exact ⟨⟨hdel.2.1, by omega⟩, by omega, hdel.2.2⟩
      by_cases h : L % (v + 1) ≠ 0
      · simp [A, h, hm]
      · simp [A, not_not.mp h, hm]
    have hf : irregulars L (v + 1) = A.erase (v / 3) := by
      ext i
      have sentry : i ≤ v → (v + 1 ≤ 3 * i ↔ v ≤ 3 * i ∧ i ≠ v / 3) := by omega
      have hd : v / 3 ≠ v + 1 := by omega
      by_cases h : L % (v + 1) ≠ 0
      · simp only [A, if_pos h, irregulars, mem_filter, mem_Icc, mem_erase, mem_insert]
        by_cases hi : i = v + 1 <;> (try subst i) <;> simp_all <;> omega
      · simp only [A, if_neg h, irregulars, mem_filter, mem_Icc, mem_erase]
        by_cases hi : i = v + 1 <;> (try subst i) <;> simp_all <;> omega
    rw [hf, if_pos hdel]
    exact Nat.eq_sub_of_add_eq (card_erase_add_one hmem)
  · have hf : irregulars L (v + 1) = A := by
      ext i
      have sentry (h1 : 1 ≤ i) (h2 : L % i ≠ 0) : v + 1 ≤ 3 * i ↔ v ≤ 3 * i := by
        constructor
        · omega
        · intro hv
          by_contra hi
          have he : v = 3 * i := by omega
          exact hdel ⟨by omega, by omega, by rwa [show v / 3 = i by omega]⟩
      by_cases h : L % (v + 1) ≠ 0
      · simp only [A, if_pos h, irregulars, mem_filter, mem_Icc, mem_insert]
        by_cases hi : i = v + 1 <;> (try subst i) <;> simp_all <;> omega
      · simp only [A, if_neg h, irregulars, mem_filter, mem_Icc]
        by_cases hi : i = v + 1 <;> (try subst i) <;> simp_all <;> omega
    rw [hf, if_neg hdel, Nat.sub_zero]

private def maximumIrregulars (L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | v + 1 =>
    let (current, greatest) := maximumIrregulars L v
    let next := current + (if L % (v + 1) ≠ 0 then 1 else 0) -
      (if v % 3 = 0 ∧ 0 < v / 3 ∧ L % (v / 3) ≠ 0 then 1 else 0)
    (next, max greatest next)

private theorem maximumIrregulars_spec (L v : ℕ) :
    (maximumIrregulars L v).1 = (irregulars L v).card ∧
      ∀ j ≤ v, (irregulars L j).card ≤ (maximumIrregulars L v).2 := by
  induction v with
  | zero =>
      have he : irregulars L 0 = ∅ := by
        ext i
        simp only [irregulars, mem_filter, mem_Icc, notMem_empty, iff_false]
        omega
      simp [maximumIrregulars, he]
  | succ v ih =>
      have hc : (maximumIrregulars L (v + 1)).1 = (irregulars L (v + 1)).card := by
        simpa only [maximumIrregulars, ih.1] using (irregulars_succ L v).symm
      refine ⟨hc, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · subst j
        rw [← hc]
        exact le_max_right _ _
      · exact (ih.2 j (by omega)).trans (le_max_left _ _)

/-- Independent finite-window count, with a witness attaining the maximum. -/
theorem irregulars_9400 :
    (∀ v ≤ 9400, (irregulars (LemAGen.lcmUpto 650) v).card ≤ 2288) ∧
      (irregulars (LemAGen.lcmUpto 650) 9397).card = 2288 := by
  have h := maximumIrregulars_spec (LemAGen.lcmUpto 650) 9400
  have hm : (maximumIrregulars (LemAGen.lcmUpto 650) 9400).2 = 2288 := rfl
  refine ⟨fun v hv => (h.2 v hv).trans_eq hm, ?_⟩
  exact (maximumIrregulars_spec (LemAGen.lcmUpto 650) 9397).1.symm.trans rfl

/-- The total number of distinct cofactor sums in all allowed intervals. -/
theorem cofactor_sums_9400_card :
    let L := LemAGen.lcmUpto 650
    let sums := (Icc 1 9400).biUnion (fun v =>
      (((Icc 1 v).filter (fun i => v ≤ 3 * i)).powerset).image
        (fun (S : Finset ℕ) => ∑ i ∈ S, (1 : ℚ) / (i : ℚ)))
    sums.card ≤ 9400 * (1 + L * 9400) * 2 ^ 2288 := by
  let L := LemAGen.lcmUpto 650
  let values (v : ℕ) : Finset ℚ :=
    (((Icc 1 v).filter (fun i => v ≤ 3 * i)).powerset).image
      (fun (S : Finset ℕ) => ∑ i ∈ S, (1 : ℚ) / (i : ℚ))
  change ((Icc 1 9400).biUnion values).card ≤ _
  have hL : L ≠ 0 := (LemAGen.lcmUpto_pos 650).ne'
  calc
    _ ≤ ∑ v ∈ Icc 1 9400, (values v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ Icc (1 : ℕ) 9400, (1 + L * 9400) * 2 ^ 2288 := by
      apply sum_le_sum
      intro v hv
      let I := (Icc 1 v).filter (fun i => v ≤ 3 * i)
      have ht := (mem_Icc.mp hv).2
      have hcount : (I.filter (fun i => ¬ i ∣ L)).card ≤ 2288 := by
        have he : I.filter (fun i => ¬ i ∣ L) = irregulars L v := by
          ext i
          simp only [I, irregulars, mem_filter, Nat.dvd_iff_mod_eq_zero]
          tauto
        rw [he]
        exact irregulars_9400.1 v ht
      have hcard := distinct_compressed_subsums_le I L 9400 hL (fun i hi =>
        let h := mem_Icc.mp (mem_filter.mp hi).1
        ⟨h.1, h.2.trans ht⟩)
      exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcount))
    _ = _ := by simp [L, mul_assoc]

/-- Integer budget inputs for the exceptional prime loss in the analytic estimate. -/
theorem compressed_budget :
    let t : ℕ := 9400
    let k := t * (1 + LemAGen.lcmUpto 650 * t) * 2 ^ 2288
    t ^ 2 < 10 ^ 998 ∧ 4 ^ t * t ^ 7 < (10 ^ 998) ^ 6 ∧
      1000 * 2300 * 15 * k * t < 10 ^ 998 := by decide

/-- The exact harmonic sum in the analytic omission estimate. -/
noncomputable def harmonic (t : ℕ) : ℝ := ∑ i ∈ Icc 1 t, (1 : ℝ) / i

noncomputable def windowBound (t : ℕ) (x : ℝ) : ℝ :=
  (harmonic t - 1 / 2 - Real.exp 1 / (t - Real.exp 1)) / x -
    harmonic t / (4 * (x - Real.log t) ^ 2)

/-- Once the analytic window estimate implies `a ≤ n`, the exact omission
certificates give the stated gap for the entire additional finite interval. -/
theorem final_interval_of_minimum_bound
    (hminimum : ∀ {M k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
      s ⟨k - 1, by omega⟩ = M → endpoint < M → M ≤ endStar → PCI.max_gap k s ≤ 2 →
      s ⟨0, by omega⟩ ≤ n)
    {M : ℕ} (hlo : end6 < M) (hhi : M ≤ endStar) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  by_cases hearly : M ≤ endpoint
  · exact from_G3 hlo hearly hk s hmono hfirst hsum hlast
  by_contra hgap
  have hlo' : endpoint < M := Nat.lt_of_not_ge hearly
  have hn := hminimum hk s hmono hfirst hsum hlast hlo' hhi (by omega)
  have hqMiss := StepG3C.notTermA_sharp q_prime (t := 5) (by decide) (by decide)
    (show n = 2 * q from rfl) hk s hmono hfirst hsum (hlast ▸ hhi.trans_lt (by decide))
  have hpMiss := StepG3C.notTermA_sharp p_prime (t := 8) (by decide) (by decide)
    (show n + 1 = 3 * p by decide) hk s hmono hfirst hsum (hlast ▸ hhi.trans_lt (by decide))
  exact hgap (PCI.gap_three_of_two_missing hk s hn
    (hlast ▸ (show n + 1 ≤ endpoint by decide).trans hlo'.le) hqMiss hpMiss)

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

private theorem finite_log_bounds {M : ℕ} (hlo : endpoint < M) (hhi : M ≤ endStar) :
    (2299 : ℝ) < Real.log M ∧ Real.log (M : ℝ) < 2300 ∧
      (2290 : ℝ) < Real.log M - Real.log 9400 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨(Real.lt_log_iff_exp_lt hM).mpr ?_, (Real.log_lt_iff_lt_exp hM).mpr ?_, ?_⟩
  · have h := exp_lt_ratio_of_certificate (k := 2299) (M := endpoint + 1) (t := 1) (by decide) (by decide)
    exact (by simpa using h : Real.exp 2299 < ((endpoint + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast hlo)
  · exact lt_of_le_of_lt (by exact_mod_cast hhi) (below_exp_of_certificate (k := 2300) (M := endStar) (by decide))
  · rw [← Real.log_div hM.ne' (by norm_num)]
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    have h := exp_lt_ratio_of_certificate (k := 2290) (M := endpoint + 1) (t := 9400) (by decide) (by decide)
    exact (by simpa using h : Real.exp 2290 < ((endpoint + 1 : ℕ) : ℝ) / 9400).trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num))

private theorem finite_window_margin {x : ℝ} (hx1 : 2299 < x) (hx2 : x < 2300)
    (hs : 2290 < x - Real.log 9400) :
    (4009 / 1000000 : ℝ) < windowBound 9400 x - 1 / (1000 * x) := by
  let H := harmonic 9400
  have hH : (972568845 / 100000000 : ℝ) ≤ H := harmonic_9400_lower
  have hH0 : 0 ≤ H := by linarith
  have hx : 0 < x := by linarith
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hEe : Real.exp 1 / (9400 - Real.exp 1) ≤ (3 / 9397 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hnum : 0 ≤ H - 1 / 2 - 3 / 9397 := by linarith
  have hmain : (H - 1 / 2 - 3 / 9397) / 2300 ≤
      (H - 1 / 2 - Real.exp 1 / (9400 - Real.exp 1)) / x := by
    calc
      _ ≤ (H - 1 / 2 - 3 / 9397) / x := div_le_div_of_nonneg_left hnum hx hx2.le
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  have herr : H / (4 * (x - Real.log 9400) ^ 2) ≤ H / (4 * 2290 ^ 2) := by
    apply div_le_div_of_nonneg_left hH0 (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs.le _) (by norm_num)
  have hloss : (1 : ℝ) / (1000 * x) ≤ 1 / (1000 * 2299) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul_of_nonneg_left hx1.le (by norm_num))
  have hconst : (4009 / 1000000 : ℝ) <
      (H - 1 / 2 - 3 / 9397) / 2300 - H / (4 * 2290 ^ 2) - 1 / (1000 * 2299) := by
    linarith
  unfold windowBound
  change (4009 / 1000000 : ℝ) < (H - 1 / 2 - Real.exp 1 / (9400 - Real.exp 1)) / x -
    H / (4 * (x - Real.log 9400) ^ 2) - 1 / (1000 * x)
  linarith

private theorem exp_final_margin : (272920 / 100000 : ℝ) < Real.exp (1 + (4009 / 1000000 : ℝ)) := by
  have hb := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4009 / 1000000 by norm_num)
  rw [Real.exp_add]
  calc
    _ < ((2718281 : ℝ) / 1000000) * (1 + (4009 / 1000000 : ℝ) + (4009 / 1000000 : ℝ) ^ 2 / 2) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith [Real.exp_one_gt_d9]) hb (by norm_num) (Real.exp_pos _).le

/-- Precise sequence form of the analytic omission estimate (6) on the final interval. -/
def WindowEstimate : Prop :=
  ∀ {M k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ → (∑ i : Fin k, ((s i : ℚ))⁻¹) = 1 →
    s ⟨k - 1, by omega⟩ = M → endpoint < M → M ≤ endStar → PCI.max_gap k s ≤ 2 →
    1 + windowBound 9400 (Real.log M) - 1 / (1000 * Real.log M) <
      Real.log ((M : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1))

/-- The analytic estimate (6) closes the certified interval through its integer endpoint. -/
theorem final_interval_of_window_estimate (hwindow : WindowEstimate)
    {M : ℕ} (hlo : end6 < M) (hhi : M ≤ endStar) : GapAt M := by
  refine final_interval_of_minimum_bound (M := M) ?_ hlo hhi
  intro N k hk s hmono hfirst hsum hlast hNlo hNhi hgap
  by_contra hmin
  have ha : 0 < (s ⟨0, by omega⟩ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hfirst)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by decide)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have han' : (n : ℝ) ≤ (s ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show n + 1 ≤ s ⟨0, by omega⟩ by omega)
  have hfloor : (endStar : ℝ) ≤ (272920 : ℝ) * n / 100000 := by
    unfold endStar
    simpa using (Nat.cast_div_le (α := ℝ) (m := 272920 * n) (n := 100000))
  have hratio : (N : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1) ≤ 272920 / 100000 := by
    calc
      _ ≤ (N : ℝ) / n := div_le_div_of_nonneg_left hN.le hn han'
      _ ≤ (endStar : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hNhi) hn.le
      _ ≤ _ := by
        apply (div_le_iff₀ hn).mpr
        convert hfloor using 1
        ring
  obtain ⟨hx1, hx2, hs⟩ := finite_log_bounds hNlo hNhi
  have hb := finite_window_margin hx1 hx2 hs
  have hl := hwindow hk s hmono hfirst hsum hlast hNlo hNhi hgap
  have hlarge : 1 + (4009 / 1000000 : ℝ) < Real.log ((N : ℝ) / ((s ⟨0, by omega⟩ : ℝ) - 1)) := by
    linarith
  have he := (Real.lt_log_iff_exp_lt (div_pos hN ha)).mp hlarge
  linarith [exp_final_margin]

theorem endStar_bracket : endpoint < endStar ∧ 5 * 3 ^ 2091 ≤ endStar ∧
    endStar < 5 * 3 ^ 2092 := by decide

end

#print axioms distinct_compressed_subsums_le
#print axioms final_interval_of_minimum_bound
#print axioms irregulars_9400
#print axioms cofactor_sums_9400_card
#print axioms compressed_budget
#print axioms finite_log_bounds
#print axioms harmonic_9400_lower
#print axioms final_interval_of_window_estimate
#print axioms endStar_bracket

end Erdos287.ExceptionalEndpoint
