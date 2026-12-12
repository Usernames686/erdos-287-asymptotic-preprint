import CofactorSmallRoot3000
import SuccessorAdjacentIntervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace Erdos287.PowerNeighbor44029

open Finset
open SixRung (GapAt)
open CertifiedMaximum (prime_of_lucas_certificate)
open IntegralWindow2110 (q)
open PrimePowerOmissionS2332 (s)
open SuccessorAdjacentIntervals (integralEndpoint)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p : ℕ := 44029
def T : ℕ := p ^ 217
def n : ℕ := 4 * T
def R : ℕ := n + 1
def probe : ℕ := 3524 * s - 3

theorem p_prime : p.Prime := by norm_num [p]

theorem R_prime : R.Prime := by
  refine prime_of_lucas_certificate (fuel := 3450) (a := 2) (factors := [2, p])
    (by decide +kernel) (by decide +kernel) rfl ?_ rfl
  intro ell hell hdiv
  rw [show R - 1 = 2 ^ 2 * p ^ 217 from rfl] at hdiv
  rcases hell.dvd_mul.mp hdiv with htwo | hp
  · simp [(Nat.prime_dvd_prime_iff_eq hell Nat.prime_two).mp (hell.dvd_of_dvd_pow htwo)]
  · simp [(Nat.prime_dvd_prime_iff_eq hell p_prime).mp (hell.dvd_of_dvd_pow hp)]

/-- Below `8 * p ^ h`, a positive denominator in an integral reciprocal sum
    cannot be divisible by `p ^ h`. -/
theorem no_dvd_of_integer_sum {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hD : ∀ d ∈ D, 0 < d ∧ d < 8 * p ^ h)
    (hs : ∑ d ∈ D, (d : ℚ)⁻¹ = (z : ℚ)) : ∀ d ∈ D, ¬ p ^ h ∣ d := by
  let P := p ^ h
  let J := (Icc 1 7).filter (fun j => j * P ∈ D)
  have hJ : J ⊆ Icc 1 7 := filter_subset _ _
  have hP : 0 < P := pow_pos p_prime.pos _
  have hp8 : 8 < p := by decide
  letI : Fact p.Prime := ⟨p_prime⟩
  have hval (d : ℕ) (hd : d ∈ D) : padicValNat p d ≤ h := by
    by_contra! hlt
    have hdvd : p ^ (h + 1) ∣ d :=
      (padicValNat_dvd_iff_le (hD d hd).1.ne').mpr (by omega)
    have hle := Nat.le_of_dvd (hD d hd).1 hdvd
    rw [pow_succ, mul_comm (p ^ h)] at hle
    exact ((hD d hd).2.trans (Nat.mul_lt_mul_of_pos_right hp8 hP)).not_ge hle
  have hpzero : (p : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
  have hproj : (∑ d ∈ D, (p : ZMod p) ^ (h - padicValNat p d) *
      (Ternary.unitPart p d : ZMod p)⁻¹) = 0 := by
    have hpr := Ternary.projectReciprocalSum (k := 1) (fun d hd => (hD d hd).1) hval hs
    generalize hm : p ^ (1 : ℕ) = m at hpr
    have hmp : m = p := hm.symm.trans (pow_one p)
    clear hm
    subst m
    simpa only [hpzero, zero_pow hh.ne', mul_zero] using hpr
  have hterm (d : ℕ) (hd : d ∈ D) :
      (p : ZMod p) ^ (h - padicValNat p d) * (Ternary.unitPart p d : ZMod p)⁻¹ =
        if P ∣ d then ((d / P : ℕ) : ZMod p)⁻¹ else 0 := by
    have hdvd : P ∣ d ↔ h ≤ padicValNat p d :=
      padicValNat_dvd_iff_le (hD d hd).1.ne'
    by_cases hdiv : P ∣ d
    · have he := le_antisymm (hval d hd) (hdvd.mp hdiv)
      simp only [if_pos hdiv, he, Nat.sub_self, pow_zero, one_mul, Ternary.unitPart, P]
    · have hlt := hdvd.not.mp hdiv
      have hsub : h - padicValNat p d ≠ 0 := by omega
      simp only [if_neg hdiv, hpzero, zero_pow hsub, zero_mul]
  rw [sum_congr rfl hterm, ← sum_filter] at hproj
  have hquot {d : ℕ} (hd : d ∈ D) (hdiv : P ∣ d) : d / P ∈ J := by
    have hlo := Nat.div_pos (Nat.le_of_dvd (hD d hd).1 hdiv) hP
    have hhi := (Nat.div_lt_iff_lt_mul hP).mpr (hD d hd).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, Nat.lt_succ_iff.mp hhi⟩,
      by rwa [Nat.div_mul_cancel hdiv]⟩
  have hindex : (∑ d ∈ D.filter (P ∣ ·), ((d / P : ℕ) : ZMod p)⁻¹) =
      ∑ j ∈ J, (j : ZMod p)⁻¹ := by
    refine sum_bij' (fun d _ => d / P) (fun j _ => j * P) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact hquot (mem_filter.mp hd).1 (mem_filter.mp hd).2
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, dvd_mul_left P j⟩
    · intro d hd
      exact Nat.div_mul_cancel (mem_filter.mp hd).2
    · intro j _
      exact Nat.mul_div_cancel j hP
    · intros
      rfl
  rw [hindex] at hproj
  have hweight (j : ℕ) (hj : j ∈ J) :
      (420 : ZMod p) * (j : ZMod p)⁻¹ = ((420 / j : ℕ) : ZMod p) := by
    obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp (hJ hj)
    have hjp : ¬ p ∣ j := fun hd =>
      (hjhi.trans_lt (Nat.lt_of_succ_lt hp8)).not_ge (Nat.le_of_dvd hjlo hd)
    have hinv := ZMod.coe_mul_inv_eq_one j ((p_prime.coprime_iff_not_dvd.mpr hjp).symm)
    have hj420 : j ∣ 420 := by interval_cases j <;> decide
    calc
      _ = ((420 / j : ℕ) : ZMod p) * ((j : ZMod p) * (j : ZMod p)⁻¹) := by
        rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hj420]
        rfl
      _ = _ := by rw [hinv, mul_one]
  have hscaled := congrArg (fun x : ZMod p => (420 : ZMod p) * x) hproj
  simp only [mul_sum, mul_zero] at hscaled
  rw [sum_congr rfl hweight, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hscaled
  have hlt : (∑ j ∈ J, (420 / j : ℕ)) < p :=
    (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => Nat.zero_le _)).trans_lt
      (show (∑ j ∈ Icc 1 7, (420 / j : ℕ)) < p by decide +kernel)
  intro d hd hdiv
  have hj := hquot hd hdiv
  have hjlo := (mem_Icc.mp (hJ hj)).1
  have hjhi := (mem_Icc.mp (hJ hj)).2
  have hw : 0 < 420 / (d / P) := Nat.div_pos (hjhi.trans (by decide)) hjlo
  have hpos := hw.trans_le (single_le_sum (f := fun j => 420 / j)
    (fun _ _ => Nat.zero_le _) hj)
  exact hlt.not_ge (Nat.le_of_dvd hpos hscaled)

/-- All choices of minimum denominator are excluded for `4*T ≤ M < 8*T`. -/
theorem gap {M : ℕ} (hlo : n ≤ M) (hhi : M < 8 * T) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  obtain ⟨hDpos, hDlast, hDsum⟩ := StepAB.setup hk seq hmono hfirst hsum
  have hDint : (∑ d ∈ image seq univ, (d : ℚ)⁻¹) = ((1 : ℤ) : ℚ) := by
    simpa using hDsum
  have hmiss (i : Fin k) : seq i ≠ n := by
    intro he
    exact no_dvd_of_integer_sum (h := 217) (by decide)
      (fun d hd => ⟨hDpos d hd, (hDlast d hd).trans_lt (hlast ▸ hhi)⟩)
      hDint (seq i) (mem_image_of_mem seq (mem_univ i))
      (he.symm ▸ dvd_mul_left T 4)
  have hRwindow : M < 2 * R := hhi.trans (by decide +kernel)
  have hmissNext : ∀ i, seq i ≠ n + 1 := by
    exact StepG3C.notTermA_sharp R_prime (t := 1) (by decide) (by decide +kernel)
      (show R = 1 * R from (one_mul R).symm) hk seq hmono hfirst hsum (hlast ▸ hRwindow)
  rcases SuccessorAdjacentIntervals.gap_or_large_minimum hlo hk seq hlast hmiss hmissNext with
    hgap | hlarge
  · exact hgap
  have hleft := PCI.two_mul_first_le_last hk seq hmono (by omega) hsum
  rw [hlast] at hleft
  change 4 * T + 2 ≤ seq ⟨0, by omega⟩ at hlarge
  omega

theorem window_bounds : R < 3001 * s ∧ 3001 * s < 3301 * s ∧
    3301 * s ≤ probe ∧ probe < 152 * q ∧ 152 * q < 8 * T ∧
    152 * q / T = 7 := by decide +kernel

theorem probe_eq : probe = 2 * MinusNeighbor1762.N - 1 := by decide +kernel

theorem first_gap_interval {M : ℕ} (hlo : 3301 * s ≤ M) (hhi : M ≤ 152 * q) : GapAt M :=
  gap ((show n ≤ 3301 * s by decide +kernel).trans hlo) (hhi.trans_lt window_bounds.2.2.2.2.1)

theorem probe_excluded : GapAt probe :=
  first_gap_interval window_bounds.2.2.1 window_bounds.2.2.2.1.le

/-- The two previously verified ranges and the new omission interval form a continuous prefix. -/
theorem through_first_integral_endpoint {M : ℕ} (hM : M ≤ integralEndpoint 152) : GapAt M := by
  by_cases hprior : M < 3001 * s
  · exact CofactorSmallRoot3000.through_3001s hprior
  by_cases hnext : 152 * q ≤ M
  · exact SuccessorAdjacentIntervals.first_integral_interval hnext hM
  exact gap ((show n ≤ 3001 * s by decide +kernel).trans (Nat.le_of_not_gt hprior))
    ((Nat.lt_of_not_ge hnext).trans window_bounds.2.2.2.2.1)

theorem through_first_integral_floor {M : ℕ}
    (hM : M ≤ ⌊Real.exp 1 * (SuccessorAdjacentIntervals.anchor 152 : ℝ)⌋₊) : GapAt M := by
  rw [SuccessorAdjacentIntervals.integralEndpoint152_eq] at hM
  exact through_first_integral_endpoint hM

#print axioms p_prime
#print axioms R_prime
#print axioms no_dvd_of_integer_sum
#print axioms gap
#print axioms window_bounds
#print axioms probe_eq
#print axioms first_gap_interval
#print axioms probe_excluded
#print axioms through_first_integral_endpoint
#print axioms through_first_integral_floor

end Erdos287.PowerNeighbor44029
