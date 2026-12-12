import Successor22
import EcppCandidate2110
import TernaryCarry
import Mathlib.Tactic.IntervalCases

namespace Erdos287.PrimePowerOmissionS2332

open Finset
open Erdos287.EcppChainNumbers (candidate candidate_prime)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def common : ℕ := LemAGen.lcmUpto 2332
def s : ℕ := candidate

theorem s_prime : s.Prime := by
  simpa [s] using candidate_prime

/-- The integer numerator over the selected cofactors. -/
def numerator (J : Finset ℕ) : ℕ := ∑ j ∈ J, common / j

private def totalWeight (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => totalWeight L n + L / n

private theorem numerator_range (n : ℕ) : numerator (range n) = totalWeight common n := by
  induction n with
  | zero => simp [numerator, totalWeight]
  | succ n ih => simp only [numerator, sum_range_succ, totalWeight] at ih ⊢; rw [ih]

private theorem common_dvd {j : ℕ} (hj : j ∈ Icc 1 2332) : j ∣ common :=
  LemAGen.dvd_lcmUpto (mem_Icc.mp hj).1 2332 (mem_Icc.mp hj).2

private theorem numerator_lt {J : Finset ℕ} (hJ : J ⊆ Icc 1 2332) : numerator J < 345 * s := by
  have hle : numerator J ≤ numerator (range 2333) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hJ hj)).2)
    · intros
      exact Nat.zero_le _
  rw [numerator_range] at hle
  exact hle.trans_lt (by decide : totalWeight common 2333 < 345 * s)

private theorem weight_residue {j : ℕ} (hj : j ∈ Icc 1 2332) :
    ((common / j : ℕ) : ZMod 2003) = if j = 2003 then 885 else 0 := by
  by_cases he : j = 2003
  · subst j
    rw [if_pos rfl, ← ZMod.natCast_mod]
    rfl
  have hell : Nat.Prime 2003 := by decide
  obtain ⟨hjpos, hjle⟩ := mem_Icc.mp hj
  have hndvd : ¬ 2003 ∣ j := by
    rintro ⟨m, rfl⟩
    have hm : m = 1 := by omega
    exact he (by rw [hm, mul_one])
  have hdvd : 2003 ∣ (common / j) * j := by
    rw [Nat.div_mul_cancel (common_dvd hj)]
    exact common_dvd (by decide)
  rw [if_neg he, ZMod.natCast_eq_zero_iff]
  exact (hell.dvd_mul.mp hdvd).resolve_right hndvd

private theorem numerator_residue {J : Finset ℕ} (hJ : J ⊆ Icc 1 2332) :
    (numerator J : ZMod 2003) = if 2003 ∈ J then 885 else 0 := by
  rw [numerator, Nat.cast_sum]
  calc
    _ = ∑ j ∈ J, if j = 2003 then (885 : ZMod 2003) else 0 :=
      sum_congr rfl (fun j hj => weight_residue (hJ hj))
    _ = _ := by simp

/-- A multiple of `s` cannot occur as the numerator of a nonempty subcollection. -/
theorem subset_eq_empty_of_dvd_sum_s {J : Finset ℕ} (hJ : J ⊆ Icc 1 2332)
    (hd : s ∣ numerator J) : J = ∅ := by
  by_contra hne
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
  have hjpos : 0 < j := (mem_Icc.mp (hJ hj)).1
  have hw : 0 < common / j := Nat.div_pos
    (Nat.le_of_dvd (LemAGen.lcmUpto_pos 2332) (common_dvd (hJ hj))) hjpos
  have hpos : 0 < numerator J := hw.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hj)
  have hlt := numerator_lt hJ
  have hp : 0 < s := s_prime.pos
  obtain ⟨k, hk⟩ := hd
  rw [hk] at hpos hlt
  have hklo : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hkhi : k ≤ 344 := by
    rw [mul_comm s k] at hlt
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hp).mp hlt)
  have hp_mod : (s : ZMod 2003) = 381 := by
    rw [← ZMod.natCast_mod]
    rfl
  have hres := numerator_residue hJ
  rw [hk, Nat.cast_mul, hp_mod] at hres
  have hbad : ((381 : ZMod 2003) * (k : ZMod 2003) ≠ 0) ∧
      ((381 : ZMod 2003) * (k : ZMod 2003) ≠ 885) := by
    interval_cases k <;> decide
  split at hres
  · exact hbad.2 hres
  · exact hbad.1 hres

/-- Every selected denominator is outside the top `s`-adic layer. -/
theorem no_dvd_of_integer_sum_s {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hD : ∀ n ∈ D, 0 < n ∧ n < 2333 * s ^ h)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) : ∀ n ∈ D, ¬ s ^ h ∣ n := by
  let T := s ^ h
  let J := (Icc 1 2332).filter (fun j => j * T ∈ D)
  have hJ : J ⊆ Icc 1 2332 := filter_subset _ _
  letI : Fact s.Prime := ⟨s_prime⟩
  have hp : 2333 < s := by decide
  have hT : 0 < T := pow_pos s_prime.pos _
  have hval (n : ℕ) (hn : n ∈ D) : padicValNat s n ≤ h := by
    by_contra! hlt
    have hd : s ^ (h + 1) ∣ n :=
      (padicValNat_dvd_iff_le (hD n hn).1.ne').mpr (by omega)
    have hle := Nat.le_of_dvd (hD n hn).1 hd
    rw [pow_succ, mul_comm (s ^ h)] at hle
    have hgt : 2333 * T < s * T := Nat.mul_lt_mul_of_pos_right hp hT
    exact (not_lt_of_ge hle) ((hD n hn).2.trans hgt)
  have hpzero : (s : ZMod s) = 0 :=
    (ZMod.natCast_eq_zero_iff s s).mpr (dvd_refl _)
  have hproj : (∑ n ∈ D, (s : ZMod s) ^ (h - padicValNat s n) *
      (Ternary.unitPart s n : ZMod s)⁻¹) = 0 := by
    have hpr := Ternary.projectReciprocalSum (k := 1) (fun n hn => (hD n hn).1) hval hs
    generalize hm : s ^ (1 : ℕ) = m at hpr
    have hmp : m = s := hm.symm.trans (pow_one s)
    clear hm
    subst m
    simpa only [hpzero, zero_pow hh.ne', mul_zero] using hpr
  have hterm (n : ℕ) (hn : n ∈ D) :
      (s : ZMod s) ^ (h - padicValNat s n) * (Ternary.unitPart s n : ZMod s)⁻¹ =
        if T ∣ n then ((n / T : ℕ) : ZMod s)⁻¹ else 0 := by
    have hd : T ∣ n ↔ h ≤ padicValNat s n :=
      padicValNat_dvd_iff_le (hD n hn).1.ne'
    by_cases hdiv : T ∣ n
    · have he := le_antisymm (hval n hn) (hd.mp hdiv)
      simp only [if_pos hdiv, he, Nat.sub_self, pow_zero, one_mul, Ternary.unitPart, T]
    · have hlt := hd.not.mp hdiv
      have hsub : h - padicValNat s n ≠ 0 := by omega
      simp only [if_neg hdiv, hpzero, zero_pow hsub, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hproj
  have hquot_mem {n : ℕ} (hn : n ∈ D) (hd : T ∣ n) : n / T ∈ J := by
    have hlow : 1 ≤ n / T := Nat.div_pos (Nat.le_of_dvd (hD n hn).1 hd) hT
    have hhigh := (Nat.div_lt_iff_lt_mul hT).mpr (hD n hn).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow, Nat.lt_succ_iff.mp hhigh⟩,
      by rwa [Nat.div_mul_cancel hd]⟩
  have hindex :
      (∑ n ∈ D.filter (fun n => T ∣ n), ((n / T : ℕ) : ZMod s)⁻¹) =
        ∑ j ∈ J, (j : ZMod s)⁻¹ := by
    refine sum_bij' (fun n _ => n / T) (fun j _ => j * T) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      exact hquot_mem (mem_filter.mp hn).1 (mem_filter.mp hn).2
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, dvd_mul_left T j⟩
    · intro n hn
      exact Nat.div_mul_cancel (mem_filter.mp hn).2
    · intro j _
      exact Nat.mul_div_cancel j hT
    · intros
      rfl
  rw [hindex] at hproj
  have hweight (j : ℕ) (hj : j ∈ J) :
      (common : ZMod s) * (j : ZMod s)⁻¹ = ((common / j : ℕ) : ZMod s) := by
    obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp (hJ hj)
    have hjp : ¬ s ∣ j := fun hd =>
      (not_le_of_gt (hjhi.trans_lt (Nat.lt_of_succ_lt hp))) (Nat.le_of_dvd hjlo hd)
    have hinv := ZMod.coe_mul_inv_eq_one j ((s_prime.coprime_iff_not_dvd.mpr hjp).symm)
    calc
      _ = ((common / j : ℕ) : ZMod s) * ((j : ZMod s) * (j : ZMod s)⁻¹) := by
        rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (common_dvd (hJ hj))]
      _ = _ := by rw [hinv, mul_one]
  have hscaled := congrArg (fun x : ZMod s => (common : ZMod s) * x) hproj
  simp only [mul_sum, mul_zero] at hscaled
  rw [sum_congr rfl hweight, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hscaled
  have hempty := subset_eq_empty_of_dvd_sum_s hJ hscaled
  intro n hn hd
  have hmem := hquot_mem hn hd
  rw [hempty] at hmem
  exact notMem_empty _ hmem

/-- A denominator set with maximum `j * s^h` in the stated range has noninteger sum. -/
theorem endpoint_sum_ne_integer_s {D : Finset ℕ} {h j : ℕ} {z : ℤ} (hh : 0 < h)
    (hj : j ≤ 2332) (hD : ∀ n ∈ D, 0 < n ∧ n ≤ j * s ^ h) (hM : j * s ^ h ∈ D) :
    ∑ n ∈ D, (n : ℚ)⁻¹ ≠ (z : ℚ) := by
  intro hs
  have hlt : j * s ^ h < 2333 * s ^ h :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hj) (pow_pos s_prime.pos _)
  exact no_dvd_of_integer_sum_s hh (fun n hn => ⟨(hD n hn).1, (hD n hn).2.trans_lt hlt⟩)
    hs _ hM (dvd_mul_left _ _)

#print axioms subset_eq_empty_of_dvd_sum_s
#print axioms no_dvd_of_integer_sum_s
#print axioms endpoint_sum_ne_integer_s

end Erdos287.PrimePowerOmissionS2332
