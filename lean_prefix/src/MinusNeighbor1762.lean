import PrimePowerOmissionS2332
import MarkedCofactor953
import Successor328
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.CharP.Frobenius

namespace Erdos287.MinusNeighbor1762

open SixRung (GapAt)
open PrimePowerOmissionS2332 (s s_prime no_dvd_of_integer_sum_s)
open Successor22 (r R)
open MarkedCofactor953 (W2)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def N : ℕ := 1762 * s - 1

theorem next_eq : N + 1 = 1762 * s := by decide

theorem window_bounds : r + 1 < N ∧ N + 1 < W2 ∧ W2 < R ∧
    R + 1 < 2333 * s ∧ 2333 * s < 2 * N ∧ 2333 * s < 152 * IntegralWindow2110.q := by
  decide

/-- Any counterexample in this window would have to omit two consecutive integers. -/
theorem all_maxima_of_prime (hprime : N.Prime) {M : ℕ}
    (hlo : N ≤ M) (hhi : M < 2333 * s) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  have hcap := hhi.trans window_bounds.2.2.2.2.1
  have hmiss := StepG3C.notTermA_sharp hprime (t := 1) (by decide) (by decide)
    (show N = 1 * N from (one_mul N).symm) hk seq hmono hfirst hsum (hlast ▸ hcap)
  obtain ⟨hDpos, hDlast, hDsum⟩ := StepAB.setup hk seq hmono hfirst hsum
  have hDint : (∑ n ∈ Finset.image seq Finset.univ, (n : ℚ)⁻¹) = ((1 : ℤ) : ℚ) := by
    simpa using hDsum
  have hmissNext (i : Fin k) : seq i ≠ N + 1 := by
    intro he
    have hno := no_dvd_of_integer_sum_s (h := 1) (by decide)
      (fun n hn => ⟨hDpos n hn, by simpa only [pow_one] using
        ((hDlast n hn).trans_lt (hlast ▸ hhi))⟩) hDint (seq i)
      (Finset.mem_image_of_mem seq (Finset.mem_univ i))
    exact hno (by rw [he, next_eq, pow_one]; exact dvd_mul_left s 1762)
  have hleft := PCI.two_mul_first_le_last hk seq hmono (by omega) hsum
  have hfirst_le : seq ⟨0, by omega⟩ ≤ N := by omega
  have hlast_ge : N + 1 ≤ seq ⟨k - 1, by omega⟩ := by
    have hlast_ne := hmiss ⟨k - 1, by omega⟩
    omega
  exact PCI.gap_three_of_two_missing hk seq hfirst_le hlast_ge hmiss hmissNext

/-- In particular, the first successor beyond the `20a ≤ 7M` interval is excluded for all minima. -/
theorem ratio_successor_of_prime (hprime : N.Prime) : GapAt (R + 1) :=
  all_maxima_of_prime hprime (by decide) window_bounds.2.2.2.1

/-- Return the consecutive traces at indices `n` and `n+1` modulo `m`. -/
def tracePairMod (m t : ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (2 % m, t % m)
  | fuel + 1, n =>
    let (a, b) := tracePairMod m t fuel (n / 2)
    let even := (a * a - 2) % m
    let odd := (a * b - t) % m
    let nextEven := (b * b - 2) % m
    if n % 2 = 0 then (even, odd) else (odd, nextEven)

private abbrev trace (a b : K) [CommRing K] (n : ℕ) : K := a ^ n + b ^ n

private theorem trace_even [CommRing K] {a b : K} (hab : a * b = 1) (n : ℕ) :
    trace a b (2 * n) = trace a b n * trace a b n - 2 := by
  have hpow : a ^ n * b ^ n = 1 := by rw [← mul_pow, hab, one_pow]
  rw [trace, pow_mul, pow_mul, pow_two, pow_two, trace]
  linear_combination -2 * hpow

private theorem trace_odd [CommRing K] {a b t : K} (hab : a * b = 1) (ht : a + b = t)
    (n : ℕ) : trace a b (2 * n + 1) = trace a b n * trace a b (n + 1) - t := by
  have hpow : a ^ n * b ^ n = 1 := by rw [← mul_pow, hab, one_pow]
  simp only [trace, pow_succ, mul_comm 2 n, pow_mul]
  linear_combination -(a + b) * hpow - ht

private theorem tracePairMod_correct [CommRing K] {m t : ℤ} (hm : (m : K) = 0)
    {a b : K} (hab : a * b = 1) (ht : a + b = (t : K)) (fuel n : ℕ)
    (hn : n < 2 ^ fuel) :
    (((tracePairMod m t fuel n).1 : ℤ) : K) = trace a b n ∧
      (((tracePairMod m t fuel n).2 : ℤ) : K) = trace a b (n + 1) := by
  have hmod (x : ℤ) : ((x % m : ℤ) : K) = (x : K) := by
    have he := congrArg (Int.cast : ℤ → K) (Int.emod_add_mul_ediv x m)
    simpa only [Int.cast_add, Int.cast_mul, hm, zero_mul, zero_add, mul_zero, add_zero] using he
  induction fuel generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    subst n
    simp [tracePairMod, hmod, trace, ← ht]
    norm_num
  | succ fuel ih =>
    have hhalf : n / 2 < 2 ^ fuel := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hn
    obtain ⟨ha, hb⟩ := ih (n / 2) hhalf
    rw [tracePairMod]
    by_cases he : n % 2 = 0
    · have hn' : n = 2 * (n / 2) := by omega
      simp only [if_pos he, hmod, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ha, hb]
      exact ⟨by simpa only [← hn'] using (trace_even hab (n / 2)).symm,
        by simpa only [← hn'] using (trace_odd hab ht (n / 2)).symm⟩
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      have hn'' : n + 1 = 2 * (n / 2 + 1) := by omega
      simp only [if_neg he, hmod, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ha, hb]
      exact ⟨by simpa only [← hn'] using (trace_odd hab ht (n / 2)).symm,
        by simpa only [← hn''] using (trace_even hab (n / 2 + 1)).symm⟩

open Polynomial in
/-- A Lucas trace certificate from a prime factor of `m + 1` larger than `√m + 1`. -/
theorem prime_of_trace_certificate {m p k fuel : ℕ} {t : ℤ}
    (hp : p.Prime) (hm : 1 < m) (hm' : m + 1 = k * p) (hsq : m < (p - 1) ^ 2)
    (hf : k * p < 2 ^ fuel) (hkf : k < 2 ^ fuel)
    (hfull : (tracePairMod (m : ℤ) t fuel (m + 1)).1 = 2)
    (hshort : Int.gcd ((tracePairMod (m : ℤ) t fuel k).1 - 2) m = 1) : m.Prime := by
  by_contra hcomposite
  let l := m.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hldvd : l ∣ m := Nat.minFac_dvd m
  have hlsq : l ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomposite
  letI : Fact l.Prime := ⟨hl⟩
  let f : (ZMod l)[X] := X ^ 2 + 1 - C (t : ZMod l) * X
  let K := f.SplittingField
  have hdeg : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · simpa using (degree_X_pow_add_C (R := ZMod l) (n := 2) (by decide) 1)
    · change degree (C (t : ZMod l) * X) < degree (X ^ 2 + C 1)
      rw [degree_X_pow_add_C (by decide)]
      exact (degree_C_mul_X_le _).trans_lt (by decide)
  obtain ⟨a, ha⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero (by
    rw [degree_map_eq_of_injective (algebraMap (ZMod l) K).injective, hdeg]
    decide)
  have ha' : a ^ 2 + 1 = (t : K) * a := by
    apply sub_eq_zero.mp
    simpa only [f, C_eq_intCast, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_intCast,
      eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_intCast] using ha
  let b : K := (t : K) - a
  have hab : a * b = 1 := by dsimp [b]; linear_combination -ha'
  have ht : a + b = (t : K) := by dsimp [b]; ring
  have ha0 : a ≠ 0 := fun h => by simp [h] at hab
  have hm0 : (m : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod l) K), (ZMod.natCast_eq_zero_iff m l).mpr hldvd,
      map_zero]
  have htrace := (tracePairMod_correct (show ((m : ℤ) : K) = 0 by simpa using hm0)
    hab ht fuel (k * p) hf).1
  rw [hm'] at hfull
  rw [hfull] at htrace
  norm_cast at htrace
  have hprod (j : ℕ) : a ^ j * b ^ j = 1 := by rw [← mul_pow, hab, one_pow]
  have hpowsq : (a ^ (k * p) - 1) ^ 2 = 0 := by
    dsimp [trace] at htrace
    linear_combination -(a ^ (k * p)) * htrace - hprod (k * p)
  have hpow : a ^ (k * p) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpowsq)
  have hshort_ne : a ^ k ≠ 1 := by
    intro he
    have hb : b ^ k = 1 := by simpa [he] using hprod k
    have hs := (tracePairMod_correct (show ((m : ℤ) : K) = 0 by simpa using hm0)
      hab ht fuel k hkf).1
    simp only [trace, he, hb, one_add_one_eq_two] at hs
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hshort
    have hcontr := congrArg (Int.cast : ℤ → K) hxy
    simp [Int.cast_add, Int.cast_mul, Int.cast_sub, hs, hm0] at hcontr
  have horder : orderOf (a ^ k) = p := by
    have hd := orderOf_dvd_of_pow_eq_one (by simpa [pow_mul] using hpow : (a ^ k) ^ p = 1)
    exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left (orderOf_eq_one_iff.not.mpr hshort_ne)
  have hF : (a ^ l) ^ 2 + 1 = (t : K) * a ^ l := by
    have he := congrArg (frobenius K l) ha'
    simpa only [map_add, map_pow, map_one, map_mul, map_intCast] using he
  have hroot : a ^ l = a ∨ a ^ l = b := by
    have he : (a ^ l - a) * (a ^ l - b) = 0 := by
      linear_combination hF - (a ^ l) * ht + hab
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hbound : p ≤ l + 1 := by
    rcases hroot with he | he
    · have hpred : a ^ (l - 1) = 1 := by
        apply mul_right_cancel₀ ha0
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hl.one_lt.le, he]
      have hd : p ∣ l - 1 := by
        rw [← horder, orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm k, pow_mul, hpred, one_pow]
      exact (Nat.le_of_dvd (by have := hl.two_le; omega) hd).trans (by omega)
    · have hsucc : a ^ (l + 1) = 1 := by rw [pow_succ, he, mul_comm, hab]
      have hd : p ∣ l + 1 := by
        rw [← horder, orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm k, pow_mul, hsucc, one_pow]
      exact Nat.le_of_dvd (by omega) hd
  have hle : (p - 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact (not_lt_of_ge (hle.trans hlsq)) hsq

private theorem trace_full_1762 : (tracePairMod (N : ℤ) 15 3380 (N + 1)).1 = 2 := by
  rfl

private theorem trace_short_1762 : Int.gcd ((tracePairMod (N : ℤ) 15 3380 1762).1 - 2) N = 1 := by
  rfl

/-- The parameter 15 certificate, using only the known prime `s` and closed arithmetic. -/
theorem N_prime : N.Prime :=
  prime_of_trace_certificate s_prime (by decide) next_eq (by decide) (by decide) (by decide)
    trace_full_1762 trace_short_1762

/-- The whole half-open interval is excluded for every possible first denominator. -/
theorem all_maxima {M : ℕ} (hlo : N ≤ M) (hhi : M < 2333 * s) : GapAt M :=
  all_maxima_of_prime N_prime hlo hhi


theorem integral_seam_bounds : r < Successor328.endpoint ∧ Successor328.endpoint < N ∧
    N < Successor22.endpoint ∧ Successor22.endpoint < 2333 * s := by
  decide

/-- The two integral windows and the adjacent-omission interval cover every maximum below `2333*s`. -/
theorem through_2333s {M : ℕ} (hhi : M < 2333 * s) : GapAt M := by
  obtain ⟨hr, _, hN, _⟩ := integral_seam_bounds
  by_cases hleft : M ≤ Successor328.endpoint
  · have hs : Successor328.s = s := by decide
    exact Successor328.all_maxima_of_s_prime (hs ▸ s_prime) hleft
  by_cases hright : N ≤ M
  · exact all_maxima hright hhi
  exact Successor22.all_maxima (hr.trans (lt_of_not_ge hleft)).le
    ((lt_of_not_ge hright).trans hN).le

/-- The first maximum after the old ratio endpoint is excluded for all minima. -/
theorem ratio_successor : GapAt (R + 1) := ratio_successor_of_prime N_prime

#print axioms tracePairMod_correct
#print axioms prime_of_trace_certificate
#print axioms trace_full_1762
#print axioms trace_short_1762
#print axioms N_prime
#print axioms all_maxima
#print axioms integral_seam_bounds
#print axioms through_2333s
#print axioms ratio_successor

#print axioms next_eq
#print axioms window_bounds
#print axioms all_maxima_of_prime
#print axioms ratio_successor_of_prime

end Erdos287.MinusNeighbor1762
