import PowerNeighbor44029

namespace Erdos287.ArchivedPrime1232

open Finset
open SixRung (GapAt)
open SuccessorAdjacentIntervals (integralEndpoint)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def P : ℕ := IntegralWindow2109.p
def B : ℕ := 1232 * P
def N : ℕ := B - 1
def T : ℕ := PowerNeighbor44029.T

theorem P_prime : P.Prime := IntegralWindow2109.p_prime

theorem next_eq : N + 1 = B := by decide +kernel

private theorem trace_full :
    (MinusNeighbor1762.tracePairMod (N : ℤ) 3 3380 (N + 1)).1 = 2 := by
  rfl

private theorem trace_short :
    Int.gcd ((MinusNeighbor1762.tracePairMod (N : ℤ) 3 3380 1232).1 - 2) N = 1 := by
  rfl

/-- The trace-3 Lucas certificate for the left neighbor of the archived prime multiple. -/
theorem N_prime : N.Prime :=
  MinusNeighbor1762.prime_of_trace_certificate P_prime (by decide +kernel)
    next_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) trace_full trace_short

theorem probe_bounds : N ≤ 22 * T ∧ 22 * T < 2 * N ∧ 22 * T < 1410 * P := by
  decide +kernel

/-- All possible minima at the maximum `22 * 44029^217` are excluded. -/
theorem probe_excluded : GapAt (22 * 44029 ^ 217) := by
  change GapAt (22 * T)
  intro k hk seq hmono hfirst hsum hlast
  have hmiss := StepG3C.notTermA_sharp N_prime (t := 1) (by decide) (by decide +kernel)
    (show N = 1 * N from (one_mul N).symm) hk seq hmono hfirst hsum
    (hlast ▸ probe_bounds.2.1)
  have hmissB := StepG3C.notTermA_sharp P_prime (t := 1409) (by decide) (by decide +kernel)
    (show B = 1232 * P from rfl) hk seq hmono hfirst hsum (hlast ▸ probe_bounds.2.2)
  have hmissNext : ∀ i, seq i ≠ N + 1 := next_eq.symm ▸ hmissB
  rcases SuccessorAdjacentIntervals.gap_or_large_minimum probe_bounds.1 hk seq hlast
      hmiss hmissNext with hgap | hlarge
  · exact hgap
  have hleft := PCI.two_mul_first_le_last hk seq hmono (by omega) hsum
  rw [hlast] at hleft
  have hcap := probe_bounds.2.1
  omega

private def common : ℕ := LemAGen.lcmUpto 2474

private theorem common_dvd {j : ℕ} (hj : j ∈ Icc 1 2474) : j ∣ common :=
  LemAGen.dvd_lcmUpto (mem_Icc.mp hj).1 _ (mem_Icc.mp hj).2

private def numerator (J : Finset ℕ) : ℕ := ∑ j ∈ J, common / j

private def totalWeight (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => totalWeight L n + L / n

private theorem numerator_range (n : ℕ) : numerator (range n) = totalWeight common n := by
  induction n with
  | zero => simp [numerator, totalWeight]
  | succ n ih => simp only [numerator, sum_range_succ, totalWeight] at ih ⊢; rw [ih]

private def quotientBound : ℕ := totalWeight common 2475 / P

-- Positive coefficients from the Euclidean row in archived_prime_1232.py.
private def beta : ℕ :=
  53059005331740778091372582471176725900160238716688204199611014784904104322532

private def gamma : ℕ :=
  585487366817687603705461490412224815474988236139208510504065690625580756634460930401140834956547116733370177844280038782115000855235788391597514607815863868536189840848782078449356209230877785695193

private def auxiliaryPrimes : List ℕ := [
  1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913,
  1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
  2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081,
  2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
  2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
  2459, 2467, 2473]

private def modulus : ℕ := auxiliaryPrimes.prod

private theorem modulus_eq_prod : modulus = ∏ ell ∈ auxiliaryPrimes.toFinset, ell := by
  have h : auxiliaryPrimes.Nodup := by decide +kernel
  simpa only [modulus, List.map_id] using (List.prod_toFinset (id : ℕ → ℕ) h).symm

private theorem lifting_bound :
    quotientBound * (beta * quotientBound + gamma) < modulus := by
  decide +kernel

private def checkPrime (ell : ℕ) : Bool :=
  decide (1237 < ell ∧ ell ≤ 2474 ∧ ell.minFac = ell ∧ P % ell ≠ 0) &&
    ((beta * (common / ell) + gamma * P) % ell == 0)

private theorem primes_checked : auxiliaryPrimes.all checkPrime = true := by
  decide +kernel

private theorem prime_sound {ell : ℕ} (hell : ell ∈ auxiliaryPrimes.toFinset) :
    (1237 < ell ∧ ell ≤ 2474 ∧ ell.Prime) ∧
    ¬ ell ∣ P ∧ ell ∣ beta * (common / ell) + gamma * P := by
  have h := List.all_eq_true.mp primes_checked ell (List.mem_toFinset.mp hell)
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hlo, hhi, hmin, hP⟩, hcert⟩
  exact ⟨⟨hlo, hhi, Nat.prime_def_minFac.mpr ⟨by omega, hmin⟩⟩,
    fun hdvd => hP (Nat.mod_eq_zero_of_dvd hdvd), Nat.dvd_of_mod_eq_zero hcert⟩

private theorem numerator_residue {J : Finset ℕ} (hJ : J ⊆ Icc 1 2474)
    {ell : ℕ} (hell : ell.Prime) (hlo : 1237 < ell) (hhi : ell ≤ 2474) :
    (numerator J : ZMod ell) = if ell ∈ J then ((common / ell : ℕ) : ZMod ell) else 0 := by
  rw [numerator, Nat.cast_sum]
  calc
    _ = ∑ j ∈ J, if j = ell then ((common / ell : ℕ) : ZMod ell) else 0 := by
      apply sum_congr rfl
      intro j hj
      by_cases he : j = ell
      · simp [he]
      rw [if_neg he, ZMod.natCast_eq_zero_iff]
      have hndvd : ¬ ell ∣ j := by
        rintro ⟨m, hm⟩
        obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp (hJ hj)
        have hmpos : m ≠ 0 := by rintro rfl; simp at hm; omega
        have hmone : m = 1 := by
          by_contra hne
          have hge : 2 * ell ≤ ell * m := by
            rw [mul_comm 2 ell]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        exact he (by simpa [hmone] using hm)
      have hdvd : ell ∣ common := common_dvd (mem_Icc.mpr ⟨by omega, hhi⟩)
      rw [← Nat.div_mul_cancel (common_dvd (hJ hj))] at hdvd
      exact (hell.dvd_mul.mp hdvd).resolve_right hndvd
    _ = _ := by simp

private theorem local_quadratic_dvd {J : Finset ℕ} (hJ : J ⊆ Icc 1 2474)
    {u ell : ℕ} (hu : numerator J = P * u) (hell : ell ∈ auxiliaryPrimes.toFinset) :
    ell ∣ u * (beta * u + gamma) := by
  obtain ⟨⟨hlo, hhi, hp⟩, hP, hcert⟩ := prime_sound hell
  letI : Fact ell.Prime := ⟨hp⟩
  have hP' : (P : ZMod ell) ≠ 0 := fun hz =>
    hP ((ZMod.natCast_eq_zero_iff P ell).mp hz)
  have hres := numerator_residue hJ hp hlo hhi
  rw [hu, Nat.cast_mul] at hres
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  by_cases h : ell ∈ J
  · rw [if_pos h] at hres
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hcert
    push_cast at hzero
    have hlin : (P : ZMod ell) * ((beta : ZMod ell) * (u : ZMod ell) + gamma) = 0 := by
      calc
        _ = (beta : ZMod ell) * ((P : ZMod ell) * u) + (gamma : ZMod ell) * P := by ring
        _ = 0 := by rw [hres]; exact hzero
    rw [(mul_eq_zero.mp hlin).resolve_left hP', mul_zero]
  · rw [if_neg h] at hres
    rw [(mul_eq_zero.mp hres).resolve_left hP', zero_mul]

/-- A nonempty selection from the first 2474 cofactors has nonzero numerator modulo `P`. -/
private theorem no_selected_multiple {J : Finset ℕ} (hJ : J ⊆ Icc 1 2474)
    (hne : J.Nonempty) (hdvd : P ∣ numerator J) : False := by
  obtain ⟨j, hj⟩ := hne
  have hw : 0 < common / j := Nat.div_pos
    (Nat.le_of_dvd (LemAGen.lcmUpto_pos 2474) (common_dvd (hJ hj))) (mem_Icc.mp (hJ hj)).1
  have hpos : 0 < numerator J := hw.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hj)
  obtain ⟨u, hu⟩ := hdvd
  have hupos : 0 < u := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp [hu] at hpos
  have hle : numerator J ≤ totalWeight common 2475 := by
    rw [← numerator_range]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hJ hj)).2)) (fun _ _ _ => Nat.zero_le _)
  have huU : u ≤ quotientBound := by
    rw [quotientBound, Nat.le_div_iff_mul_le P_prime.pos, mul_comm, ← hu]
    exact hle
  have hmul : modulus ∣ u * (beta * u + gamma) := by
    rw [modulus_eq_prod]
    exact Finset.prod_primes_dvd _ (fun ell hell => (prime_sound hell).1.2.2.prime)
      (fun ell hell => local_quadratic_dvd hJ hu hell)
  have hgamma : 0 < gamma := by decide +kernel
  have hpoly_pos : 0 < u * (beta * u + gamma) := Nat.mul_pos hupos (by omega)
  have hpoly_lt : u * (beta * u + gamma) < modulus :=
    (Nat.mul_le_mul huU (Nat.add_le_add_right (Nat.mul_le_mul_left beta huU) gamma)).trans_lt
      lifting_bound
  exact hpoly_lt.not_ge (Nat.le_of_dvd hpoly_pos hmul)

/-- For every positive exponent, an integral reciprocal sum below `2475 * P^h`
contains no multiple of `P^h`. -/
theorem no_dvd_of_integer_sum {D : Finset ℕ} {h : ℕ} {z : ℤ} (hh : 0 < h)
    (hD : ∀ d ∈ D, 0 < d ∧ d < 2475 * P ^ h)
    (hs : ∑ d ∈ D, (d : ℚ)⁻¹ = (z : ℚ)) : ∀ d ∈ D, ¬ P ^ h ∣ d := by
  let power := P ^ h
  let J := (Icc 1 2474).filter (fun j => j * power ∈ D)
  have hJ : J ⊆ Icc 1 2474 := filter_subset _ _
  letI : Fact P.Prime := ⟨P_prime⟩
  have hp : 2475 < P := by decide +kernel
  have hpower : 0 < power := pow_pos P_prime.pos _
  have hval (d : ℕ) (hd : d ∈ D) : padicValNat P d ≤ h := by
    by_contra! hlt
    have hdiv : P ^ (h + 1) ∣ d :=
      (padicValNat_dvd_iff_le (hD d hd).1.ne').mpr hlt
    have hle := Nat.le_of_dvd (hD d hd).1 hdiv
    rw [pow_succ, mul_comm (P ^ h)] at hle
    exact hle.not_gt ((hD d hd).2.trans (Nat.mul_lt_mul_of_pos_right hp hpower))
  have hpzero : (P : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff P P).mpr (dvd_refl _)
  have hproj : (∑ d ∈ D, (P : ZMod P) ^ (h - padicValNat P d) *
      (Ternary.unitPart P d : ZMod P)⁻¹) = 0 := by
    have hpr := Ternary.projectReciprocalSum (k := 1) (fun d hd => (hD d hd).1) hval hs
    generalize hm : P ^ (1 : ℕ) = m at hpr
    have hmp : m = P := hm.symm.trans (pow_one P)
    clear hm
    subst m
    simpa only [hpzero, zero_pow hh.ne', mul_zero] using hpr
  have hterm (d : ℕ) (hd : d ∈ D) :
      (P : ZMod P) ^ (h - padicValNat P d) * (Ternary.unitPart P d : ZMod P)⁻¹ =
        if power ∣ d then ((d / power : ℕ) : ZMod P)⁻¹ else 0 := by
    have hdvd : power ∣ d ↔ h ≤ padicValNat P d :=
      padicValNat_dvd_iff_le (hD d hd).1.ne'
    by_cases hdiv : power ∣ d
    · have he := le_antisymm (hval d hd) (hdvd.mp hdiv)
      simp only [if_pos hdiv, he, Nat.sub_self, pow_zero, one_mul, Ternary.unitPart, power]
    · have hlt := hdvd.not.mp hdiv
      have hsub : h - padicValNat P d ≠ 0 := by omega
      simp only [if_neg hdiv, hpzero, zero_pow hsub, zero_mul]
  rw [sum_congr rfl hterm, ← sum_filter] at hproj
  have hquot_mem {d : ℕ} (hd : d ∈ D) (hdiv : power ∣ d) : d / power ∈ J := by
    have hlow : 1 ≤ d / power := Nat.div_pos (Nat.le_of_dvd (hD d hd).1 hdiv) hpower
    have hhigh := (Nat.div_lt_iff_lt_mul hpower).mpr (hD d hd).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow, Nat.lt_succ_iff.mp hhigh⟩,
      by rwa [Nat.div_mul_cancel hdiv]⟩
  have hindex :
      (∑ d ∈ D.filter (fun d => power ∣ d), ((d / power : ℕ) : ZMod P)⁻¹) =
        ∑ j ∈ J, (j : ZMod P)⁻¹ := by
    refine sum_bij' (fun d _ => d / power) (fun j _ => j * power) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact hquot_mem (mem_filter.mp hd).1 (mem_filter.mp hd).2
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, dvd_mul_left power j⟩
    · intro d hd
      exact Nat.div_mul_cancel (mem_filter.mp hd).2
    · intro j _
      exact Nat.mul_div_cancel j hpower
    · intros
      rfl
  rw [hindex] at hproj
  have hweight (j : ℕ) (hj : j ∈ J) :
      (common : ZMod P) * (j : ZMod P)⁻¹ = ((common / j : ℕ) : ZMod P) := by
    obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp (hJ hj)
    have hjp : ¬ P ∣ j := fun hd =>
      (not_le_of_gt (hjhi.trans_lt (Nat.lt_of_succ_lt hp))) (Nat.le_of_dvd hjlo hd)
    have hinv := ZMod.coe_mul_inv_eq_one j ((P_prime.coprime_iff_not_dvd.mpr hjp).symm)
    calc
      _ = ((common / j : ℕ) : ZMod P) * ((j : ZMod P) * (j : ZMod P)⁻¹) := by
        rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (common_dvd (hJ hj))]
      _ = _ := by rw [hinv, mul_one]
  have hscaled := congrArg (fun x : ZMod P => (common : ZMod P) * x) hproj
  simp only [mul_sum, mul_zero] at hscaled
  rw [sum_congr rfl hweight, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hscaled
  intro d hd hdiv
  exact no_selected_multiple hJ ⟨d / power, hquot_mem hd hdiv⟩ hscaled

theorem endpoint_sum_ne_integer {D : Finset ℕ} {h j : ℕ} {z : ℤ} (hh : 0 < h)
    (hj : j ≤ 2474) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ j * P ^ h) (hM : j * P ^ h ∈ D) :
    ∑ d ∈ D, (d : ℚ)⁻¹ ≠ (z : ℚ) := by
  intro hs
  have hlt : j * P ^ h < 2475 * P ^ h :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hj) (pow_pos P_prime.pos _)
  exact no_dvd_of_integer_sum hh (fun d hd => ⟨(hD d hd).1, (hD d hd).2.trans_lt hlt⟩)
    hs _ hM (dvd_mul_left _ _)

/-- A cofactor at most 334 times any positive power of `P` forces a gap of at
least three if it occurs anywhere in a sequence of reciprocal sum one. -/
theorem gap_of_contains_cofactor_mul_power {k h j : ℕ} (hk : 2 ≤ k) (hh : 0 < h)
    (hj : j ≤ 334) (seq : Fin k → ℕ) (hmono : StrictMono seq)
    (hfirst : 1 < seq ⟨0, by omega⟩) (i : Fin k) (hi : seq i = j * P ^ h)
    (hsum : ∑ i, (seq i : ℚ)⁻¹ = 1) : 3 ≤ PCI.max_gap k seq := by
  by_contra! hgap
  have hratio := CofactorSmallRoot3000.max_lt_exp_two_mul_first hk seq hmono hfirst hsum
    (by omega)
  have ha : seq ⟨0, by omega⟩ ≤ j * P ^ h := by
    rw [← hi]
    exact hmono.monotone (by exact Nat.zero_le i.val)
  have hpower : (0 : ℝ) < (P ^ h : ℕ) := by exact_mod_cast pow_pos P_prime.pos h
  have href : Real.exp 2 * 334 < 2475 := by
    have hsquare : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul 1 2
    have he : Real.exp 1 < (68 / 25 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    rw [hsquare]
    nlinarith [mul_pos (sub_pos.mpr he) (show 0 < (68 / 25 : ℝ) + Real.exp 1 by positivity)]
  have hmaxR : (seq ⟨k - 1, by omega⟩ : ℝ) < 2475 * (P ^ h : ℕ) := by
    calc
      _ < Real.exp 2 * (seq ⟨0, by omega⟩ : ℝ) := hratio
      _ ≤ Real.exp 2 * ((j : ℝ) * (P ^ h : ℕ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (Real.exp_pos 2).le
      _ = (Real.exp 2 * (j : ℝ)) * (P ^ h : ℕ) := by ring
      _ ≤ (Real.exp 2 * 334) * (P ^ h : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Real.exp_pos 2).le) hpower.le
      _ < _ := mul_lt_mul_of_pos_right href hpower
  have hmax : seq ⟨k - 1, by omega⟩ < 2475 * P ^ h := by exact_mod_cast hmaxR
  obtain ⟨hDpos, hDlast, hDsum⟩ := StepAB.setup hk seq hmono hfirst hsum
  have hDint : (∑ d ∈ image seq univ, (d : ℚ)⁻¹) = ((1 : ℤ) : ℚ) := by
    simpa using hDsum
  exact no_dvd_of_integer_sum hh
    (fun d hd => ⟨hDpos d hd, (hDlast d hd).trans_lt hmax⟩)
    hDint (seq i) (mem_image_of_mem seq (mem_univ i)) (hi.symm ▸ dvd_mul_left _ _)

def windowEnd : ℕ := 788 * IntegralWindow2110.q

theorem window_bounds : windowEnd < 2475 * P ∧ windowEnd < 3 * N ∧
    4 * windowEnd < 9 * B ∧ N ≤ integralEndpoint 152 := by decide +kernel

/-- Every possible minimum is excluded throughout the closed interval `[N, windowEnd]`. -/
theorem all_maxima {M : ℕ} (hlo : N ≤ M) (hhi : M ≤ windowEnd) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  have hmiss := StepG3C.notTermA_sharp N_prime (t := 2) (by decide) (by decide +kernel)
    (show N = 1 * N from (one_mul N).symm) hk seq hmono hfirst hsum
    (hlast ▸ hhi.trans_lt window_bounds.2.1)
  obtain ⟨hDpos, hDlast, hDsum⟩ := StepAB.setup hk seq hmono hfirst hsum
  have hDint : (∑ d ∈ image seq univ, (d : ℚ)⁻¹) = ((1 : ℤ) : ℚ) := by
    simpa using hDsum
  have hmissNext (i : Fin k) : seq i ≠ N + 1 := by
    intro he
    have hno := no_dvd_of_integer_sum (h := 1) (by decide)
      (fun d hd => ⟨hDpos d hd, by simpa only [pow_one] using
        ((hDlast d hd).trans_lt (hlast ▸ hhi.trans_lt window_bounds.1))⟩)
      hDint (seq i) (mem_image_of_mem seq (mem_univ i))
    exact hno (by rw [he, next_eq, pow_one]; exact dvd_mul_left P 1232)
  rcases SuccessorAdjacentIntervals.gap_or_large_minimum hlo hk seq hlast
      hmiss hmissNext with hgap | hlarge
  · exact hgap
  have hmin : B + 1 ≤ seq ⟨0, by omega⟩ := by
    rw [← next_eq]
    exact hlarge
  have hminR : (B : ℝ) ≤ (seq ⟨0, by omega⟩ : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hmin
  have hB : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by decide +kernel)
  have he : (9 / 4 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp := IntegralWindow2108.exp_mul_minimum_le hk seq hmono hfirst hsum
  rw [hlast] at hexp
  have hlow := (mul_lt_mul_of_pos_right he hB).trans_le
    ((mul_le_mul_of_nonneg_left hminR (Real.exp_pos 1).le).trans hexp)
  have hup : (M : ℝ) < (9 / 4 : ℝ) * B := by
    have hnat : 4 * M < 9 * B := (Nat.mul_le_mul_left 4 hhi).trans_lt window_bounds.2.2.1
    have hr : (4 : ℝ) * M < 9 * B := by exact_mod_cast hnat
    linarith only [hr]
  exact (hup.not_ge hlow.le).elim

/-- The archived-prime interval joins the two integral ranges to form a continuous prefix. -/
theorem through_second_integral_endpoint {M : ℕ} (hM : M ≤ integralEndpoint 788) : GapAt M := by
  by_cases hleft : M ≤ integralEndpoint 152
  · exact PowerNeighbor44029.through_first_integral_endpoint hleft
  by_cases hright : windowEnd ≤ M
  · exact SuccessorAdjacentIntervals.second_integral_interval hright hM
  exact all_maxima (window_bounds.2.2.2.trans (Nat.le_of_not_ge hleft))
    (Nat.le_of_lt (Nat.lt_of_not_ge hright))

theorem through_second_integral_floor {M : ℕ}
    (hM : M ≤ ⌊Real.exp 1 * ((788 * IntegralWindow2110.q + 1 : ℕ) : ℝ)⌋₊) : GapAt M := by
  change M ≤ ⌊Real.exp 1 * (SuccessorAdjacentIntervals.anchor 788 : ℝ)⌋₊ at hM
  rw [SuccessorAdjacentIntervals.integralEndpoint788_eq] at hM
  exact through_second_integral_endpoint hM

#print axioms P_prime
#print axioms N_prime
#print axioms probe_bounds
#print axioms probe_excluded
#print axioms primes_checked
#print axioms no_selected_multiple
#print axioms no_dvd_of_integer_sum
#print axioms endpoint_sum_ne_integer
#print axioms gap_of_contains_cofactor_mul_power
#print axioms window_bounds
#print axioms all_maxima
#print axioms through_second_integral_endpoint
#print axioms through_second_integral_floor

end Erdos287.ArchivedPrime1232
