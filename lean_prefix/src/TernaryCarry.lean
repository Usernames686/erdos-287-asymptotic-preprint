import EdgeGap
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos287.Ternary
open Finset

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The unit part of a denominator for a prime `p`. -/
def unitPart (p n : ℕ) : ℕ := n / p ^ padicValNat p n

private theorem unitPart_spec {p n : ℕ} [Fact (Nat.Prime p)] (hn : 0 < n) :
    unitPart p n * p ^ padicValNat p n = n ∧ ¬ p ∣ unitPart p n := by
  have hmul : unitPart p n * p ^ padicValNat p n = n :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  refine ⟨hmul, ?_⟩
  rintro ⟨c, hc⟩
  have hd : p ^ (padicValNat p n + 1) ∣ n := ⟨c, by
    calc
      n = unitPart p n * p ^ padicValNat p n := hmul.symm
      _ = p ^ (padicValNat p n + 1) * c := by rw [hc, pow_succ]; ring⟩
  have := (padicValNat_dvd_iff_le hn.ne').mp hd
  omega

/-- Scale the rational identity by `p^e` and reduce it modulo `p^k`.
    The unit-part product used to clear denominators is constructed and cancelled here. -/
theorem projectReciprocalSum {D : Finset ℕ} {p e k : ℕ} {z : ℤ}
    [Fact (Nat.Prime p)]
    (hpos : ∀ n ∈ D, 0 < n) (hval : ∀ n ∈ D, padicValNat p n ≤ e)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    (∑ n ∈ D, (p : ZMod (p ^ k)) ^ (e - padicValNat p n) *
      (unitPart p n : ZMod (p ^ k))⁻¹) = (z : ZMod (p ^ k)) * p ^ e := by
  let P := ∏ n ∈ D, unitPart p n
  let w (n : ℕ) := p ^ (e - padicValNat p n) * (P / unitPart p n)
  have hcop (n : ℕ) (hn : n ∈ D) : Nat.Coprime p (unitPart p n) :=
    (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (unitPart_spec (hpos n hn)).2
  have hcopP : Nat.Coprime p P := Nat.Coprime.prod_right hcop
  have hdiv (n : ℕ) (hn : n ∈ D) : unitPart p n ∣ P := Finset.dvd_prod_of_mem _ hn
  have hw (n : ℕ) (hn : n ∈ D) : w n * n = P * p ^ e := by
    calc
      w n * n = (P / unitPart p n * unitPart p n) *
          (p ^ (e - padicValNat p n) * p ^ padicValNat p n) := by
        calc
          w n * n = w n * (unitPart p n * p ^ padicValNat p n) :=
            congrArg (w n * ·) (unitPart_spec (hpos n hn)).1.symm
          _ = _ := by dsimp [w]; ring
      _ = P * p ^ e := by rw [Nat.div_mul_cancel (hdiv n hn), Nat.pow_sub_mul_pow _ (hval n hn)]
  have hterm (n : ℕ) (hn : n ∈ D) : ((w n : ℕ) : ℚ) = (P * p ^ e : ℕ) * (n : ℚ)⁻¹ := by
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (hpos n hn).ne'
    simpa only [div_eq_mul_inv] using
      (eq_div_iff hnQ).mpr
        (show (w n : ℚ) * (n : ℚ) = ((P * p ^ e : ℕ) : ℚ) by exact_mod_cast hw n hn)
  have hclearQ : ((∑ n ∈ D, w n : ℕ) : ℚ) = ((P * p ^ e : ℕ) : ℚ) * (z : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hs]
  have hclear : ((∑ n ∈ D, w n : ℕ) : ℤ) = (P : ℤ) * (p : ℤ) ^ e * z := by
    exact_mod_cast hclearQ
  let K := ZMod (p ^ k)
  have hmod : (∑ n ∈ D, (w n : K)) = (P : K) * (p : K) ^ e * (z : K) := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sum, Int.cast_sum] using
      congrArg (fun t : ℤ => (t : K)) hclear
  have hweight (n : ℕ) (hn : n ∈ D) :
      (w n : K) = (P : K) * ((p : K) ^ (e - padicValNat p n) * (unitPart p n : K)⁻¹) := by
    have hinv : (unitPart p n : K) * (unitPart p n : K)⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one _ ((hcop n hn).symm.pow_right k)
    have hmul : (P / unitPart p n : ℕ) * unitPart p n = P := Nat.div_mul_cancel (hdiv n hn)
    have hmulK : (↑(P / unitPart p n) : K) * (unitPart p n : K) = (P : K) := by
      rw [← Nat.cast_mul, hmul]
    calc
      (w n : K) = (p : K) ^ (e - padicValNat p n) * (↑(P / unitPart p n) : K) := by
        simp only [w, Nat.cast_mul, Nat.cast_pow]
      _ = (p : K) ^ (e - padicValNat p n) * ((↑(P / unitPart p n) : K) *
          ((unitPart p n : K) * (unitPart p n : K)⁻¹)) := by rw [hinv, mul_one]
      _ = (P : K) * ((p : K) ^ (e - padicValNat p n) * (unitPart p n : K)⁻¹) := by
        rw [← mul_assoc _ (unitPart p n : K), hmulK]
        ring
  rw [Finset.sum_congr rfl hweight, ← Finset.mul_sum] at hmod
  have hPinv : (P : K) * (P : K)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (hcopP.symm.pow_right k)
  have hcancel (x : K) : ((P : K) * x) * (P : K)⁻¹ = x := by
    rw [mul_right_comm, hPinv, one_mul]
  have h := congrArg (fun x : K => x * (P : K)⁻¹) hmod
  dsimp only at h
  rw [hcancel, mul_assoc (P : K), hcancel, mul_comm] at h
  exact h

/-- The integer-valued selection bit. -/
def bit (D : Finset ℕ) (n : ℕ) : ℤ := if n ∈ D then 1 else 0

/-- The balanced residue of a cofactor modulo three. -/
def sign (j : ℕ) : ℤ := if j % 3 = 1 then 1 else if j % 3 = 2 then -1 else 0

/-- The signed count `A_R` of selected multiples of `R` with unit cofactor. -/
def layer (D : Finset ℕ) (R : ℕ) : ℤ :=
  ∑ n ∈ D, if R ∣ n then sign (n / R) else 0

private theorem sumMultiples {A : Type*} [AddCommMonoid A] {D : Finset ℕ} {R B : ℕ}
    (hR : 0 < R) (hB : ∀ n ∈ D, n < B * R) (f : ℕ → A) :
    (∑ n ∈ D.filter (fun n => R ∣ n), f (n / R)) =
      ∑ j ∈ range B, if j * R ∈ D then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun n _ => n / R) (fun j _ => j * R) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hD, hd⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hR).mpr (hB n hD)),
        by change n / R * R ∈ D; rwa [Nat.div_mul_cancel hd]⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, dvd_mul_left R j⟩
  · intro n hn
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  · intro j _
    exact Nat.mul_div_cancel j hR
  · intros
    rfl

/-- Finite index form of the layer, including zero which has sign zero. -/
theorem layer_eq_sum {D : Finset ℕ} {R B : ℕ} (hR : 0 < R)
    (hB : ∀ n ∈ D, n < B * R) :
    layer D R = ∑ j ∈ range B, bit D (j * R) * sign j := by
  unfold layer
  rw [← Finset.sum_filter, sumMultiples hR hB]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j * R ∈ D <;> simp [bit, h]

private theorem threeMulInv_eq_sign (j : ℕ) (hj : ¬ 3 ∣ j) :
    (3 : ZMod 9) * (j : ZMod 9)⁻¹ = 3 * (sign j : ZMod 9) := by
  have hjmod : j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hmod : j % 3 = (j % 9) % 3 := by omega
  rw [← ZMod.natCast_mod j 9]
  have hres : j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 4 ∨ j % 9 = 5 ∨
      j % 9 = 7 ∨ j % 9 = 8 := by omega
  rcases hres with h | h | h | h | h | h <;> simp only [sign, hmod, h] <;> decide

/-- The two highest layers reduced together modulo 9. The lower layer uses
    balanced integer signs, and the target retains the integer value of the sum. -/
theorem projectTwoLayers {D : Finset ℕ} {r : ℕ} {z : ℤ}
    (hpos : ∀ n ∈ D, 0 < n) (hmax : ∀ n ∈ D, ¬ 3 ^ (r + 2) ∣ n)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    (∑ n ∈ D.filter (fun n => 3 ^ (r + 1) ∣ n),
      ((n / 3 ^ (r + 1) : ℕ) : ZMod 9)⁻¹) + 3 * (layer D (3 ^ r) : ZMod 9) =
      3 * (z : ZMod 9) * 3 ^ r := by
  have hval (n : ℕ) (hn : n ∈ D) : padicValNat 3 n ≤ r + 1 := by
    have h := (padicValNat_dvd_iff_le (hpos n hn).ne').not.mp (hmax n hn)
    omega
  have hp (a : ℕ) : 0 < (3 : ℕ) ^ a := pow_pos (by decide) _
  have hproj := projectReciprocalSum (k := 2) hpos hval hs
  change (∑ n ∈ D, (3 : ZMod 9) ^ (r + 1 - padicValNat 3 n) *
    (unitPart 3 n : ZMod 9)⁻¹) = (z : ZMod 9) * 3 ^ (r + 1) at hproj
  rw [Finset.sum_filter, layer, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ n ∈ D, (3 : ZMod 9) ^ (r + 1 - padicValNat 3 n) *
        (unitPart 3 n : ZMod 9)⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hv := hval n hn
      have hd (a : ℕ) : 3 ^ a ∣ n ↔ a ≤ padicValNat 3 n :=
        padicValNat_dvd_iff_le (hpos n hn).ne'
      by_cases htop : padicValNat 3 n = r + 1
      · have hquot : n / 3 ^ r = unitPart 3 n * 3 := by
          calc
            n / 3 ^ r = (unitPart 3 n * 3 ^ padicValNat 3 n) / 3 ^ r :=
              congrArg (· / 3 ^ r) (unitPart_spec (hpos n hn)).1.symm
            _ = unitPart 3 n * 3 := by
              rw [htop, pow_succ, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ (hp r)]
        have hsign : sign (n / 3 ^ r) = 0 := by rw [hquot]; simp [sign]
        have hunit : unitPart 3 n = n / 3 ^ (r + 1) := by simp [unitPart, htop]
        rw [if_pos ((hd _).mpr (by omega)), if_pos ((hd _).mpr (by omega)),
          hsign, hunit, htop]
        simp
      · by_cases hnext : padicValNat 3 n = r
        · have hunit : unitPart 3 n = n / 3 ^ r := by simp [unitPart, hnext]
          rw [if_neg ((hd _).not.mpr (by omega)), if_pos ((hd _).mpr (by omega)),
            ← hunit, hnext, show r + 1 - r = 1 by omega, zero_add, pow_one]
          exact (threeMulInv_eq_sign _ (unitPart_spec (hpos n hn)).2).symm
        · rw [if_neg ((hd _).not.mpr (by omega)), if_neg ((hd _).not.mpr (by omega)),
            show r + 1 - padicValNat 3 n = (r + 1 - padicValNat 3 n - 2) + 2 by omega,
            pow_add, show (3 : ZMod 9) ^ 2 = 0 by decide]
          simp
    _ = _ := by rw [hproj, pow_succ]; ring

private theorem eq_of_dvd_of_lt_two_mul {n a : ℕ} (hpos : 0 < n)
    (hlt : n < 2 * a) (hd : a ∣ n) : n = a := by
  obtain ⟨j, hj⟩ := hd
  have ha : 0 < a := by omega
  have hj0 : j ≠ 0 := by
    intro h
    simp [h] at hj
    omega
  have hj2 : j < 2 := (Nat.mul_lt_mul_left ha).mp
    (by rwa [← hj, mul_comm a 2])
  simpa [show j = 1 by omega] using hj

private theorem bit_cases (D : Finset ℕ) (n : ℕ) : bit D n = 0 ∨ bit D n = 1 := by
  by_cases h : n ∈ D <;> simp [bit, h]

private theorem top_eq_bits {D : Finset ℕ} {T : ℕ}
    (hT : 0 < T) (hD : ∀ n ∈ D, 0 < n ∧ n < 6 * T) (h3 : 3 * T ∉ D) :
    (∑ n ∈ D.filter (fun n => T ∣ n), ((n / T : ℕ) : ZMod 9)⁻¹) =
      ((bit D T + 5 * bit D (2 * T) + 7 * bit D (4 * T) + 2 * bit D (5 * T) : ℤ) :
        ZMod 9) := by
  have h0 : 0 ∉ D := fun h => (Nat.lt_irrefl 0) (hD 0 h).1
  rw [sumMultiples hT (fun n hn => (hD n hn).2) (fun j => (j : ZMod 9)⁻¹)]
  have hbit (j : ℕ) :
      (if j * T ∈ D then ((j : ℕ) : ZMod 9)⁻¹ else 0) =
        (bit D (j * T) : ZMod 9) * (j : ZMod 9)⁻¹ := by
    by_cases h : j * T ∈ D <;> simp [bit, h]
  simp only [hbit]
  norm_num [Finset.sum_range_succ, bit, h0, h3]
  rw [show (2 : ZMod 9)⁻¹ = 5 by decide, show (4 : ZMod 9)⁻¹ = 7 by decide,
    show (5 : ZMod 9)⁻¹ = 2 by decide]

private theorem carryOfModNine {c A Z : ℤ} (h : c + 3 * A ≡ 3 * Z [ZMOD 9]) :
    3 ∣ c ∧ A ≡ Z - c / 3 [ZMOD 3] := by
  have hd : 3 ∣ c := by
    have hsmall := h.of_dvd (by decide : (3 : ℤ) ∣ 9)
    rw [Int.dvd_iff_emod_eq_zero]
    change (c + 3 * A) % 3 = (3 * Z) % 3 at hsmall
    omega
  refine ⟨hd, ?_⟩
  obtain ⟨t, ht⟩ := hd
  have hs : 3 * (A + t) ≡ 3 * Z [ZMOD 3 * 3] := by
    rw [show 3 * (A + t) = c + 3 * A by rw [ht]; ring]
    exact h
  have hc := Int.ModEq.mul_left_cancel' (by decide : (3 : ℤ) ≠ 0) hs
  simpa [ht, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)] using hc.sub_right t

private theorem windowBranches {x y A Z : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : ((x + 5 * y + 3 * A : ℤ) : ZMod 9) = ((3 * Z : ℤ) : ZMod 9)) :
    (x = 0 ∧ y = 0 ∧ A ≡ Z [ZMOD 3]) ∨
    (x = 1 ∧ y = 1 ∧ A ≡ Z + 1 [ZMOD 3]) := by
  have ⟨hd, hm⟩ := carryOfModNine ((ZMod.intCast_eq_intCast_iff _ _ 9).mp h)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num at hd <;> norm_num at hm ⊢ <;>
    simp only [Int.ModEq] at hm ⊢ <;> omega

private theorem endpointBranches {x y w A Z : ℤ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hw : w = 0 ∨ w = 1)
    (h : ((x + 5 * y + 7 * w + 2 + 3 * A : ℤ) : ZMod 9) = ((3 * Z : ℤ) : ZMod 9)) :
    (x = 1 ∧ y = 0 ∧ w = 0 ∧ A ≡ Z - 1 [ZMOD 3]) ∨
    (x = 0 ∧ y = 0 ∧ w = 1 ∧ A ≡ Z [ZMOD 3]) ∨
    (x = 1 ∧ y = 1 ∧ w = 1 ∧ A ≡ Z + 1 [ZMOD 3]) := by
  have ⟨hd, hm⟩ := carryOfModNine ((ZMod.intCast_eq_intCast_iff _ _ 9).mp h)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num at hd <;> norm_num at hm ⊢ <;>
    simp only [Int.ModEq] at hm ⊢ <;> omega

/-- Below `6T`, the rational sum excludes `3T` and determines the mod-9
    projection from the only possible remaining upper bits. -/
theorem boundedTwoLayerProjection {D : Finset ℕ} {r : ℕ} {z : ℤ}
    (hD : ∀ n ∈ D, 0 < n ∧ n < 6 * 3 ^ (r + 1))
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    3 * T ∉ D ∧
      ((bit D T + 5 * bit D (2 * T) + 7 * bit D (4 * T) + 2 * bit D (5 * T) +
        3 * layer D R : ℤ) : ZMod 9) = ((3 * (z * (R : ℤ)) : ℤ) : ZMod 9) := by
  dsimp only
  have hpow : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ, mul_comm]
  have honly (n : ℕ) (hn : n ∈ D) (hd : 3 ^ (r + 2) ∣ n) :
      n = 3 * 3 ^ (r + 1) := by
    apply eq_of_dvd_of_lt_two_mul (hD n hn).1
    · rw [show 2 * (3 * 3 ^ (r + 1)) = 6 * 3 ^ (r + 1) by ring]
      exact (hD n hn).2
    · simpa only [hpow] using hd
  have h3 : 3 * 3 ^ (r + 1) ∉ D :=
    Edge.onlyMultipleExcluded Nat.prime_three (by omega : 0 < r + 2)
      (fun n hn => (hD n hn).1) hs (hpow ▸ dvd_refl _)
      (fun n hn hne hd => hne (honly n hn hd))
  have h := projectTwoLayers (r := r) (fun n hn => (hD n hn).1)
    (fun n hn hd => h3 (honly n hn hd ▸ hn)) hs
  rw [top_eq_bits (pow_pos (by decide : 0 < (3 : ℕ)) _) hD h3] at h
  refine ⟨h3, ?_⟩
  push_cast
  simpa [mul_assoc] using h

/-- Section 1. For `M < 4T`, the two upper bits agree and give the two stated
    carries. The case `r = 0` retains the target `z`. -/
theorem windowCarry {D : Finset ℕ} {r M : ℕ} {z : ℤ}
    (hhi : M < 4 * 3 ^ (r + 1))
    (hD : ∀ n ∈ D, 0 < n ∧ n ≤ M)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    3 * T ∉ D ∧
      ((bit D T = 0 ∧ bit D (2 * T) = 0 ∧ layer D R ≡ z * (R : ℤ) [ZMOD 3]) ∨
       (bit D T = 1 ∧ bit D (2 * T) = 1 ∧ layer D R ≡ z * (R : ℤ) + 1 [ZMOD 3])) := by
  dsimp only
  have ⟨h3, h⟩ := boundedTwoLayerProjection (r := r) (D := D)
    (fun n hn => ⟨(hD n hn).1, by have := (hD n hn).2; omega⟩) hs
  have h4 : 4 * 3 ^ (r + 1) ∉ D := fun hn => by have := (hD _ hn).2; omega
  have h5 : 5 * 3 ^ (r + 1) ∉ D := fun hn => by have := (hD _ hn).2; omega
  refine ⟨h3, windowBranches (bit_cases _ _) (bit_cases _ _) ?_⟩
  simpa [bit, h4, h5] using h

/-- The rational carry (C/3) at the endpoint. The bit of `5T` is one. -/
def endpointCarryValue (x y w : ℤ) : ℚ := ((x : ℚ) + y / 2 + w / 4 + 1 / 5) / 3

/-- Section 2 at `M = 5T`. The endpoint is selected. Each row includes its
    exact rational carry and its effect on the next congruence. -/
theorem endpointCarry {D : Finset ℕ} {r : ℕ} {z : ℤ}
    (hD : ∀ n ∈ D, 0 < n ∧ n ≤ 5 * 3 ^ (r + 1)) (hM : 5 * 3 ^ (r + 1) ∈ D)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    let x := bit D T
    let y := bit D (2 * T)
    let w := bit D (4 * T)
    3 * T ∉ D ∧ x + w = y + 1 ∧
      ((x = 1 ∧ y = 0 ∧ w = 0 ∧ endpointCarryValue x y w = 2 / 5 ∧
          layer D R ≡ z * (R : ℤ) - 1 [ZMOD 3]) ∨
       (x = 0 ∧ y = 0 ∧ w = 1 ∧ endpointCarryValue x y w = 3 / 20 ∧
          layer D R ≡ z * (R : ℤ) [ZMOD 3]) ∨
       (x = 1 ∧ y = 1 ∧ w = 1 ∧ endpointCarryValue x y w = 13 / 20 ∧
          layer D R ≡ z * (R : ℤ) + 1 [ZMOD 3])) := by
  dsimp only
  have hT : 0 < (3 : ℕ) ^ (r + 1) := pow_pos (by decide) _
  have ⟨h3, h⟩ := boundedTwoLayerProjection (r := r) (D := D)
    (fun n hn => ⟨(hD n hn).1, by have := (hD n hn).2; omega⟩) hs
  have h5 : bit D (5 * 3 ^ (r + 1)) = 1 := by simp [bit, hM]
  have hcases := endpointBranches (A := layer D (3 ^ r))
    (Z := z * ((3 ^ r : ℕ) : ℤ)) (bit_cases D (3 ^ (r + 1)))
    (bit_cases D (2 * 3 ^ (r + 1))) (bit_cases D (4 * 3 ^ (r + 1)))
    (by simpa [h5] using h)
  refine ⟨h3, ?_⟩
  rcases hcases with ⟨hx, hy, hw, hc⟩ | ⟨hx, hy, hw, hc⟩ | ⟨hx, hy, hw, hc⟩ <;>
    push_cast at hc <;> norm_num [hx, hy, hw, hc, endpointCarryValue]

/-- The exact endpoint carry is the contribution of the upper denominators to
    the reciprocal identity after multiplying it by `R`. -/
theorem endpointCarryValue_eq_topSum {D : Finset ℕ} {r : ℕ} {z : ℤ}
    (hD : ∀ n ∈ D, 0 < n ∧ n ≤ 5 * 3 ^ (r + 1)) (hM : 5 * 3 ^ (r + 1) ∈ D)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    (R : ℚ) * (∑ n ∈ D.filter (fun n => T ∣ n), (n : ℚ)⁻¹) =
      endpointCarryValue (bit D T) (bit D (2 * T)) (bit D (4 * T)) := by
  let T : ℕ := 3 ^ (r + 1)
  let R : ℕ := 3 ^ r
  change (R : ℚ) * (∑ n ∈ D.filter (fun n => T ∣ n), (n : ℚ)⁻¹) = _
  have hR : 0 < R := pow_pos (by decide : 0 < (3 : ℕ)) _
  have hT : 0 < T := pow_pos (by decide : 0 < (3 : ℕ)) _
  have hTR : (T : ℚ) = 3 * (R : ℚ) := by
    have h : T = 3 * R := by simp [T, R, pow_succ, mul_comm]
    exact_mod_cast h
  have hbound (n : ℕ) (hn : n ∈ D) : n < 6 * T := by
    have h := (hD n hn).2
    change n ≤ 5 * T at h
    omega
  have h3 : 3 * T ∉ D := (endpointCarry hD hM hs).1
  have h0 : 0 ∉ D := fun hn => (lt_irrefl 0) (hD 0 hn).1
  rw [Finset.mul_sum]
  calc
    _ = ∑ n ∈ D.filter (fun n => T ∣ n), (((n / T : ℕ) : ℚ)⁻¹ / 3) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnD, hd⟩ := Finset.mem_filter.mp hn
      have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (hD n hnD).1.ne'
      have hmul : ((n / T : ℕ) : ℚ) * (T : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hd
      have hj : ((n / T : ℕ) : ℚ) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hmul
        exact hnQ hmul.symm
      have hRQ : (R : ℚ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [← hmul, hTR]
      field_simp
    _ = _ := by
      rw [sumMultiples hT hbound (fun j => (j : ℚ)⁻¹ / 3)]
      have hbit (j : ℕ) :
          (if j * T ∈ D then (j : ℚ)⁻¹ / 3 else 0) =
            (bit D (j * T) : ℚ) * ((j : ℚ)⁻¹ / 3) := by
        by_cases h : j * T ∈ D <;> simp [bit, h]
      have h5 : 5 * T ∈ D := hM
      simp only [hbit]
      change _ = endpointCarryValue (bit D T) (bit D (2 * T)) (bit D (4 * T))
      norm_num [Finset.sum_range_succ, bit, h5, h3, h0, endpointCarryValue]
      simp only [add_div, ite_div, zero_div]
      ring_nf

private theorem target_mod_three {r : ℕ} (hr : 0 < r) (z : ℤ) :
    z * ((3 ^ r : ℕ) : ℤ) ≡ 0 [ZMOD 3] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  exact Int.modEq_zero_iff_dvd.mpr ⟨z * ((3 ^ s : ℕ) : ℤ), by ring⟩

/-- In the window, selecting either upper index forces the selected branch.
    This includes a selected maximum `M = 2T` or minimum `a = T`. -/
theorem windowCarry_selected {D : Finset ℕ} {r M : ℕ} {z : ℤ}
    (hhi : M < 4 * 3 ^ (r + 1)) (hD : ∀ n ∈ D, 0 < n ∧ n ≤ M)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ))
    (hsel : 3 ^ (r + 1) ∈ D ∨ 2 * 3 ^ (r + 1) ∈ D) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    T ∈ D ∧ 2 * T ∈ D ∧ layer D R ≡ z * (R : ℤ) + 1 [ZMOD 3] := by
  dsimp only
  rcases (windowCarry hhi hD hs).2 with ⟨h0, h0', _⟩ | ⟨h1, h1', hc⟩
  · rcases hsel with h | h
    · simp [bit, h] at h0
    · simp [bit, h] at h0'
  · exact ⟨by simpa [bit] using h1, by simpa [bit] using h1', hc⟩

/-- Section 1 with the explicit no-consecutive-omissions condition. -/
theorem windowCarry_primeNeighbor {D : Finset ℕ} {r a M : ℕ} {z : ℤ}
    (ha : a ≤ 3 ^ (r + 1)) (hlo : 2 * 3 ^ (r + 1) ≤ M)
    (hhi : M < 4 * 3 ^ (r + 1)) (hp : (2 * 3 ^ (r + 1) + 1).Prime)
    (hD : ∀ n ∈ D, 0 < n ∧ n ≤ M) (hM : M ∈ D)
    (hcover : ∀ i, a ≤ i → i < M → i ∈ D ∨ i + 1 ∈ D)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    T ∈ D ∧ 2 * T ∈ D ∧ layer D R ≡ z * (R : ℤ) + 1 [ZMOD 3] := by
  apply windowCarry_selected hhi hD hs
  right
  by_cases hend : M = 2 * 3 ^ (r + 1)
  · exact hend ▸ hM
  have hex := Edge.upperPrimeOmission hp (fun n hn => ⟨(hD n hn).1, by
    have := (hD n hn).2
    omega⟩) hs
  exact (hcover _ (by omega) (by omega)).resolve_right hex

/-- The signed five-term formula for the `W+1` window, using the bounds on
    the selected denominators and the reciprocal identity. -/
theorem narrowWindowCarry {D : Finset ℕ} {r M : ℕ} {z : ℤ}
    (hr : 0 < r) (hhi : M < 10 * 3 ^ r)
    (hD : ∀ n ∈ D, 3 ^ r < n ∧ n ≤ M)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    3 * T ∉ D ∧ bit D T = bit D (2 * T) ∧
      bit D (4 * R) + bit D (7 * R) - bit D (2 * R) - bit D (5 * R) -
        bit D (8 * R) ≡ bit D T [ZMOD 3] := by
  dsimp only
  have hT : 3 ^ (r + 1) = 3 ^ r * 3 := pow_succ _ _
  have h4 : M < 4 * 3 ^ (r + 1) := by rw [hT]; omega
  have hR : 0 < (3 : ℕ) ^ r := pow_pos (by decide) _
  have hpos (n : ℕ) (hn : n ∈ D) : 0 < n ∧ n ≤ M :=
    ⟨lt_trans hR (hD n hn).1, (hD n hn).2⟩
  have hRoff : (3 : ℕ) ^ r ∉ D := fun h => (lt_irrefl _) (hD _ h).1
  have hsum : layer D (3 ^ r) =
      bit D (4 * 3 ^ r) + bit D (7 * 3 ^ r) - bit D (2 * 3 ^ r) -
        bit D (5 * 3 ^ r) - bit D (8 * 3 ^ r) := by
    rw [layer_eq_sum hR (B := 10) (fun n hn => lt_of_le_of_lt (hD n hn).2 hhi)]
    have hbit : bit D (3 ^ r) = 0 := by simp [bit, hRoff]
    norm_num [Finset.sum_range_succ, sign, hbit]
    ring
  have ⟨h3, hc⟩ := windowCarry h4 hpos hs
  have htarget := target_mod_three hr z
  refine ⟨h3, ?_⟩
  rcases hc with ⟨hx, hy, hc⟩ | ⟨hx, hy, hc⟩
  · exact ⟨hx.trans hy.symm, by rw [hx, ← hsum]; exact hc.trans htarget⟩
  · exact ⟨hx.trans hy.symm, by rw [hx, ← hsum]; simpa using hc.trans (htarget.add_right 1)⟩

/-- The endpoint layer with the initial two indices absent, as in Section 2. -/
theorem endpointLayer_reduced {D : Finset ℕ} {r : ℕ}
    (hD : ∀ n ∈ D, 2 * 3 ^ r < n ∧ n ≤ 5 * 3 ^ (r + 1)) :
    let R : ℕ := 3 ^ r
    layer D R = bit D (4 * R) + bit D (7 * R) + bit D (10 * R) + bit D (13 * R) -
      bit D (5 * R) - bit D (8 * R) - bit D (11 * R) - bit D (14 * R) := by
  dsimp only
  have hR : 0 < (3 : ℕ) ^ r := pow_pos (by decide) _
  have h1 : bit D (3 ^ r) = 0 := by
    apply if_neg
    intro hn
    have := (hD _ hn).1
    omega
  have h2 : bit D (2 * 3 ^ r) = 0 := by
    apply if_neg
    intro hn
    exact (lt_irrefl _) (hD _ hn).1
  rw [layer_eq_sum hR (B := 16) (fun n hn => by
    have h := (hD n hn).2
    rw [pow_succ] at h
    omega)]
  norm_num [Finset.sum_range_succ, sign, h1, h2]
  ring

/-- With `p > 3` and all selected denominators below `3p`, neither multiple
    of `p` can be selected in an integral reciprocal sum. -/
theorem upperPrimePairOmissions {D : Finset ℕ} {p : ℕ} {z : ℤ}
    (hp : p.Prime) (hp3 : 3 < p) (hD : ∀ n ∈ D, 0 < n ∧ n < 3 * p)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) : p ∉ D ∧ 2 * p ∉ D := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hval (n : ℕ) (hn : n ∈ D) : padicValNat p n ≤ 1 := by
    by_contra! h
    have hd : p ^ 2 ∣ n := (padicValNat_dvd_iff_le (hD n hn).1.ne').mpr (by omega)
    have hle := Nat.le_of_dvd (hD n hn).1 hd
    have hp2 : 3 * p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right p hp3.le
    exact (not_le_of_gt (hD n hn).2) (hp2.trans hle)
  have hz : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
  have hscaled : (∑ n ∈ D, (p : ZMod p) ^ (1 - padicValNat p n) *
      (unitPart p n : ZMod p)⁻¹) = (z : ZMod p) * (p : ZMod p) := by
    have hpr := projectReciprocalSum (k := 1) (fun n hn => (hD n hn).1) hval hs
    generalize hm : p ^ (1 : ℕ) = m at hpr
    have hmp : m = p := hm.symm.trans (pow_one p)
    clear hm
    subst m
    simpa only [pow_one] using hpr
  have h := hscaled.trans (show (z : ZMod p) * (p : ZMod p) = 0 by rw [hz, mul_zero])
  have hterm (n : ℕ) (hn : n ∈ D) :
      (p : ZMod p) ^ (1 - padicValNat p n) * (unitPart p n : ZMod p)⁻¹ =
      if p ∣ n then ((n / p : ℕ) : ZMod p)⁻¹ else 0 := by
    have hv := hval n hn
    have hd : p ∣ n ↔ 1 ≤ padicValNat p n := by
      simpa only [pow_one] using
        (padicValNat_dvd_iff_le (p := p) (n := 1) (hD n hn).1.ne')
    by_cases hm : p ∣ n
    · have he : padicValNat p n = 1 := le_antisymm hv (hd.mp hm)
      simp [hm, he, unitPart]
    · have he : padicValNat p n = 0 := by have := hd.not.mp hm; omega
      simp [hm, he]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at h
  rw [sumMultiples hp.pos (fun n hn => (hD n hn).2) (fun j => (j : ZMod p)⁻¹)] at h
  have h0 : 0 ∉ D := fun hn => (lt_irrefl 0) (hD 0 hn).1
  norm_num [Finset.sum_range_succ, h0] at h
  have hne (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    fun hzero => (not_le_of_gt hlt) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have h1 : (1 : ZMod p) ≠ 0 := by
    have h := hne 1 (by decide) (by omega)
    rwa [Nat.cast_one] at h
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hne 3 (by decide) hp3
  have htwo : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 ((hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide) hd))).symm)
  by_cases hfirst : p ∈ D <;> by_cases hsecond : 2 * p ∈ D
  · simp [hfirst, hsecond] at h
    have he : (3 : ZMod p) = 0 := by
      calc
        (3 : ZMod p) = 2 * (1 + (2 : ZMod p)⁻¹) := by rw [mul_add, htwo]; ring
        _ = 0 := by rw [h, mul_zero]
    exact (h3 he).elim
  · simp [hfirst, hsecond] at h
  · simp [hfirst, hsecond] at h
    rw [h, mul_zero] at htwo
    exact (h1 htwo.symm).elim
  · exact ⟨hfirst, hsecond⟩

private theorem reciprocal_block_le {R j : ℕ} (hR : 0 < R) (hj : 0 < j) :
    (∑ n ∈ Ioc (j * R) ((j + 1) * R), (n : ℚ)⁻¹) ≤ (j : ℚ)⁻¹ := by
  have hjQ : (0 : ℚ) < j := Nat.cast_pos.mpr hj
  have hRQ : (0 : ℚ) < R := Nat.cast_pos.mpr hR
  calc
    _ ≤ ∑ _n ∈ Ioc (j * R) ((j + 1) * R), ((j * R : ℕ) : ℚ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hle := (Finset.mem_Ioc.mp hn).1.le
      have hpositive : (0 : ℚ) < ((j * R : ℕ) : ℚ) := by
        push_cast
        exact mul_pos hjQ hRQ
      simpa only [one_div] using
        (div_le_div_of_nonneg_left (a := (1 : ℚ)) zero_le_one hpositive
          (show ((j * R : ℕ) : ℚ) ≤ (n : ℚ) by exact_mod_cast hle))
    _ = (j : ℚ)⁻¹ := by
      rw [Finset.sum_const, Nat.card_Ioc, show (j + 1) * R - j * R = R by
        rw [add_mul, one_mul, Nat.add_sub_cancel_left], nsmul_eq_mul, Nat.cast_mul, mul_inv,
        ← mul_assoc, mul_comm (R : ℚ), mul_assoc, mul_inv_cancel₀ hRQ.ne', mul_one]

private theorem reciprocal_blocks_le {R : ℕ} (hR : 0 < R) (b : ℕ) :
    (∑ n ∈ Ioc (6 * R) ((6 + b) * R), (n : ℚ)⁻¹) ≤
      ∑ j ∈ range b, ((6 + j : ℕ) : ℚ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hlo : 6 * R ≤ (6 + b) * R := Nat.mul_le_mul_right _ (by omega)
    have hhi : (6 + b) * R ≤ (6 + (b + 1)) * R := Nat.mul_le_mul_right _ (by omega)
    have hdis : Disjoint (Ioc (6 * R) ((6 + b) * R))
        (Ioc ((6 + b) * R) ((6 + (b + 1)) * R)) := by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact (not_le_of_gt (Finset.mem_Ioc.mp hm).1) (Finset.mem_Ioc.mp hn).2
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hlo hhi, Finset.sum_union hdis, Finset.sum_range_succ]
    exact add_le_add ih (reciprocal_block_le hR (by omega : 0 < 6 + b))

/-- If the reciprocal sum at `5T` is one, the lower bound `a` on selected
    denominators is at most `2T`. The proof uses nine rational block bounds. -/
theorem endpoint_lower_bound {D : Finset ℕ} {r a : ℕ}
    (hD : ∀ n ∈ D, a ≤ n ∧ n ≤ 5 * 3 ^ (r + 1))
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = 1) : a ≤ 2 * 3 ^ (r + 1) := by
  by_contra! ha
  have hsub : D ⊆ Ioc (6 * 3 ^ r) ((6 + 9) * 3 ^ r) := by
    intro n hn
    have ⟨hl, hu⟩ := hD n hn
    rw [pow_succ] at hu ha
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => (n : ℚ)⁻¹) (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [hs] at hle
  have hbound := reciprocal_blocks_le (pow_pos (by decide : 0 < (3 : ℕ)) r) 9
  have hstrict :
      (∑ j ∈ range 9, ((6 + j : ℕ) : ℚ)⁻¹) < 1 := by
    norm_num [Finset.sum_range_succ]
  exact (not_lt_of_ge (hle.trans hbound)) hstrict

/-- At `M = 5T`, primality and the explicit adjacency condition force the
    third row for a reciprocal sum of one. -/
theorem endpointCarry_primeNeighbor {D : Finset ℕ} {r a : ℕ}
    (hp : (2 * 3 ^ (r + 1) + 1).Prime)
    (hD : ∀ n ∈ D, 0 < n ∧ a ≤ n ∧ n ≤ 5 * 3 ^ (r + 1))
    (hM : 5 * 3 ^ (r + 1) ∈ D)
    (hcover : ∀ i, a ≤ i → i < 5 * 3 ^ (r + 1) → i ∈ D ∨ i + 1 ∈ D)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = 1) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    a ≤ T ∧ T ∈ D ∧ 2 * T ∈ D ∧ 4 * T ∈ D ∧ 3 * T ∉ D ∧
      layer D R ≡ (R : ℤ) + 1 [ZMOD 3] := by
  dsimp only
  have hT : 0 < (3 : ℕ) ^ r := pow_pos (by decide) _
  have hp3 : 3 < 2 * 3 ^ (r + 1) + 1 := by rw [pow_succ]; omega
  have hza : ∑ n ∈ D, (n : ℚ)⁻¹ = ((1 : ℤ) : ℚ) := by simpa using hs
  have ha := endpoint_lower_bound (fun n hn => (hD n hn).2) hs
  have hnot := (upperPrimePairOmissions hp hp3 (fun n hn => by
    have hh := hD n hn
    exact ⟨hh.1, by omega⟩) hza).1
  have htwo := (hcover _ ha (by rw [pow_succ]; omega)).resolve_right hnot
  have hy' : bit D (2 * 3 ^ (r + 1)) = 1 := by simp [bit, htwo]
  have ⟨h3, _, hcases⟩ := endpointCarry
    (fun n hn => ⟨(hD n hn).1, (hD n hn).2.2⟩) hM hza
  rcases hcases with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨hx, _, hw, _, hc⟩
  · rw [hy'] at hy
    contradiction
  · rw [hy'] at hy
    contradiction
  · have hx' : 3 ^ (r + 1) ∈ D := by simpa [bit] using hx
    have hw' : 4 * 3 ^ (r + 1) ∈ D := by simpa [bit] using hw
    exact ⟨(hD _ hx').2.1, hx', htwo, hw', h3, by simpa using hc⟩

/-- At the endpoint, a minimum above `T` forces the middle row.
    A selected minimum equal to `T` leaves the first and third rows. -/
theorem endpointCarry_minimum {D : Finset ℕ} {r a : ℕ} {z : ℤ}
    (hD : ∀ n ∈ D, 0 < n ∧ a ≤ n ∧ n ≤ 5 * 3 ^ (r + 1))
    (ha : a ∈ D) (hM : 5 * 3 ^ (r + 1) ∈ D)
    (hs : ∑ n ∈ D, (n : ℚ)⁻¹ = (z : ℚ)) :
    let T : ℕ := 3 ^ (r + 1)
    let R : ℕ := 3 ^ r
    (T < a → T ∉ D ∧ 2 * T ∉ D ∧ 4 * T ∈ D ∧ layer D R ≡ z * (R : ℤ) [ZMOD 3]) ∧
    (a = T → T ∈ D ∧ (2 * T ∈ D ↔ 4 * T ∈ D)) := by
  dsimp only
  have ⟨_, heq, hrows⟩ := endpointCarry
    (fun n hn => ⟨(hD n hn).1, (hD n hn).2.2⟩) hM hs
  constructor
  · intro hlt
    have hx' : 3 ^ (r + 1) ∉ D := fun h => (not_le_of_gt hlt) (hD _ h).2.1
    have hx0 : bit D (3 ^ (r + 1)) = 0 := by simp [bit, hx']
    rcases hrows with ⟨hx, _, _⟩ | ⟨_, hy, hw, _, hc⟩ | ⟨hx, _, _⟩
    · rw [hx0] at hx
      contradiction
    · exact ⟨hx', by simpa [bit] using hy, by simpa [bit] using hw, hc⟩
    · rw [hx0] at hx
      contradiction
  · intro he
    have hx : 3 ^ (r + 1) ∈ D := he ▸ ha
    have hbit : bit D (3 ^ (r + 1)) = 1 := by simp [bit, hx]
    rw [hbit] at heq
    exact ⟨hx, by
      by_cases hy : 2 * 3 ^ (r + 1) ∈ D <;> by_cases hw : 4 * 3 ^ (r + 1) ∈ D <;>
        simp [bit, hy, hw] at heq ⊢⟩

#print axioms projectReciprocalSum
#print axioms layer_eq_sum
#print axioms threeMulInv_eq_sign
#print axioms projectTwoLayers
#print axioms carryOfModNine
#print axioms windowBranches
#print axioms endpointBranches
#print axioms boundedTwoLayerProjection
#print axioms windowCarry
#print axioms endpointCarry
#print axioms endpointCarryValue_eq_topSum
#print axioms windowCarry_selected
#print axioms windowCarry_primeNeighbor
#print axioms narrowWindowCarry
#print axioms endpointLayer_reduced
#print axioms upperPrimePairOmissions
#print axioms endpoint_lower_bound
#print axioms endpointCarry_primeNeighbor
#print axioms endpointCarry_minimum

end Erdos287.Ternary
