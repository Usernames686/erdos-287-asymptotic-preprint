import ScaleCover
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

namespace Erdos287.CertifiedMaximum

/-- Binary modular exponentiation with an explicit step bound. -/
def modPowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, a, e, acc =>
    if e = 0 then acc % m
    else modPowAux m fuel ((a * a) % m) (e / 2) (if e % 2 = 0 then acc else (acc * a) % m)

/-- The step bound is sufficient for every exponent smaller than `2 ^ fuel`. -/
theorem cast_modPowAux (m fuel a e acc : ℕ) (he : e < 2 ^ fuel) :
    (modPowAux m fuel a e acc : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing a e acc with
  | zero =>
    have hz : e = 0 := by simpa using he
    subst e
    simp [modPowAux, ZMod.natCast_mod]
  | succ fuel ih =>
    rw [modPowAux]
    split
    · rename_i hzero
      subst e
      simp [ZMod.natCast_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        rwa [pow_succ] at he
      rw [ih _ _ _ hhalf]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [← pow_two, ← pow_mul]
      split
      · rename_i hzero
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]
      · rename_i hodd
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ', heq]

/-- Evaluate a modular power without building the unreduced integer power. -/
def modPow (m fuel a e : ℕ) : ℕ := modPowAux m fuel a e 1

theorem pow_eq_of_modPow_eq {m fuel a e r : ℕ} (he : e < 2 ^ fuel)
    (hr : modPow m fuel a e = r) : (a : ZMod m) ^ e = (r : ZMod m) := by
  have h := cast_modPowAux m fuel a e 1 he
  rw [← modPow, hr, Nat.cast_one, one_mul] at h
  exact h.symm

theorem pow_ne_one_of_modPow_ne_one {m fuel a e : ℕ} (hm : 1 < m)
    (he : e < 2 ^ fuel) (hr : modPow m fuel a e ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  have hlt : ∀ fuel a e acc, modPowAux m fuel a e acc < m := by
    have hm0 := zero_lt_one.trans hm
    intro fuel
    induction fuel with
    | zero => intros; exact Nat.mod_lt _ hm0
    | succ fuel ih =>
      intro a e acc
      rw [modPowAux]
      split
      · exact Nat.mod_lt _ hm0
      · exact ih _ _ _
  intro hp
  have h := congrArg (ZMod.val : ZMod m → ℕ) (pow_eq_of_modPow_eq he (rfl : modPow m fuel a e = _)).symm
  rw [hp, ZMod.val_one'' hm.ne', ZMod.val_natCast] at h
  change modPowAux m fuel a e 1 % m = 1 at h
  rw [Nat.mod_eq_of_lt (hlt fuel a e 1)] at h
  exact hr h

/-- Soundness of a finite Lucas certificate with complete prime-factor coverage. -/
theorem prime_of_lucas_certificate {m fuel a : ℕ} {factors : List ℕ}
    (hm : 1 < m) (hfuel : m - 1 < 2 ^ fuel)
    (hfull : modPow m fuel a (m - 1) = 1)
    (hcover : ∀ r, r.Prime → r ∣ m - 1 → r ∈ factors)
    (hcheck : factors.all (fun r => decide (modPow m fuel a ((m - 1) / r) ≠ 1)) = true) :
    m.Prime := by
  apply lucas_primality m (a : ZMod m)
  · simpa only [Nat.cast_one] using pow_eq_of_modPow_eq hfuel hfull
  · intro r hr hrd
    apply pow_ne_one_of_modPow_ne_one hm ((Nat.div_le_self _ _).trans_lt hfuel)
    exact of_decide_eq_true (List.all_eq_true.mp hcheck r (hcover r hr hrd))

def endpointP : ℕ := 243003885 * 2 ^ 6649 + 1

def endpointQ : ℕ := 480 * endpointP + 1

def fixedEndpoint : ℕ := 5 * 3 ^ 4217

section

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Lucas witness 29 for the first factor of the adjacent pair. -/
theorem endpointP_prime : endpointP.Prime := by
  refine prime_of_lucas_certificate (fuel := 7000) (a := 29)
    (factors := [2, 3, 5, 31, 479, 1091]) (by decide) (by decide) (by rfl) ?_ (by rfl)
  intro r hr hrd
  have hfactor : endpointP - 1 = 2 ^ 6649 * (3 * (5 * (31 * (479 * 1091)))) := by rfl
  rw [hfactor] at hrd
  simp only [hr.dvd_mul] at hrd
  rcases hrd with h2 | h3 | h5 | h31 | h479 | h1091
  · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)]
  · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h5]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 31)).mp h31]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 479)).mp h479]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 1091)).mp h1091]

/-- Lucas witness 11 for the successor of the first forced omission. -/
theorem endpointQ_prime : endpointQ.Prime := by
  refine prime_of_lucas_certificate (fuel := 7000) (a := 11)
    (factors := [2, 3, 5, endpointP]) (by decide) (by decide) (by rfl) ?_ (by rfl)
  intro r hr hrd
  have hfactor : endpointQ - 1 = 2 ^ 5 * (3 * (5 * endpointP)) := by rfl
  rw [hfactor] at hrd
  simp only [hr.dvd_mul] at hrd
  rcases hrd with h2 | h3 | h5 | hp
  · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)]
  · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h5]
  · simp [(Nat.prime_dvd_prime_iff_eq hr endpointP_prime).mp hp]

/-- The single certified adjacent pair excludes every maximum in this interval. -/
theorem goodMaximum_window {M : ℕ} (hlo : 480 * endpointP ≤ M) (hhi : M < 801 * endpointP) :
    ScaleCover.GoodMaximum M := by
  refine ScaleCover.exclude_of_prime_pair (n := 480 * endpointP) (J := 800) (d := 480) (f := 1)
    (by decide) hlo ?_ endpointP_prime endpointQ_prime (by decide) (by decide) (by decide) hhi ?_
    rfl (by rw [one_mul]; rfl)
  · omega
  · exact hhi.trans (Nat.mul_lt_mul_of_pos_left (by decide) (by decide))

/-- The certified window contains this entire interval around the ternary endpoint. -/
theorem goodMaximum_ternary_window {M : ℕ} (hlo : 4 * 3 ^ 4217 ≤ M) (hhi : M ≤ 6 * 3 ^ 4217) :
    ScaleCover.GoodMaximum M :=
  goodMaximum_window ((show 480 * endpointP ≤ 4 * 3 ^ 4217 by decide).trans hlo)
    (hhi.trans_lt (show 6 * 3 ^ 4217 < 801 * endpointP by decide))

theorem goodMaximum_fixedEndpoint : ScaleCover.GoodMaximum fixedEndpoint :=
  goodMaximum_ternary_window (by decide) (by decide)

end

#print axioms cast_modPowAux
#print axioms prime_of_lucas_certificate
#print axioms endpointP_prime
#print axioms endpointQ_prime
#print axioms goodMaximum_window
#print axioms goodMaximum_ternary_window
#print axioms goodMaximum_fixedEndpoint

end Erdos287.CertifiedMaximum
