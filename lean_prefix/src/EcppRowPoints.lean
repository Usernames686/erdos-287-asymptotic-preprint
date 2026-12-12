import EcppChainNumbers

namespace Erdos287.EcppChainNumbers

def Entry.curve (e : Entry) (r : ℕ) : WeierstrassCurve.Affine (ZMod r) :=
  ⟨0, 0, 0, e.a, ((e.y ^ 2 - e.x ^ 3 - e.a * e.x : ℤ) : ZMod r)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ordinates_coprime :
    rows.all (fun e => decide (Nat.Coprime (2 * e.y).natAbs e.n)) = true := by rfl

theorem ordinate_ne_zero (e : Entry) (he : e ∈ rows)
    (r : ℕ) [hp : Fact r.Prime] (hr : r ∣ e.n) : (2 : ZMod r) * e.y ≠ 0 := by
  have hc := of_decide_eq_true ((List.all_eq_true.mp ordinates_coprime) e he)
  intro hz
  have hx : ((2 * e.y : ℤ) : ZMod r) = 0 := by simpa using hz
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hx)
  have hd' : r ∣ (2 * e.y).natAbs := by simpa only [Int.natAbs_natCast] using hd
  have : r ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hd' hr
  exact hp.out.ne_one (Nat.dvd_one.mp this)

theorem initial_nonsingular (e : Entry) (he : e ∈ rows) (r : ℕ) [Fact r.Prime]
    (hr : r ∣ e.n) : (e.curve r).Nonsingular e.x e.y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  constructor
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp [Entry.curve]
  · right
    simpa [Entry.curve] using ordinate_ne_zero e he r hr

/-- The ordinate of every stored point defines a nonsingular affine point
over every prime divisor of that entry's modulus. -/
def Entry.initialPoint (e : Entry) (he : e ∈ rows) (r : ℕ) [Fact r.Prime]
    (hr : r ∣ e.n) : (e.curve r).Point :=
  .some (initial_nonsingular e he r hr)

theorem candidate_prime_of_multiplications
    (h : ∀ e (he : e ∈ rows) (r : ℕ) [Fact r.Prime] (hr : r ∣ e.n),
      let Q := e.v • e.initialPoint he r hr
      Q ≠ 0 ∧ e.child • Q = 0) :
    candidate.Prime := by
  apply candidate_prime_of_row_points
  intro e he r _ hr
  exact ⟨e.curve r, e.v • e.initialPoint he r hr, h e he r hr⟩

#print axioms initial_nonsingular
#print axioms candidate_prime_of_multiplications

end Erdos287.EcppChainNumbers
