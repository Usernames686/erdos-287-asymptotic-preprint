import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

namespace Erdos287.EcppPointBound

open WeierstrassCurve

variable {F : Type*} [Field F]

private noncomputable def ordinate (W : Affine F) (x : F) : F :=
  Classical.epsilon (W.Equation x)

private noncomputable def code (W : Affine F) : W.Point → Option (F × Bool) := by
  classical
  exact fun P => match P with
    | .zero => none
    | .some (x := x) (y := y) _ => some (x, decide (y = ordinate W x))

private theorem code_injective (W : Affine F) : Function.Injective (code W) := by
  classical
  intro P Q heq
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some h => simp [code] at heq
  | @some x y hy =>
    cases Q with
    | zero => simp [code] at heq
    | @some x' y' hy' =>
      simp only [code, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at heq
      obtain ⟨rfl, hh⟩ := heq
      have h0 : W.Equation x (ordinate W x) :=
        Classical.epsilon_spec (p := W.Equation x) ⟨y, hy.1⟩
      have same : y = y' := by
        by_cases h : y = ordinate W x
        · exact h.trans (hh.mp h).symm
        · exact ((W.Y_eq_of_X_eq hy.1 h0 rfl).resolve_left h).trans
            (((W.Y_eq_of_X_eq hy'.1 h0 rfl).resolve_left (fun h' => h (hh.mpr h'))).symm)
      subst y'
      rfl

/-- Each x-coordinate has at most two ordinates, besides the point at infinity. -/
theorem card_points_le (W : Affine F) [Fintype F] :
    Nat.card W.Point ≤ 2 * Fintype.card F + 1 := by
  classical
  have h := Nat.card_le_card_of_injective (code W) (code_injective W)
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_comm] using h

/-- A nonzero point killed by a prime has that prime as its additive order. -/
theorem prime_order_bound {r l : ℕ} [Fact r.Prime] (hl : l.Prime)
    (W : Affine (ZMod r)) (P : W.Point) (hP : P ≠ 0) (h : l • P = 0) :
    l ≤ 2 * r + 1 := by
  classical
  letI : Fact l.Prime := ⟨hl⟩
  letI : Finite W.Point := Finite.of_injective (code W) (code_injective W)
  have hord : addOrderOf P = l := addOrderOf_eq_prime h hP
  have hbound := (addOrderOf_le_card (x := P)).trans (card_points_le W)
  simpa only [hord, ZMod.card] using hbound

/-- A point of large prime order modulo each prime divisor forces primality of N. -/
theorem prime_of_curve_points {N l : ℕ} (hN : 2 ≤ N) (hl : l.Prime)
    (hsize : 4 * N < (l - 1) ^ 2)
    (hpts : ∀ (r : ℕ) [Fact r.Prime], r ∣ N →
      ∃ (W : Affine (ZMod r)) (P : W.Point), P ≠ 0 ∧ l • P = 0) :
    N.Prime := by
  by_contra hn
  letI : Fact (N.minFac.Prime) := ⟨Nat.minFac_prime (by omega)⟩
  obtain ⟨W, P, hP, hord⟩ := hpts N.minFac (Nat.minFac_dvd N)
  have hbound := prime_order_bound hl W P hP hord
  have hsmall : l - 1 ≤ 2 * N.minFac := by omega
  have hsquare := Nat.pow_le_pow_left hsmall 2
  have hfac := Nat.minFac_sq_le_self (by omega : 0 < N) hn
  nlinarith

#print axioms card_points_le
#print axioms prime_order_bound
#print axioms prime_of_curve_points

end Erdos287.EcppPointBound
