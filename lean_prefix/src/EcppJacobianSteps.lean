import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.Data.Nat.Bits

namespace Erdos287.EcppJacobianSteps

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

abbrev Triple (R : Type*) := Fin 3 → R
abbrev blank {R : Type*} [Zero R] : Triple R := ![0, 0, 0]

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] [DecidableEq F]

private lemma zero_scale (P : Triple R) : (0 : R) • P = blank := by
  rw [Jacobian.smul_fin3]
  simp [blank]
private lemma scale_blank (u : R) : u • (blank : Triple R) = blank := by
  rw [Jacobian.smul_fin3]
  simp [blank, Matrix.cons_val]

private lemma dbl_blank (W : Jacobian R) : W.dblXYZ blank = blank := by
  have h := W.dblXYZ_smul (blank : Triple R) 0
  simpa only [zero_scale, zero_pow (by decide : 4 ≠ 0)] using h
private lemma add_blank (W : Jacobian R) (P : Triple R) : W.addXYZ blank P = blank := by
  have h := W.addXYZ_smul (blank : Triple R) P 0 1
  simpa only [zero_scale, one_smul, zero_mul, zero_pow (by decide : 2 ≠ 0)] using h
private lemma add_blank_right (W : Jacobian R) (P : Triple R) : W.addXYZ P blank = blank := by
  have h := W.addXYZ_smul P (blank : Triple R) 1 0
  simpa only [zero_scale, one_smul, mul_zero, zero_pow (by decide : 2 ≠ 0)] using h

/-- An exceptional zero triple is allowed to propagate through the computation. -/
def Represents (W : Jacobian F) (P : Triple F) (a : W.toAffine.Point) : Prop :=
  P = blank ∨ (W.Nonsingular P ∧ Jacobian.Point.toAffine W P = a)

theorem represents_double {W : Jacobian F} {P : Triple F} {a : W.toAffine.Point}
    (hp : Represents W P a) : Represents W (W.dblXYZ P) (a + a) := by
  rcases hp with h | ⟨hn, rfl⟩
  · exact Or.inl (h ▸ dbl_blank W)
  · rw [← W.add_self P]
    exact Or.inr ⟨Jacobian.nonsingular_add hn hn, Jacobian.Point.toAffine_add hn hn⟩

theorem represents_add {W : Jacobian F} {P Q : Triple F} {a b : W.toAffine.Point}
    (hp : Represents W P a) (hq : Represents W Q b) : Represents W (W.addXYZ P Q) (a + b) := by
  rcases hp with h | ⟨hn, rfl⟩
  · exact Or.inl (h ▸ add_blank W Q)
  rcases hq with h | ⟨hn', rfl⟩
  · exact Or.inl (h ▸ add_blank_right W P)
  by_cases he : P ≈ Q
  · left
    obtain ⟨u, hu⟩ := he
    change (u : F) • Q = P at hu
    rw [← hu]
    simpa only [one_smul, Jacobian.addXYZ_self hn'.1, scale_blank] using
      W.addXYZ_smul Q Q (u : F) 1
  · rw [← Jacobian.add_of_not_equiv he]
    exact Or.inr ⟨Jacobian.nonsingular_add hn hn', Jacobian.Point.toAffine_add hn hn'⟩

/-- Each bit doubles the accumulator, then adds the fixed base for a set bit. -/
noncomputable def run (W : Jacobian R) (base : Triple R) :
    List Bool → Triple R → Triple R
  | [], acc => acc
  | b :: bs, acc => run W base bs
      (if b then W.addXYZ (W.dblXYZ acc) base else W.dblXYZ acc)

def value : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => value bs (if b then acc + acc + 1 else acc + acc)

theorem run_represents (W : Jacobian F) (base acc : Triple F) (bits : List Bool)
    (a : W.toAffine.Point) (k : ℕ) (hb : Represents W base a)
    (ha : Represents W acc (k • a)) :
    Represents W (run W base bits acc) (value bits k • a) := by
  induction bits generalizing acc k with
  | nil => exact ha
  | cons b bs ih =>
    cases b with
    | false =>
      apply ih
      simpa only [Bool.false_eq_true, if_false, add_nsmul] using represents_double ha
    | true =>
      apply ih
      simpa only [if_true, add_nsmul, one_nsmul] using represents_add (represents_double ha) hb

theorem run_map (W : Jacobian R) (f : R →+* S) (base acc : Triple R) (bits : List Bool) :
    run (W.map f).toJacobian (f ∘ base) bits (f ∘ acc) = f ∘ run W base bits acc := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [run, Bool.false_eq_true, if_false, if_true,
      Jacobian.map_dblXYZ, Jacobian.map_addXYZ] <;> apply ih

theorem value_append (xs ys : List Bool) (k : ℕ) :
    value (xs ++ ys) k = value ys (value xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem value_bits (k : ℕ) : value k.bits.reverse 0 = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.reverse_cons, value_append, ih]
    cases b <;> simp [value, Nat.bit, two_mul]

noncomputable def multiple (W : Jacobian R) (k : ℕ) (P : Triple R) : Triple R :=
  run W P k.bits.reverse ![1, 1, 0]

theorem multiple_represents {W : Jacobian F} {P : Triple F} {a : W.toAffine.Point}
    (hp : Represents W P a) (k : ℕ) : Represents W (multiple W k P) (k • a) := by
  have hO : Represents W (![1, 1, 0] : Triple F) (0 • a) := by
    rw [zero_nsmul]
    exact Or.inr ⟨Jacobian.nonsingular_zero, Jacobian.Point.toAffine_zero⟩
  simpa only [multiple, value_bits] using run_represents W P _ k.bits.reverse a 0 hp hO

theorem multiple_map (W : Jacobian R) (f : R →+* S) (P : Triple R) (k : ℕ) :
    multiple (W.map f).toJacobian k (f ∘ P) = f ∘ multiple W k P := by
  have hO : f ∘ (![1, 1, 0] : Triple R) = ![1, 1, 0] := by
    ext i
    fin_cases i <;> simp
  simpa only [multiple, hO] using run_map W f P ![1, 1, 0] k.bits.reverse

omit [DecidableEq F] in
theorem ne_zero_of_Z {W : Jacobian F} {P : Triple F} {a : W.toAffine.Point}
    (h : Represents W P a) (hZ : P 2 ≠ 0) : a ≠ 0 := by
  rcases h with rfl | ⟨hn, rfl⟩
  · exact (hZ rfl).elim
  · rw [Jacobian.Point.toAffine_of_Z_ne_zero hn hZ]
    intro h
    cases h

omit [DecidableEq F] in
theorem eq_zero_of_X_Z {W : Jacobian F} {P : Triple F} {a : W.toAffine.Point}
    (h : Represents W P a) (hX : P 0 ≠ 0) (hZ : P 2 = 0) : a = 0 := by
  rcases h with rfl | ⟨_, rfl⟩
  · exact (hX rfl).elim
  · exact Jacobian.Point.toAffine_of_Z_eq_zero hZ

#print axioms multiple_represents
#print axioms multiple_map
#print axioms run_represents
#print axioms run_map

end Erdos287.EcppJacobianSteps
