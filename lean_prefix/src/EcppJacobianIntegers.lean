import EcppJacobianRows

namespace Erdos287.EcppChainNumbers

open WeierstrassCurve Erdos287.EcppJacobianSteps

structure IPoint where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving Inhabited, Repr, DecidableEq

def IPoint.cast (p : IPoint) (n : ℕ) : Triple (ZMod n) := ![p.x, p.y, p.z]

def IPoint.reduce (n : ℕ) (x y z : ℤ) : IPoint := ⟨x % n, y % n, z % n⟩

def IPoint.dbl (n : ℕ) (a : ℤ) (p : IPoint) : IPoint :=
  let d := (3 * p.x ^ 2 + a * p.z ^ 4) % n
  let t := (2 * p.y) % n
  let t2 := (t ^ 2) % n
  let xt := (p.x * t2) % n
  let x := (d ^ 2 - 2 * xt) % n
  IPoint.reduce n x (d * (xt - x) - p.y * t2 * t) (p.z * t)

def IPoint.add (n : ℕ) (a b : ℤ) (p q : IPoint) : IPoint :=
  let p2 := (p.z ^ 2) % n
  let p3 := (p2 * p.z) % n
  let q2 := (q.z ^ 2) % n
  let q3 := (q2 * q.z) % n
  let px := (p.x * q2) % n
  let qx := (q.x * p2) % n
  let py := (p.y * q3) % n
  let qy := (q.y * p3) % n
  let z2 := (p2 * q2) % n
  let x := p.x * q.x * (px + qx) - 2 * p.y * q.y * (p.z * q.z) +
    z2 * (a * (px + qx) + 2 * b * z2)
  let y := p.y * p3 * (q.x ^ 3 - 2 * q.y ^ 2) +
    q.y * q3 * (2 * p.y ^ 2 - p.x ^ 3) +
    3 * p.x * q.x * (p.x * q.y * p2 * q.z - p.y * q.x * p.z * q2) +
    a * (qy * q.x * p3 * q.z + qy * p.x * p.z * q3 -
      py * q.x * p3 * q.z - py * p.x * p.z * q3) +
    2 * b * p3 * q3 * (qy - py)
  IPoint.reduce n x y (px - qx)

def Entry.bInt (e : Entry) : ℤ := (e.y ^ 2 - e.x ^ 3 - e.a * e.x) % e.n

private lemma reduce_cast (n : ℕ) (x y z : ℤ) :
    (IPoint.reduce n x y z).cast n = ![(x : ZMod n), (y : ZMod n), (z : ZMod n)] := by
  simp only [IPoint.reduce, IPoint.cast, ZMod.intCast_mod]

private lemma coord0 {T : Type*} (x y z : T) : (![x, y, z] : Triple T) 0 = x := rfl
private lemma coord1 {T : Type*} (x y z : T) : (![x, y, z] : Triple T) 1 = y := rfl
private lemma coord2 {T : Type*} (x y z : T) : (![x, y, z] : Triple T) 2 = z := rfl

local macro "coordinate_simp" : tactic =>
  `(tactic| simp only [ZMod.intCast_mod, Int.cast_add, Int.cast_sub, Int.cast_mul,
     Int.cast_pow, Int.cast_ofNat, Int.cast_one, Int.cast_neg, Jacobian.fin3_def_ext,
     Matrix.vecCons, Matrix.vecHead, Matrix.vecTail, Fin.cons_zero, Fin.cons_succ, Fin.isValue, zero_mul, mul_zero, add_zero, zero_add,
     sub_zero, neg_zero])

theorem dbl_cast (e : Entry) (p : IPoint) :
    (p.dbl e.n e.a).cast e.n = (e.curve e.n).toJacobian.dblXYZ (p.cast e.n) := by
  rw [IPoint.dbl, reduce_cast, Jacobian.dblXYZ, Jacobian.dblY, Jacobian.negY_eq,
    Jacobian.negDblY, Jacobian.dblX, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY]
  apply funext
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => Fin.elim0 u) k) j) i <;> simp only [Entry.curve, IPoint.cast, WeierstrassCurve.toJacobian] <;>
    simp only [coord0, coord1, coord2] <;> coordinate_simp <;> ring

theorem add_cast (e : Entry) (p q : IPoint) :
    (p.add e.n e.a e.bInt q).cast e.n = (e.curve e.n).toJacobian.addXYZ (p.cast e.n) (q.cast e.n) := by
  rw [IPoint.add, reduce_cast, Jacobian.addXYZ, Jacobian.addY, Jacobian.negY_eq,
    Jacobian.negAddY, Jacobian.addX, Jacobian.addZ]
  apply funext
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => Fin.elim0 u) k) j) i <;> simp only [Entry.curve, Entry.bInt, IPoint.cast, WeierstrassCurve.toJacobian] <;>
    simp only [coord0, coord1, coord2] <;> coordinate_simp <;> ring

def IPoint.run (e : Entry) (base : IPoint) : List Bool → IPoint → IPoint
  | [], acc => acc
  | bit :: rest, acc =>
    let next := acc.dbl e.n e.a
    IPoint.run e base rest (if bit then next.add e.n e.a e.bInt base else next)

def IPoint.multiple (e : Entry) (k : ℕ) (p : IPoint) : IPoint :=
  IPoint.run e p k.bits.reverse ⟨1, 1, 0⟩

theorem run_cast (e : Entry) (p acc : IPoint) (bs : List Bool) :
    (IPoint.run e p bs acc).cast e.n =
      run (e.curve e.n).toJacobian (p.cast e.n) bs (acc.cast e.n) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [IPoint.run, run, Bool.false_eq_true, if_false, if_true, ih, add_cast, dbl_cast]

theorem multiple_cast (e : Entry) (k : ℕ) (p : IPoint) :
    (IPoint.multiple e k p).cast e.n = multiple (e.curve e.n).toJacobian k (p.cast e.n) := by
  rw [IPoint.multiple, multiple, run_cast]
  simp [IPoint.cast]

def unitTest (u : ℤ) (n : ℕ) := decide (0 ≤ u ∧ u.toNat.Coprime n)
theorem isUnit_of_unitTest {u : ℤ} {n : ℕ} (h : unitTest u n = true) : IsUnit (u : ZMod n) := by
  obtain ⟨hu, hc⟩ := of_decide_eq_true (show decide _ = true from h)
  have hcast : ((u.toNat : ℕ) : ZMod n) = u := by
    exact_mod_cast congrArg (fun i : ℤ => (i : ZMod n)) (Int.toNat_of_nonneg hu)
  rw [← hcast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

def Entry.intEndpoints (e : Entry) : Bool :=
  let q := IPoint.multiple e e.v ⟨e.x, e.y, 1⟩
  let t := IPoint.multiple e e.child q
  (unitTest q.z e.n && unitTest t.x e.n) && (t.z == 0)

theorem Entry.endpoints_of_intEndpoints (e : Entry) (h : e.intEndpoints = true) : e.Endpoints := by
  let p : IPoint := ⟨e.x, e.y, 1⟩
  let q := IPoint.multiple e e.v p
  let t := IPoint.multiple e e.child q
  have hq : q.cast e.n = e.vPoint := by
    have hp : p.cast e.n = e.start e.n := by simp [p, IPoint.cast, Entry.start]
    rw [Entry.vPoint, ← hp]
    exact multiple_cast e e.v p
  have ht : t.cast e.n = e.childPoint := by
    rw [Entry.childPoint, ← hq, ← multiple_cast]
  change ((unitTest q.z e.n && unitTest t.x e.n) && (t.z == 0)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold Entry.Endpoints
  rw [← hq, ← ht]
  refine ⟨isUnit_of_unitTest h.1.1, isUnit_of_unitTest h.1.2, ?_⟩
  change (t.z : ZMod e.n) = 0
  rw [h.2, Int.cast_zero]

theorem candidate_prime_of_integer_checks (hc : rows.all Entry.intEndpoints = true) :
    candidate.Prime :=
  candidate_prime_of_jacobian_endpoints fun e he =>
    e.endpoints_of_intEndpoints (List.all_eq_true.mp hc e he)

#print axioms candidate_prime_of_integer_checks

end Erdos287.EcppChainNumbers
