import EcppJacobianSteps
import EcppRowPoints

namespace Erdos287.EcppChainNumbers

open WeierstrassCurve Erdos287.EcppJacobianSteps

def Entry.start (e : Entry) (r : ℕ) : Triple (ZMod r) := ![e.x, e.y, 1]

noncomputable def Entry.vPoint (e : Entry) : Triple (ZMod e.n) :=
  multiple (e.curve e.n).toJacobian e.v (e.start e.n)

noncomputable def Entry.childPoint (e : Entry) : Triple (ZMod e.n) :=
  multiple (e.curve e.n).toJacobian e.child e.vPoint

theorem Entry.map_curve (e : Entry) {r : ℕ} (hr : r ∣ e.n) :
    (e.curve e.n).map (ZMod.castHom hr (ZMod r)) = e.curve r := by
  ext <;> simp only [Entry.curve, WeierstrassCurve.map, map_zero, map_intCast]

theorem Entry.map_start (e : Entry) {r : ℕ} (hr : r ∣ e.n) :
    ZMod.castHom hr (ZMod r) ∘ e.start e.n = e.start r := by
  ext i
  fin_cases i
  · exact map_intCast _ _
  · exact map_intCast _ _
  · exact map_one _

theorem Entry.map_vPoint (e : Entry) {r : ℕ} (hr : r ∣ e.n) :
    ZMod.castHom hr (ZMod r) ∘ e.vPoint = multiple (e.curve r).toJacobian e.v (e.start r) := by
  have h := multiple_map (e.curve e.n).toJacobian (ZMod.castHom hr (ZMod r)) (e.start e.n) e.v
  simpa only [Entry.map_curve, Entry.map_start, Entry.vPoint] using h.symm

theorem Entry.map_childPoint (e : Entry) {r : ℕ} (hr : r ∣ e.n) :
    ZMod.castHom hr (ZMod r) ∘ e.childPoint =
      multiple (e.curve r).toJacobian e.child (ZMod.castHom hr (ZMod r) ∘ e.vPoint) := by
  have h := multiple_map (e.curve e.n).toJacobian (ZMod.castHom hr (ZMod r)) e.vPoint e.child
  simpa only [Entry.map_curve, Entry.childPoint] using h.symm

theorem Entry.start_represents (e : Entry) (he : e ∈ rows) {r : ℕ} [Fact r.Prime]
    (hr : r ∣ e.n) :
    Represents (e.curve r).toJacobian (e.start r) (e.initialPoint he r hr) := by
  have hn := Jacobian.nonsingular_some (W' := (e.curve r).toJacobian) (a := (e.x : ZMod r))
    (b := (e.y : ZMod r))
  have h := hn.mpr (initial_nonsingular e he r hr)
  exact Or.inr ⟨h, Jacobian.Point.toAffine_some h⟩

def Entry.Endpoints (e : Entry) : Prop :=
  IsUnit (e.vPoint 2) ∧ IsUnit (e.childPoint 0) ∧ e.childPoint 2 = 0

theorem Entry.has_multiplications (e : Entry) (he : e ∈ rows) {r : ℕ} [Fact r.Prime]
    (hr : r ∣ e.n) (hc : e.Endpoints) :
    e.v • e.initialPoint he r hr ≠ 0 ∧ e.child • (e.v • e.initialPoint he r hr) = 0 := by
  let f := ZMod.castHom hr (ZMod r)
  have hv := multiple_represents (e.start_represents he hr) e.v
  rw [← e.map_vPoint hr] at hv
  have hl := multiple_represents hv e.child
  rw [← e.map_childPoint hr] at hl
  exact ⟨ne_zero_of_Z hv ((hc.1.map f).ne_zero),
    eq_zero_of_X_Z hl ((hc.2.1.map f).ne_zero) (show f (e.childPoint 2) = 0 by rw [hc.2.2, map_zero])⟩

theorem candidate_prime_of_jacobian_endpoints (h : ∀ e ∈ rows, e.Endpoints) :
    candidate.Prime := by
  apply candidate_prime_of_multiplications
  intro e he r _ hr
  exact e.has_multiplications he hr (h e he)

#print axioms candidate_prime_of_jacobian_endpoints

end Erdos287.EcppChainNumbers
