import EcppPointBound
import CertifiedMaximum
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Term
import Lean.Data.Json

namespace Erdos287.EcppChainNumbers

open Lean
open Erdos287.CertifiedMaximum (prime_of_lucas_certificate)

structure Entry where
  n : ℕ
  t : ℤ
  v : ℕ
  a : ℤ
  x : ℤ
  y : ℤ
  deriving Inhabited, Lean.ToExpr

private def fromRow (j : Json) : Except String Entry := do
  let row ← j.getArr?
  if row.size != 5 then throw "expected five row fields"
  let pt ← (← j.getArrVal? 4).getArr?
  if pt.size != 2 then throw "expected two point coordinates"
  return ⟨← (← j.getArrVal? 0).getNat?, ← (← j.getArrVal? 1).getInt?,
    ← (← j.getArrVal? 2).getNat?, ← (← j.getArrVal? 3).getInt?,
    ← pt[0]!.getInt?, ← pt[1]!.getInt?⟩

private def loadRows : Except String (List Entry) := do
  let root ← Json.parse (include_str "ecpp_s2110.json")
  let entries ← root.getArr?
  return (← entries.mapM fromRow).toList

elab "storedEcppRows" : term => do
  match loadRows with
  | .ok entries => return toExpr entries
  | .error e => throwError "invalid ECPP input: {e}"

def rows : List Entry := storedEcppRows

def candidate : ℕ := (9 * (7 * 2681322425 * 2 ^ 3309 + 1) - 1) / 328
def terminal : ℕ := 558731160638509

def Entry.child (e : Entry) : ℕ := ((e.n : ℤ) + 1 - e.t).toNat / e.v

def Entry.goodReduction (e : Entry) : Bool :=
  let b := (e.y ^ 2 - e.x ^ 3 - e.a * e.x) % e.n
  decide (Nat.gcd (6 * (4 * e.a ^ 3 + 27 * b ^ 2)).natAbs e.n = 1)

def Entry.check (e : Entry) : Bool :=
  decide (2 ≤ e.n ∧ 0 < e.v ∧ (e.n : ℤ) + 1 - e.t = ↑(e.v * e.child) ∧
    4 * e.n < (e.child - 1) ^ 2)

def links : ℕ → List Entry → Bool
  | n, [] => n == terminal
  | n, e :: rest => (n == e.n && e.check) && links e.child rest

/-- Leaf Lucas test; all eight prime divisors of the predecessor are explicit. -/
theorem terminal_prime : terminal.Prime := by
  refine prime_of_lucas_certificate (fuel := 50) (a := 2)
    (factors := [2, 3, 11, 13, 23, 73, 109, 1779133]) (by decide) (by decide)
    (by rfl) ?_ (by rfl)
  intro r hr hrd
  have hf : terminal - 1 = 2 ^ 2 * (3 * (11 * (13 * (23 * (73 * (109 * 1779133)))))) := by rfl
  rw [hf] at hrd
  simp only [hr.dvd_mul] at hrd
  rcases hrd with h | h | h | h | h | h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
    simp [this]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 23)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 73)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 109)).mp h]
  · simp [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 1779133)).mp h]

set_option exponentiation.threshold 5000 in
theorem candidate_numerator : 328 * candidate = 9 * (7 * 2681322425 * 2 ^ 3309 + 1) - 1 := by rfl

set_option maxRecDepth 20000 in
theorem row_count : rows.length = 115 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
theorem chain_links : links candidate rows = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good_reduction : rows.all Entry.goodReduction = true := by rfl

/-- All squared bounds exceed the base criterion by a factor at least 276,
and a recorded row attains 276 after integer division. -/
def Entry.margin (e : Entry) : ℕ := (e.child - 1) ^ 2 / (4 * e.n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem minimum_margin :
    rows.all (fun e => decide (276 ≤ e.margin)) = true ∧
    rows.any (fun e => e.margin == 276) = true := ⟨rfl, rfl⟩

/-- The geometric hypothesis that remains to be furnished by scalar multiplication. -/
def HasPoints (e : Entry) : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], r ∣ e.n →
    ∃ (W : WeierstrassCurve.Affine (ZMod r)) (P : W.Point), P ≠ 0 ∧ e.child • P = 0

theorem prime_of_checked_links (n : ℕ) (xs : List Entry) (ok : links n xs = true)
    (pts : ∀ e ∈ xs, HasPoints e) : n.Prime := by
  induction xs generalizing n with
  | nil =>
    have h : n = terminal := by simpa [links] using ok
    simpa [h] using terminal_prime
  | cons e xs ih =>
    simp only [links, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, he⟩, rest⟩ := ok
    have hc := ih _ rest (fun u hu => pts u (List.mem_cons_of_mem _ hu))
    have he' := of_decide_eq_true (show decide _ = true from he)
    exact EcppPointBound.prime_of_curve_points he'.1 hc he'.2.2.2 (pts e (by simp))

theorem candidate_prime_of_row_points (pts : ∀ e ∈ rows, HasPoints e) : candidate.Prime :=
  prime_of_checked_links _ _ chain_links pts

#print axioms terminal_prime
#print axioms candidate_numerator
#print axioms row_count
#print axioms chain_links
#print axioms minimum_margin
#print axioms good_reduction
#print axioms candidate_prime_of_row_points

end Erdos287.EcppChainNumbers
