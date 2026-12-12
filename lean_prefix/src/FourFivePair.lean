import QuarterPrimePair

namespace Erdos287.FourFivePair

open Erdos287.SixRung

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p₁ : ℕ := 1119030909 * 2 ^ 3285 + 1
def q₁ : ℕ := 5595154545 * 2 ^ 3283 + 1
def n₁ : ℕ := 4 * q₁
def e₁ : ℕ := 27 * n₁ / 10
def p₂ : ℕ := 1284881799 * 2 ^ 3286 + 1
def q₂ : ℕ := 6424408995 * 2 ^ 3284 + 1
def n₂ : ℕ := 4 * q₂
def e₂ : ℕ := 27 * n₂ / 10

theorem p₁_prime : p₁.Prime :=
  prime_of_proth_certificate (s := 3284) (v := 1119030909) (b := 13) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q₁_prime : q₁.Prime :=
  prime_of_proth_certificate (s := 3282) (v := 5595154545) (b := 7) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem p₂_prime : p₂.Prime :=
  prime_of_proth_certificate (s := 3285) (v := 1284881799) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q₂_prime : q₂.Prime :=
  prime_of_proth_certificate (s := 3283) (v := 6424408995) (b := 7) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

/-- The same small-cofactor argument applies on each entire closed interval. -/
private theorem gap_bridge {M P Q N E previous : ℕ}
    (hp : P.Prime) (hq : Q.Prime) (hN : N = 4 * Q) (hN1 : N + 1 = 5 * P)
    (hQ : 10 * LemAGen.lcmUpto 10 < Q) (hP : 13 * LemAGen.lcmUpto 13 < P)
    (overlap : N ≤ previous) (hmin : 1000 * E + 2718 ≤ 2718 * N)
    (q_window : E < 11 * Q) (p_window : E < 14 * P)
    (hlo : previous < M) (hhi : M ≤ E) : GapAt M := by
  apply gapAt_of_pair (p := Q) (q := P) (d := 4) (e := 5) (t := 10) (u := 13)
    hq hp hN hN1 (by decide) (by decide) hQ hP
  · omega
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans hmin
  · exact hhi.trans_lt q_window
  · exact hhi.trans_lt p_window

theorem first {M : ℕ} (hlo : QuarterPrimePair.endpoint < M) (hhi : M ≤ e₁) : GapAt M :=
  gap_bridge p₁_prime q₁_prime (N := n₁) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlo hhi

theorem second {M : ℕ} (hlo : e₁ < M) (hhi : M ≤ e₂) : GapAt M :=
  gap_bridge p₂_prime q₂_prime (N := n₂) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlo hhi

theorem from_G3 {M : ℕ} (hlo : end6 < M) (hhi : M ≤ e₂) : GapAt M := by
  by_cases h₀ : M ≤ QuarterPrimePair.endpoint
  · exact QuarterPrimePair.from_G3 hlo h₀
  · by_cases h₁ : M ≤ e₁
    · exact first (Nat.lt_of_not_ge h₀) h₁
    · exact second (Nat.lt_of_not_ge h₁) hhi

theorem bracket : 5 * 3 ^ 2093 ≤ e₂ ∧ e₂ < 5 * 3 ^ 2094 := by decide

theorem five_2092 : GapAt (5 * 3 ^ 2092) := first (by decide) (by decide)
theorem five_2093 : GapAt (5 * 3 ^ 2093) := second (by decide) (by decide)

end

#print axioms p₁_prime
#print axioms q₁_prime
#print axioms p₂_prime
#print axioms q₂_prime
#print axioms first
#print axioms second
#print axioms from_G3
#print axioms bracket
#print axioms five_2092
#print axioms five_2093

end Erdos287.FourFivePair
