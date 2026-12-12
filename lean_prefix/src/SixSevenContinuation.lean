import SixSevenPair

namespace Erdos287.SixSevenContinuation

open SixRung

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p₃ : ℕ := 9365309361 * 2 ^ 3288 + 1
def q₃ : ℕ := 21852388509 * 2 ^ 3287 + 1
def n₃ : ℕ := 6 * q₃
def e₃ : ℕ := 27 * n₃ / 10

def p₄ : ℕ := 6428353689 * 2 ^ 3289 + 1
def q₄ : ℕ := 14999491941 * 2 ^ 3288 + 1
def n₄ : ℕ := 6 * q₄
def e₄ : ℕ := 27 * n₄ / 10

theorem p₃_prime : p₃.Prime :=
  prime_of_proth_certificate (s := 3287) (v := 9365309361) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q₃_prime : q₃.Prime :=
  prime_of_proth_certificate (s := 3286) (v := 21852388509) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem p₄_prime : p₄.Prime :=
  prime_of_proth_certificate (s := 3288) (v := 6428353689) (b := 7) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q₄_prime : q₄.Prime :=
  prime_of_proth_certificate (s := 3287) (v := 14999491941) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

private theorem gap_bridge {M P Q N E previous : ℕ}
    (hp : P.Prime) (hq : Q.Prime) (hN : N = 6 * Q) (hN1 : N + 1 = 7 * P)
    (hQ : 16 * LemAGen.lcmUpto 16 < Q) (hP : 18 * LemAGen.lcmUpto 18 < P)
    (overlap : N ≤ previous) (hmin : 1000 * E + 2718 ≤ 2718 * N)
    (q_window : E < 17 * Q) (p_window : E < 19 * P)
    (hlo : previous < M) (hhi : M ≤ E) : GapAt M := by
  apply gapAt_of_pair (p := Q) (q := P) (d := 6) (e := 7) (t := 16) (u := 18)
    hq hp hN hN1 (by decide) (by decide) hQ hP
  · omega
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans hmin
  · exact hhi.trans_lt q_window
  · exact hhi.trans_lt p_window

theorem third {M : ℕ} (hlo : SixSevenPair.e₂ < M) (hhi : M ≤ e₃) : GapAt M :=
  gap_bridge p₃_prime q₃_prime (N := n₃) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlo hhi

theorem fourth {M : ℕ} (hlo : e₃ < M) (hhi : M ≤ e₄) : GapAt M :=
  gap_bridge p₄_prime q₄_prime (N := n₄) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlo hhi

theorem from_G3 {M : ℕ} (hlo : end6 < M) (hhi : M ≤ e₄) : GapAt M := by
  by_cases h₂ : M ≤ SixSevenPair.e₂
  · exact SixSevenPair.from_G3 hlo h₂
  · by_cases h₃ : M ≤ e₃
    · exact third (Nat.lt_of_not_ge h₂) h₃
    · exact fourth (Nat.lt_of_not_ge h₃) hhi

theorem bracket : 5 * 3 ^ 2096 ≤ e₄ ∧ e₄ < 5 * 3 ^ 2097 := by decide

theorem five_2096 : GapAt (5 * 3 ^ 2096) := third (by decide) (by decide)

end

#print axioms p₃_prime
#print axioms q₃_prime
#print axioms p₄_prime
#print axioms q₄_prime
#print axioms third
#print axioms fourth
#print axioms from_G3
#print axioms bracket
#print axioms five_2096

end Erdos287.SixSevenContinuation
