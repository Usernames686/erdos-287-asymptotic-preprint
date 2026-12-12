import SixRung

namespace Erdos287.QuarterPrimePair

open Erdos287.SixRung

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p : ℕ := 401362675 * 2 ^ 3286 + 1
def q : ℕ := 1204088025 * 2 ^ 3285 + 1
def n : ℕ := 2 * q
def endpoint : ℕ := 27 * n / 10

theorem p_prime : p.Prime :=
  prime_of_proth_certificate (s := 3285) (v := 401362675) (b := 3) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem q_prime : q.Prime :=
  prime_of_proth_certificate (s := 3284) (v := 1204088025) (b := 17) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem interval {M : ℕ} (hlo : n ≤ M) (hhi : M ≤ endpoint) : GapAt M := by
  rcases hlo.eq_or_lt with heq | hlt
  · subst M
    intro k hk f hmono hfirst hsum hlast
    have h := StepG3C.notTermA_sharp q_prime (t := 5) (by decide) (by decide)
      (show n = 2 * q from rfl) hk f hmono hfirst hsum (hlast.trans_lt (show n < (5 + 1) * q by decide))
    exact False.elim (h _ hlast)
  · apply gapAt_of_pair (p := q) (q := p) (n := n) (d := 2) (e := 3) (t := 5) (u := 8)
      q_prime p_prime rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hlt
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
    · exact hhi.trans_lt (by decide)
    · exact hhi.trans_lt (by decide)

def firstP : ℕ := 455585489 * 2 ^ 3285 + 1
def firstQ : ℕ := 1366756467 * 2 ^ 3284 + 1
def firstN : ℕ := 2 * firstQ
def firstEnd : ℕ := 27 * firstN / 10

theorem firstP_prime : firstP.Prime :=
  prime_of_proth_certificate (s := 3284) (v := 455585489) (b := 3) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem firstQ_prime : firstQ.Prime :=
  prime_of_proth_certificate (s := 3283) (v := 1366756467) (b := 5) (fuel := 3350)
    (by decide) rfl (by decide) (by decide) rfl

theorem first_interval {M : ℕ} (hlo : end6 < M) (hhi : M ≤ firstEnd) : GapAt M := by
  apply gapAt_of_pair (p := firstQ) (q := firstP) (n := firstN) (d := 2) (e := 3)
    (t := 5) (u := 8) firstQ_prime firstP_prime rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)
  · exact (show firstN + 1 ≤ end6 + 1 by decide).trans hlo
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans (by decide)
  · exact hhi.trans_lt (by decide)
  · exact hhi.trans_lt (by decide)

/-- Two certificates with consecutive denominators of the form 2q, 3p. -/
theorem from_G3 {M : ℕ} (hlo : end6 < M) (hhi : M ≤ endpoint) : GapAt M := by
  by_cases hfirst : M ≤ firstEnd
  · exact first_interval hlo hfirst
  · exact interval ((show n ≤ firstEnd by decide).trans (by omega)) hhi

theorem endpoint_bracket : 5 * 3 ^ 2091 ≤ endpoint ∧ endpoint < 5 * 3 ^ 2092 := by decide

theorem five_times_three_2091 : GapAt (5 * 3 ^ 2091) := interval (by decide) (by decide)

end

#print axioms p_prime
#print axioms q_prime
#print axioms firstP_prime
#print axioms firstQ_prime
#print axioms first_interval
#print axioms from_G3
#print axioms endpoint_bracket
#print axioms interval
#print axioms five_times_three_2091

end Erdos287.QuarterPrimePair
