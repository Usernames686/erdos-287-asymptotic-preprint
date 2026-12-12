import FullFiniteCoverage

namespace Erdos287.FivePowerSuccessor

open SixRung DirectedPrimeBridge

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

private theorem join {lo s m M : ℕ}
    (hp : (p s m).Prime) (hq : (q s m).Prime)
    (hpair : n s m + 1 = 7 * p s m)
    (budgetq : 16 * LemAGen.lcmUpto 16 < q s m)
    (budgetp : 18 * LemAGen.lcmUpto 18 < p s m)
    (overlap : n s m ≤ lo) (minimum : 1000 * bound s m + 2718 ≤ 2718 * n s m)
    (capq : bound s m < 17 * q s m) (capp : bound s m < 19 * p s m)
    (hl : lo < M) (hr : M ≤ bound s m) : GapAt M := by
  apply gapAt_of_pair (p := q s m) (q := p s m) (d := 6) (e := 7)
    (t := 16) (u := 18) hq hp rfl hpair (by decide) (by decide) budgetq budgetp
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt overlap hl)
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hr) 2718).trans minimum
  · exact hr.trans_lt capq
  · exact hr.trans_lt capp

def upper1 := bound 3295 2294388105

theorem cover1 {M : ℕ} (hl : DirectedPrimeBridge.end4 < M) (hr : M ≤ upper1) : GapAt M := by
  have hp : (p 3295 2294388105).Prime :=
    prime_of_proth_certificate (s := 3295) (v := 6883164315) (b := 11) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  have hq : (q 3295 2294388105).Prime :=
    prime_of_proth_certificate (s := 3294) (v := 16060716735) (b := 13) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  intro k hk seq hmono hfirst hsum hlast
  exact join hp hq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr hk seq hmono hfirst hsum hlast

def upper2 := bound 3296 3067346281

theorem cover2 {M : ℕ} (hl : upper1 < M) (hr : M ≤ upper2) : GapAt M := by
  have hp : (p 3296 3067346281).Prime :=
    prime_of_proth_certificate (s := 3296) (v := 9202038843) (b := 5) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  have hq : (q 3296 3067346281).Prime :=
    prime_of_proth_certificate (s := 3295) (v := 21471423967) (b := 3) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  intro k hk seq hmono hfirst hsum hlast
  exact join hp hq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr hk seq hmono hfirst hsum hlast

def upper3 := bound 3298 2053027425

theorem cover3 {M : ℕ} (hl : upper2 < M) (hr : M ≤ upper3) : GapAt M := by
  have hp : (p 3298 2053027425).Prime :=
    prime_of_proth_certificate (s := 3298) (v := 6159082275) (b := 7) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  have hq : (q 3298 2053027425).Prime :=
    prime_of_proth_certificate (s := 3297) (v := 14371191975) (b := 17) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  intro k hk seq hmono hfirst hsum hlast
  exact join hp hq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr hk seq hmono hfirst hsum hlast

def upper4 := bound 3299 2744855105

theorem cover4 {M : ℕ} (hl : upper3 < M) (hr : M ≤ upper4) : GapAt M := by
  have hp : (p 3299 2744855105).Prime :=
    prime_of_proth_certificate (s := 3299) (v := 8234565315) (b := 7) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  have hq : (q 3299 2744855105).Prime :=
    prime_of_proth_certificate (s := 3298) (v := 19213985735) (b := 3) (fuel := 3450)
      (by decide) rfl (by decide) (by decide) rfl
  intro k hk seq hmono hfirst hsum hlast
  exact join hp hq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr hk seq hmono hfirst hsum hlast

/-- All finite denominator sequences up to the last endpoint, including all minima. -/
theorem all_maxima {M : ℕ} (hM : M ≤ upper4) : GapAt M := by
  by_cases hprev : M ≤ DirectedPrimeBridge.end4
  · exact FullFiniteCoverage.through_current_endpoint hprev
  by_cases h1 : M ≤ upper1
  · exact cover1 (Nat.lt_of_not_ge hprev) h1
  by_cases h2 : M ≤ upper2
  · exact cover2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : M ≤ upper3
  · exact cover3 (Nat.lt_of_not_ge h2) h3
  exact cover4 (Nat.lt_of_not_ge h3) hM

theorem five_2101 : GapAt (5 * 3^2101) := cover1 (by decide) (by decide)

theorem five_2102 : GapAt (5 * 3^2102) := cover2 (by decide) (by decide)

theorem five_2103 : GapAt (5 * 3^2103) := cover3 (by decide) (by decide)

theorem five_2104 : GapAt (5 * 3^2104) := cover4 (by decide) (by decide)

theorem next_height : 5 * 3^2104 ≤ upper4 ∧ upper4 < 5 * 3^2105 := by decide

end

#print axioms all_maxima
#print axioms five_2101
#print axioms five_2102
#print axioms five_2103
#print axioms five_2104
#print axioms next_height

end Erdos287.FivePowerSuccessor
