import SixSevenContinuation

namespace Erdos287.DirectedPrimeBridge

open SixRung

section
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def p (s m : ℕ) := (3*m)*2^(s+1)+1
def q (s m : ℕ) := (7*m)*2^s+1
def n (s m : ℕ) := 6*q s m
def bound (s m : ℕ) := 27*n s m/10

private theorem join {lo s m M : ℕ}
    (hp : (p s m).Prime) (hq : (q s m).Prime)
    (hpair : n s m + 1 = 7*p s m)
    (budget_q : 16 * LemAGen.lcmUpto 16 < q s m)
    (budget_p : 18 * LemAGen.lcmUpto 18 < p s m)
    (overlap : n s m ≤ lo)
    (minimum : 1000 * bound s m + 2718 ≤ 2718 * n s m)
    (qcap : bound s m < 17*q s m) (pcap : bound s m < 19*p s m)
    (hl : lo < M) (hr : M ≤ bound s m) : GapAt M := by
  apply gapAt_of_pair (p := q s m) (q := p s m) (d := 6) (e := 7)
    (t := 16) (u := 18) hq hp rfl hpair (by decide) (by decide) budget_q budget_p
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt overlap hl)
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hr) 2718).trans minimum
  · exact hr.trans_lt qcap
  · exact hr.trans_lt pcap

def end1 := bound 3289 2864698115

private theorem p1_prime : (p 3289 2864698115).Prime :=
  prime_of_proth_certificate (s := 3289) (v := 8594094345) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q1_prime : (q 3289 2864698115).Prime :=
  prime_of_proth_certificate (s := 3288) (v := 20052886805) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem row1 {M : ℕ} (hl : SixSevenContinuation.e₄ < M) (hr : M ≤ end1) : GapAt M :=
  join p1_prime q1_prime (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr

def end2 := bound 3291 1919655141

private theorem p2_prime : (p 3291 1919655141).Prime :=
  prime_of_proth_certificate (s := 3291) (v := 5758965423) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q2_prime : (q 3291 1919655141).Prime :=
  prime_of_proth_certificate (s := 3290) (v := 13437585987) (b := 5) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem row2 {M : ℕ} (hl : end1 < M) (hr : M ≤ end2) : GapAt M :=
  join p2_prime q2_prime (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr

def end3 := bound 3292 2566247083

private theorem p3_prime : (p 3292 2566247083).Prime :=
  prime_of_proth_certificate (s := 3292) (v := 7698741249) (b := 7) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q3_prime : (q 3292 2566247083).Prime :=
  prime_of_proth_certificate (s := 3291) (v := 17963729581) (b := 3) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem row3 {M : ℕ} (hl : end2 < M) (hr : M ≤ end3) : GapAt M :=
  join p3_prime q3_prime (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr

def end4 := bound 3294 1715343699

private theorem p4_prime : (p 3294 1715343699).Prime :=
  prime_of_proth_certificate (s := 3294) (v := 5146031097) (b := 5) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

private theorem q4_prime : (q 3294 1715343699).Prime :=
  prime_of_proth_certificate (s := 3293) (v := 12007405893) (b := 5) (fuel := 3450)
    (by decide) rfl (by decide) (by decide) rfl

theorem row4 {M : ℕ} (hl : end3 < M) (hr : M ≤ end4) : GapAt M :=
  join p4_prime q4_prime (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hl hr

theorem from_G3 {M : ℕ} (hl : SixRung.end6 < M) (hr : M ≤ end4) : GapAt M := by
  by_cases h₀ : M ≤ SixSevenContinuation.e₄
  · exact SixSevenContinuation.from_G3 hl h₀
  by_cases h1 : M ≤ end1
  · exact row1 (Nat.lt_of_not_ge h₀) h1
  by_cases h2 : M ≤ end2
  · exact row2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : M ≤ end3
  · exact row3 (Nat.lt_of_not_ge h2) h3
  exact row4 (Nat.lt_of_not_ge h3) hr

theorem five_2097 : GapAt (5*3^2097) := row1 (by decide) (by decide)
theorem five_2098 : GapAt (5*3^2098) := row2 (by decide) (by decide)
theorem five_2099 : GapAt (5*3^2099) := row3 (by decide) (by decide)
theorem five_2100 : GapAt (5*3^2100) := row4 (by decide) (by decide)
theorem next_bracket : 5*3^2100 ≤ end4 ∧ end4 < 5*3^2101 := by decide

end

#print axioms from_G3
#print axioms five_2097
#print axioms five_2098
#print axioms five_2099
#print axioms five_2100
#print axioms next_bracket
end Erdos287.DirectedPrimeBridge
