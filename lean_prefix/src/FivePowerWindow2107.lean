import FivePowerSuccessor

namespace Erdos287.FivePowerWindow2107

open SixRung DirectedPrimeBridge CertifiedMaximum

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- An endpoint chosen to meet the rational minimum bound of `gapAt_of_pair`. -/
def upper (s m : ℕ) := 2718 * (n s m - 1) / 1000

private abbrev prothOK (r e v b : ℕ) : Prop :=
  1 < r ∧ r - 1 = v * 2^(e+1) ∧ r < (2^(e+1))^2 ∧
  v * 2^e < 2^3450 ∧ modPow r 3450 b (v * 2^e) = r-1

private theorem prime_from_row {r e v b : ℕ} (h : prothOK r e v b) : r.Prime := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact prime_of_proth_certificate h1 h2 h3 h4 h5

private abbrev boundsOK (lo s m : ℕ) : Prop :=
  n s m + 1 = 7 * p s m ∧ 16 * LemAGen.lcmUpto 16 < q s m ∧
  19 * LemAGen.lcmUpto 19 < p s m ∧ n s m ≤ lo ∧
  1000 * upper s m + 2718 ≤ 2718 * n s m ∧
  upper s m < 17 * q s m ∧ upper s m < 20 * p s m

private theorem join {lo s m bp bq M : ℕ}
    (hp : prothOK (p s m) s (3*m) bp)
    (hq : prothOK (q s m) (s-1) (7*m) bq)
    (hb : boundsOK lo s m)
    (prev : ∀ {K : ℕ}, K ≤ lo → GapAt K) (hr : M ≤ upper s m) : GapAt M := by
  by_cases hl : M ≤ lo
  · exact prev hl
  obtain ⟨pair, qbudget, pbudget, left, minimum, qcap, pcap⟩ := hb
  exact gapAt_of_pair (d := 6) (e := 7) (t := 16) (u := 19) (prime_from_row hq)
    (prime_from_row hp) rfl pair (by decide) (by decide) qbudget pbudget
    (Nat.succ_le_of_lt (lt_of_le_of_lt left (Nat.lt_of_not_ge hl)))
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hr) 2718).trans minimum)
    (hr.trans_lt qcap) (hr.trans_lt pcap)

private theorem row1 {M : ℕ} (hr : M ≤ upper 3301 1835640285) : GapAt M :=
  join (bp := 11) (bq := 11) (by decide) (by decide) (by decide)
    FivePowerSuccessor.all_maxima hr

private theorem row2 {M : ℕ} (hr : M ≤ upper 3302 2453367397) : GapAt M :=
  join (bp := 11) (bq := 3) (by decide) (by decide) (by decide) row1 hr

private theorem row3 {M : ℕ} (hr : M ≤ upper 3304 1642587333) : GapAt M :=
  join (bp := 11) (bq := 5) (by decide) (by decide) (by decide) row2 hr

/-- Every denominator sequence through the fourth closed endpoint, with any minimum. -/
theorem all_maxima {M : ℕ} (hr : M ≤ upper 3305 2196559665) : GapAt M :=
  join (bp := 7) (bq := 11) (by decide) (by decide) (by decide) row3 hr

theorem five_2105 : GapAt (5 * 3^2105) := row2 (by decide)
theorem five_2106 : GapAt (5 * 3^2106) := row3 (by decide)
theorem five_2107 : GapAt (5 * 3^2107) := all_maxima (by decide)

theorem next_height : 5 * 3^2107 ≤ upper 3305 2196559665 ∧
    upper 3305 2196559665 < 5 * 3^2108 := by decide

#print axioms all_maxima
#print axioms five_2105
#print axioms five_2106
#print axioms five_2107
#print axioms next_height

end Erdos287.FivePowerWindow2107
