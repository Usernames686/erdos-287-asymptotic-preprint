import PublicFiniteReplay

namespace Erdos287.EarlyElementaryReplay

open CertifiedMaximum SixRung

/-- Prime pair `p = odd * 2^exponent + 1`, `q = multiplier * p + 1`. -/
structure Rung where
  exponent : ℕ
  odd : ℕ
  multiplier : ℕ
  pBase : ℕ
  qBase : ℕ

namespace Rung

def p (r : Rung) : ℕ := r.odd * 2 ^ (r.exponent + 1) + 1
def n (r : Rung) : ℕ := r.multiplier * r.p
def q (r : Rung) : ℕ := r.n + 1
def upper (r : Rung) : ℕ := 27 * r.n / 10

def prothCheck (fuel : ℕ) (r : Rung) : Bool :=
  decide (1 < r.p ∧ r.p < (2 ^ (r.exponent + 1)) ^ 2 ∧
    r.odd * 2 ^ r.exponent < 2 ^ fuel) &&
    (modPow r.p fuel r.pBase (r.odd * 2 ^ r.exponent) == r.p - 1)

def orderCheck (fuel : ℕ) (r : Rung) : Bool :=
  decide (1 < r.q ∧ r.q < r.p ^ 2 ∧ r.q - 1 < 2 ^ fuel ∧ r.multiplier < 2 ^ fuel) &&
    (modPow r.q fuel r.qBase (r.q - 1) == 1) &&
    decide (Nat.Coprime (modPow r.q fuel r.qBase r.multiplier + r.q - 1) r.q)

private theorem prime_of_proth {fuel : ℕ} {r : Rung} (hc : prothCheck fuel r = true) :
    r.p.Prime := by
  simp only [prothCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  exact prime_of_proth_certificate (s := r.exponent) (v := r.odd)
    hc.1.1 (by simp [p]) hc.1.2.1 hc.1.2.2 hc.2

private theorem prime_of_order {fuel : ℕ} {r : Rung} (hp : r.p.Prime)
    (hc : orderCheck fuel r = true) : r.q.Prime := by
  simp only [orderCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨h1, hb, hfu, hfm⟩, hfull⟩, hcop⟩ := hc
  exact prime_of_prime_order_certificate h1 hp (by simp [q, n]) hb hfu hfm hfull hcop

def windowCheck (lo : ℕ) (r : Rung) : Bool :=
  let t := r.upper / r.p
  let u := r.upper / r.q
  decide (r.n ≤ lo ∧ lo < r.upper ∧ 1000 * r.upper + 2718 ≤ 2718 * r.n ∧
    0 < t ∧ 0 < u ∧ t * LemAGen.lcmUpto t < r.p ∧ u * LemAGen.lcmUpto u < r.q ∧
    r.upper < (t + 1) * r.p ∧ r.upper < (u + 1) * r.q)

def check (fuel lo : ℕ) (r : Rung) : Bool :=
  prothCheck fuel r && orderCheck fuel r && windowCheck lo r

theorem gap_of_check {fuel lo M : ℕ} {r : Rung}
    (hc : check fuel lo r = true) (hlo : lo < M) (hhi : M ≤ r.upper) : GapAt M := by
  simp only [check, Bool.and_eq_true] at hc
  have hp := prime_of_proth hc.1.1
  have hq := prime_of_order hp hc.1.2
  have hw := of_decide_eq_true hc.2
  obtain ⟨hn, _, hmin, ht, hu, htp, huq, hcapP, hcapQ⟩ := hw
  intro k hk s hmono hfirst hsum hlast
  exact (gapAt_of_pair hp hq (show r.n = r.multiplier * r.p from rfl)
    (show r.n + 1 = 1 * r.q by simp [q]) ht hu htp huq
    ((Nat.succ_le_succ hn).trans hlo)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hhi) 2718).trans hmin)
    (hhi.trans_lt hcapP) (hhi.trans_lt hcapQ)) hk s hmono hfirst hsum hlast

end Rung

def endOf (lo : ℕ) : List Rung → ℕ
  | [] => lo
  | r :: rows => endOf r.upper rows

def checkRows (fuel lo : ℕ) : List Rung → Bool
  | [] => true
  | r :: rows => r.check fuel lo && checkRows fuel r.upper rows

theorem through_checked_rows {fuel lo : ℕ} {rows : List Rung}
    (hlo : ∀ M ≤ lo, GapAt M) (hc : checkRows fuel lo rows = true) :
    ∀ M ≤ endOf lo rows, GapAt M := by
  induction rows generalizing lo with
  | nil => exact hlo
  | cons r rs ih =>
    have hsplit : r.check fuel lo = true ∧ checkRows fuel r.upper rs = true := by
      simpa only [checkRows, Bool.and_eq_true] using hc
    apply ih (lo := r.upper) _ hsplit.2
    intro M hM
    by_cases h : M ≤ lo
    · exact hlo M h
    · exact r.gap_of_check hsplit.1 (Nat.lt_of_not_ge h) hM

#print axioms through_checked_rows

end Erdos287.EarlyElementaryReplay
