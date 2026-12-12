import SixRung
import P287.Main2
import P287.StepA2

namespace Erdos287.PublicFiniteReplay

open Finset CertifiedMaximum SixRung

def main2End : ℕ :=
  858988211239796718174213

theorem through_main2 {M : ℕ} (h : M ≤ main2End) : GapAt M := by
  intro k hk s hmono hfirst hsum hlast
  exact Main2.erdos287_below hk s hmono hfirst hsum (hlast ▸ h)

/-- One row from the published finite certificate table. -/
structure Rung where
  upper : ℕ
  multiplierExponent : ℕ
  oddFactor : ℕ
  factorExponent : ℕ
  cutoff : ℕ
  pBase : ℕ
  qBase : ℕ

namespace Rung

def p (r : Rung) : ℕ := r.oddFactor * 2 ^ r.factorExponent + 1
def n (r : Rung) : ℕ := 2 ^ r.multiplierExponent * r.p
def q (r : Rung) : ℕ := r.n + 1

private def noTrialDivisor (h : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => !(h % (t + 2) == 0) && noTrialDivisor h t

private theorem noTrialDivisor_spec {h t : ℕ} (hcheck : noTrialDivisor h t = true)
    (d : ℕ) (hd : 2 ≤ d) (hmax : d ≤ t + 1) : ¬ d ∣ h := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [noTrialDivisor, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
    by_cases heq : d = j + 2
    · subst d
      intro hdvd
      simp [Nat.mod_eq_zero_of_dvd hdvd] at hcheck
    · exact ih hcheck.2 (by omega)

-- Check only divisors at most the integer square root of the small odd factor.
def smallPrimeCheck (h : ℕ) : Bool :=
  decide (2 ≤ h) && noTrialDivisor h (h.sqrt - 1)

private theorem prime_of_smallPrimeCheck {h : ℕ} (hp : smallPrimeCheck h = true) :
    h.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, fun d hd hmax => ?_⟩
  exact noTrialDivisor_spec hp.2 d hd (by omega)

def lucasCheck (m fuel a h : ℕ) : Bool :=
  decide (1 < m ∧ m - 1 < 2 ^ fuel ∧ (m - 1) % 2 = 0) &&
  (modPow m fuel a ((m - 1) / 2) == m - 1) &&
  !(modPow m fuel a ((m - 1) / h) == 1)

private theorem prime_of_two_factor_lucas {m h e fuel a : ℕ} (hh : h.Prime)
    (hshape : m - 1 = 2 ^ e * h) (hcheck : lucasCheck m fuel a h = true) :
    m.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at hcheck
  obtain ⟨⟨⟨hm, hf, heven⟩, hhalf⟩, hh'⟩ := hcheck
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub hm.le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hhalf' : (a : ZMod m) ^ ((m - 1) / 2) = -1 :=
    (pow_eq_of_modPow_eq ((Nat.div_le_self _ _).trans_lt hf) hhalf).trans hcast
  apply lucas_primality m (a : ZMod m)
  · have hexp : m - 1 = ((m - 1) / 2) * 2 := by omega
    calc
      (a : ZMod m) ^ (m - 1) = ((a : ZMod m) ^ ((m - 1) / 2)) ^ 2 := by
        rw [← pow_mul, ← hexp]
      _ = 1 := by simp [hhalf']
  · intro r hr hdvd
    rw [hshape, hr.dvd_mul] at hdvd
    have f : r = 2 ∨ r = h := by
      rcases hdvd with hr₂ | hrh
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow hr₂))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hh).mp hrh)
    apply pow_ne_one_of_modPow_ne_one hm ((Nat.div_le_self _ _).trans_lt hf)
    rcases f with rfl | rfl
    · rw [hhalf]
      omega
    · intro heq
      rw [heq] at hh'
      contradiction

def check (fuel lo : ℕ) (r : Rung) : Bool :=
  (smallPrimeCheck r.oddFactor && decide (1 ≤ r.cutoff ∧ r.n + 1 ≤ lo ∧ lo < r.upper ∧
    r.cutoff * Nat.factorial r.cutoff < r.p ∧ 2 * Nat.factorial 2 < r.q ∧
    r.upper < (r.cutoff + 1) * r.p ∧ r.upper < 3 * r.q ∧ 2 * r.upper + 20 ≤ 5 * r.n)) &&
    lucasCheck r.p fuel r.pBase r.oddFactor &&
    lucasCheck r.q fuel r.qBase r.p

theorem gap_of_check {fuel lo M : ℕ} {r : Rung}
    (hcheck : check fuel lo r = true) (hlo : lo < M) (hhi : M ≤ r.upper) : GapAt M := by
  obtain ⟨⟨⟨hodd, hc⟩, hp⟩, hq⟩ := by simpa only [check, Bool.and_eq_true] using hcheck
  have hdata := of_decide_eq_true hc
  obtain ⟨ht, hn, _, hpf, hqf, hpwin, hqwin, hm⟩ := hdata
  have hpp : r.p.Prime := prime_of_two_factor_lucas (e := r.factorExponent)
    (prime_of_smallPrimeCheck hodd) (by simp [p, mul_comm]) hp
  have hqp : r.q.Prime := prime_of_two_factor_lucas (e := r.multiplierExponent)
    hpp (by simp [q, n]) hq
  intro k hk s hmono hfirst hsum hlast
  exact StepA2.step_gap hpp hqp ht (by decide) hpf hqf
    (show r.n = 2 ^ r.multiplierExponent * r.p from rfl)
    (show r.n + 1 = 1 * r.q by simp [q]) hk s hmono hfirst hsum
    (hlast ▸ (Nat.succ_le_succ hn).trans hlo)
    (hlast ▸ hhi.trans_lt hpwin) (hlast ▸ hhi.trans_lt hqwin)
    (hlast ▸ (show 2 * M + 20 ≤ 5 * r.n by omega))

end Rung

def endOf (lo : ℕ) : List Rung → ℕ
  | [] => lo
  | r :: rows => endOf r.upper rows

def checkRows (fuel lo : ℕ) : List Rung → Bool
  | [] => true
  | r :: rows => r.check fuel lo && checkRows fuel r.upper rows

/-- If the first closed range ends at `lo`, then every row covers up to its successor. -/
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

#print axioms through_main2
#print axioms through_checked_rows

end Erdos287.PublicFiniteReplay
