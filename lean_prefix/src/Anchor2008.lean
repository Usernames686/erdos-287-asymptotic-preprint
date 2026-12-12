import ArchivedPrime1232
import SecondAnchor3000

namespace Erdos287.Anchor2008

open Finset
open IntegralWindow2110 (q)
open SixRung (GapAt)
open SuccessorAdjacentIntervals (integralEndpoint)

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def V : ℕ := 2008 * q - 1

theorem next_eq : V + 1 = 2008 * q := by decide +kernel

private theorem trace_full :
    (MinusNeighbor1762.tracePairMod (V : ℤ) 3 3380 (V + 1)).1 = 2 := by
  rfl

private theorem trace_short :
    Int.gcd ((MinusNeighbor1762.tracePairMod (V : ℤ) 3 3380 2008).1 - 2) V = 1 := by
  rfl

/-- The trace-3 Lucas certificate for the left neighbor of `2008 * q`. -/
theorem V_prime : V.Prime :=
  MinusNeighbor1762.prime_of_trace_certificate SuccessorAdjacentIntervals.q_prime
    (by decide +kernel) next_eq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) trace_full trace_short

theorem window_bounds :
    V < integralEndpoint 788 ∧ 3001 * q < 2 * V ∧ 1 < V := by
  decide +kernel

/-- The consecutive omissions at `V` and `V + 1` exclude all minima in this interval. -/
theorem all_maxima {M : ℕ} (hlo : V ≤ M) (hhi : M < 3001 * q) : GapAt M := by
  intro k hk seq hmono hfirst hsum hlast
  have hcap := hhi.trans window_bounds.2.1
  have hmissV := StepG3C.notTermA_sharp V_prime (t := 1) (by decide) (by decide +kernel)
    (show V = 1 * V from (one_mul V).symm) hk seq hmono hfirst hsum (hlast ▸ hcap)
  obtain ⟨hDpos, hDlast, hDsum⟩ := StepAB.setup hk seq hmono hfirst hsum
  have hDint : (∑ d ∈ image seq univ, (d : ℚ)⁻¹) = ((1 : ℤ) : ℚ) := by
    simpa using hDsum
  have hnoQ := SecondAnchor3000.no_dvd_of_integer_sum (h := 1) (by decide)
    (fun d hd => ⟨hDpos d hd, by simpa only [pow_one] using
      ((hDlast d hd).trans_lt (hlast ▸ hhi))⟩) hDint
  have hmissNext (i : Fin k) : seq i ≠ V + 1 := by
    intro he
    exact hnoQ (seq i) (mem_image_of_mem seq (mem_univ i))
      (by rw [he, next_eq, pow_one]; exact dvd_mul_left q 2008)
  rcases SuccessorAdjacentIntervals.gap_or_large_minimum hlo hk seq hlast hmissV hmissNext
    with hgap | hlarge
  · exact hgap
  have hleft := PCI.two_mul_first_le_last hk seq hmono (by omega) hsum
  rw [hlast] at hleft
  omega

/-- A continuous prefix of excluded maxima up to `3001 * q - 1`, inclusive. -/
theorem through_3001q {M : ℕ} (hM : M < 3001 * q) : GapAt M := by
  by_cases hleft : M ≤ integralEndpoint 788
  · exact ArchivedPrime1232.through_second_integral_endpoint hleft
  exact all_maxima (window_bounds.1.le.trans (Nat.le_of_not_ge hleft)) hM

#print axioms next_eq
#print axioms trace_full
#print axioms trace_short
#print axioms V_prime
#print axioms window_bounds
#print axioms all_maxima
#print axioms through_3001q

end Erdos287.Anchor2008
