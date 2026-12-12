import PublicFiniteLadder
import EarlyElementaryLadder
import DirectedPrimeBridge

namespace Erdos287.FullFiniteCoverage

open SixRung

set_option exponentiation.threshold 10000
set_option maxRecDepth 250000

/-- For every ending denominator through the current elementary endpoint,
the entire original sequence statement holds. -/
theorem through_current_endpoint {M : ℕ} (hM : M ≤ DirectedPrimeBridge.end4) : GapAt M := by
  by_cases hstart : M ≤ startG
  · exact EarlyElementaryReplay.through_startG PublicFiniteReplay.through_B M hstart
  by_cases hG3 : M ≤ end6
  · exact gapAt_six_rung (Nat.lt_of_not_ge hstart) hG3
  exact DirectedPrimeBridge.from_G3 (Nat.lt_of_not_ge hG3) hM

#print axioms through_current_endpoint
end Erdos287.FullFiniteCoverage
