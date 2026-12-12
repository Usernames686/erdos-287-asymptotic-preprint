import Anchor2008

/- The exact left endpoint of Theorem 1.2 in the working manuscript.
   This restatement checks the boundary and quantifier without invoking the analytic paper. -/
namespace Erdos287.PrefixEndpoint

set_option exponentiation.threshold 10000

def M0 : ℕ := 3001 * (7 * 2681322425 * 2 ^ 3309 + 1)

theorem right_boundary : M0 = 3001 * IntegralWindow2110.q := rfl

theorem before_first {M : ℕ} (hM : M < M0) : SixRung.GapAt M :=
  Anchor2008.through_3001q hM

#print axioms right_boundary
#print axioms before_first

end Erdos287.PrefixEndpoint
