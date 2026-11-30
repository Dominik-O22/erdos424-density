module

public import E424.Tools.T10Aux

@[expose] public section

/-!
# Erdős 424: tool T10. Absolute existential constants; Mathlib only.

The proofs live in `E424/Tools/T10Aux.lean` (Mertens' estimates via Legendre and Chebyshev, then
Abel summation).
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **T10**, Mertens. -/
theorem T10_mertens : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u :=
  T10Aux.mertens_bound

/-- **T10**, product form. Follows from `T10_mertens`. -/
theorem T10_mertens_prod : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u ∧
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ C * Real.log u / Real.log v :=
  T10Aux.mertens_prod_bound

end E424
