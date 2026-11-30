import Mathlib

/-!
# Erdős 424: Hofstadter's set has natural density 2/3

Self-contained statement, Mathlib only.
-/

namespace Hofstadter

/-- The smallest set of natural numbers that contains 2 and 3 and contains `a * b - 1` for all distinct members `a`, `b`. -/
inductive Generated : ℕ → Prop
  | two : Generated 2
  | three : Generated 3
  | step {a b : ℕ} : Generated a → Generated b → a ≠ b → Generated (a * b - 1)

/-- The proportion of generated numbers below `n` tends to `2 / 3`. -/
theorem density_eq_two_thirds :
    Filter.Tendsto (fun n : ℕ => (Set.ncard {m : ℕ | m < n ∧ Generated m} : ℝ) / n) Filter.atTop (nhds (2 / 3)) := by
  sorry

end Hofstadter
