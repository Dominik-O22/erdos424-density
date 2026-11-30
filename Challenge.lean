module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Real.Basic

public section

/-!
# Hofstadter's set has natural density 2/3

Let `A` be the smallest set of natural numbers that contains 2 and 3 and contains `a * b - 1` for all distinct members `a` and `b`
(Erdős problem 424, attributed by Erdős to Hofstadter; OEIS A005244). Korsky (arXiv:2608.07910) proved that `A` has positive lower
density. The statement below says that the proportion of members of `A` below `n` converges, and that its limit is `2 / 3`.
No member of `A` is congruent to 1 modulo 3, so `2 / 3` is the largest possible value.
-/

namespace Hofstadter

/-- `Generated n` says that `n` lies in the smallest set of natural numbers that contains 2 and 3 and contains `a * b - 1` whenever it
contains `a` and `b` and `a ≠ b`. (Members are at least 2, so `a * b - 1` is ordinary subtraction.) -/
inductive Generated : ℕ → Prop
  | two : Generated 2
  | three : Generated 3
  | step {a b : ℕ} : Generated a → Generated b → a ≠ b → Generated (a * b - 1)

/-- The proportion of generated numbers among the natural numbers below `n` tends to `2 / 3` as `n` tends to infinity. -/
theorem density_eq_two_thirds :
    Filter.Tendsto (fun n : ℕ => (Set.ncard {m : ℕ | m < n ∧ Generated m} : ℝ) / n) Filter.atTop
      (nhds (2 / 3)) := by
  sorry

end Hofstadter
