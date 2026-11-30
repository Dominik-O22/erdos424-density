module

public import E424.Main

public section

/-!
# Proof of `Challenge.lean`
-/

namespace Hofstadter

/-- `Generated n` says that `n` lies in the smallest set of natural numbers that contains 2 and 3 and contains `a * b - 1` whenever it
contains `a` and `b` and `a ≠ b`. (Members are at least 2, so `a * b - 1` is ordinary subtraction.) -/
inductive Generated : ℕ → Prop
  | two : Generated 2
  | three : Generated 3
  | step {a b : ℕ} : Generated a → Generated b → a ≠ b → Generated (a * b - 1)

theorem generated_iff (n : ℕ) : E424.Inp.Gen n ↔ Generated n := by
  constructor <;> intro h
  · induction h with
    | two => exact .two
    | three => exact .three
    | mul_sub_one _ _ hab iha ihb => exact .step iha ihb hab
  · induction h with
    | two => exact .two
    | three => exact .three
    | step _ _ hab iha ihb => exact .mul_sub_one iha ihb hab

/-- The proportion of generated numbers among the natural numbers below `n` tends to `2 / 3` as `n` tends to infinity. -/
theorem density_eq_two_thirds :
    Filter.Tendsto (fun n : ℕ => (Set.ncard {m : ℕ | m < n ∧ Generated m} : ℝ) / n) Filter.atTop
      (nhds (2 / 3)) := by
  simpa only [generated_iff] using E424.hasDensity_two_thirds

end Hofstadter
