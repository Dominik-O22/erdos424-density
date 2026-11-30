import E424.Main

namespace Hofstadter

inductive Generated : ℕ → Prop
  | two : Generated 2
  | three : Generated 3
  | step {a b : ℕ} : Generated a → Generated b → a ≠ b → Generated (a * b - 1)

theorem generated_iff (n : ℕ) : Generated n ↔ n ∈ Erdos424.generatedSet := by
  rw [E424.Inp.mem_iff]
  constructor <;> intro h
  · induction h with
    | two => exact .two
    | three => exact .three
    | step _ _ hab iha ihb => exact .mul_sub_one iha ihb hab
  · induction h with
    | two => exact .two
    | three => exact .three
    | mul_sub_one _ _ hab iha ihb => exact .step iha ihb hab

theorem density_eq_two_thirds :
    Filter.Tendsto (fun n : ℕ => (Set.ncard {m : ℕ | m < n ∧ Generated m} : ℝ) / n) Filter.atTop (nhds (2 / 3)) := by
  have h := E424.hasDensity_two_thirds
  unfold Set.HasDensity at h
  refine h.congr fun n => ?_
  have h1 : ((E424.A ∩ Set.univ) ∩ Set.Iio n) = {m : ℕ | m < n ∧ Generated m} := by
    ext m
    simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio, Set.mem_setOf_eq, generated_iff]
    exact and_comm
  have h2 : (Set.univ ∩ Set.Iio n : Set ℕ).ncard = n := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  simp only [Set.partialDensity, h1, h2]

end Hofstadter
