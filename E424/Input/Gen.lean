import FormalConjectures.ErdosProblems.«424»

/-!
# Input, part 1: the generated set, and affine maps that preserve it

Independent of any other formalisation. `Gen` is the inductive form of `Erdos424.generatedSet`.
`IsMap Q c` says that `x ↦ Q x - c` maps `{x ∈ A | 14 < x}` into itself.
-/

set_option linter.style.header false

namespace E424.Inp

/-- Inductive form of membership in the generated set. -/
inductive Gen : ℕ → Prop
  | two : Gen 2
  | three : Gen 3
  | mul_sub_one {a b : ℕ} : Gen a → Gen b → a ≠ b → Gen (a * b - 1)

theorem sequenceSet_mono : Monotone Erdos424.sequenceSet :=
  monotone_nat_of_le_succ fun n x hx => by
    rw [Erdos424.sequenceSet]; exact Or.inl hx

theorem mem_iff (n : ℕ) : n ∈ Erdos424.generatedSet ↔ Gen n := by
  unfold Erdos424.generatedSet
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero =>
        simp only [Erdos424.sequenceSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        rcases hk with rfl | rfl
        · exact .two
        · exact .three
    | succ k ih =>
        rw [Erdos424.sequenceSet] at hk
        rcases hk with hk | ⟨a, b, ha, hb, hab, rfl⟩
        · exact ih n hk
        · exact .mul_sub_one (ih a ha) (ih b hb) hab
  · intro h
    induction h with
    | two => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
    | three => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
    | @mul_sub_one a b _ _ hab iha ihb =>
        obtain ⟨i, hi⟩ := iha
        obtain ⟨j, hj⟩ := ihb
        refine ⟨max i j + 1, ?_⟩
        rw [Erdos424.sequenceSet]
        exact Or.inr ⟨a, b, sequenceSet_mono (le_max_left i j) hi,
          sequenceSet_mono (le_max_right i j) hj, hab, rfl⟩

theorem Gen.five : Gen 5 := .mul_sub_one .two .three (by norm_num)
theorem Gen.nine : Gen 9 := .mul_sub_one .two .five (by norm_num)
theorem Gen.fourteen : Gen 14 := .mul_sub_one .three .five (by norm_num)
theorem Gen.seventeen : Gen 17 := .mul_sub_one .two .nine (by norm_num)

/-- The five multipliers. -/
def Letter (a : ℕ) : Prop := a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14

theorem Letter.gen {a : ℕ} (h : Letter a) : Gen a := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [.two, .three, .five, .nine, .fourteen]

theorem Letter.two_le {a : ℕ} (h : Letter a) : 2 ≤ a := by unfold Letter at h; omega
theorem Letter.le {a : ℕ} (h : Letter a) : a ≤ 14 := by unfold Letter at h; omega

/-- `x ↦ Q x - c` preserves the elements above 14. -/
def IsMap (Q c : ℕ) : Prop := c < Q ∧ ∀ x, Gen x → 14 < x → Gen (Q * x - c) ∧ 14 < Q * x - c

theorem IsMap.one : IsMap 1 0 := ⟨by norm_num, fun x hx h => by simpa using ⟨hx, h⟩⟩

/-- Compose with `y ↦ a y - 1`. -/
theorem IsMap.step {Q c a : ℕ} (h : IsMap Q c) (ha : Letter a) : IsMap (a * Q) (a * c + 1) := by
  have h2 := ha.two_le
  obtain ⟨hc, hx⟩ := h
  have hle : a * (c + 1) ≤ a * Q := Nat.mul_le_mul_left _ hc
  refine ⟨by nlinarith, fun x hxG h14 => ?_⟩
  obtain ⟨hg, hb⟩ := hx x hxG h14
  have heq : a * Q * x - (a * c + 1) = a * (Q * x - c) - 1 := by
    rw [Nat.mul_sub, mul_assoc, Nat.sub_sub]
  rw [heq]
  have : 2 * (Q * x - c) ≤ a * (Q * x - c) := Nat.mul_le_mul_right _ h2
  exact ⟨.mul_sub_one ha.gen hg (by have := ha.le; omega), by omega⟩

end E424.Inp
