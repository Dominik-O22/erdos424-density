module

public import E424.RoughElements.L6

@[expose] public section

/-!
# Section 3 of the outline: L7
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `s(x) = 84 (6^k x - o(x mod P)) - 1`. -/
def sfun (P k : ℕ) (o : ℕ → ℕ) (x : ℕ) : ℕ := 84 * (6 ^ k * x - o (x % P)) - 1

/-- **Lemma 7**, size. -/
theorem sfun_bounds {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) {x : ℕ} (hx : 1 ≤ x) :
    84 * (6 ^ k * (x - 1)) ≤ sfun P k o x ∧ sfun P k o x < 84 * (6 ^ k * x) := by
  have h := ho (x % P)
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have h1 : 6 ^ k * (y + 1) = 6 ^ k * y + 6 ^ k := by ring
  unfold sfun
  rw [Nat.add_sub_cancel, h1]
  omega

/-- **Lemma 7**, injectivity. -/
theorem sfun_injOn {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) :
    Set.InjOn (sfun P k o) (Set.Ici 1) := by
  have key : ∀ x y : ℕ, 1 ≤ x → x < y → sfun P k o x < sfun P k o y := by
    intro x y hx hxy
    have h1 := (sfun_bounds (P := P) ho hx).2
    have h2 := (sfun_bounds (P := P) ho (hx.trans hxy.le)).1
    have h3 : 6 ^ k * x ≤ 6 ^ k * (y - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x y hx h).ne
  · exact h
  · exact absurd hxy (key y x hy h).ne'

/-- **Lemma 7.** -/
theorem L7 (P : ℕ) (hP : P.Coprime 6) (hP0 : 0 < P) : ∃ k ≥ 2, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ o : ℕ → ℕ, (∀ i, o i < 6 ^ k) ∧ (∀ x ∈ A, 14 < x → sfun P k o x ∈ A) ∧
      ∀ x, 1 ≤ x → sfun P k o x % 54 = ρ ∧ 84 * P ∣ sfun P k o x + 1 := by
  obtain ⟨k, hk, h⟩ := L6 P hP hP0
  refine ⟨k, hk, fun ρ hρ => ?_⟩
  obtain ⟨o, ho, hA, hmod⟩ := h (if ρ = 53 then 0 else 8) (by split_ifs <;> simp)
  have hbig : ∀ x, 1 ≤ x → 1 ≤ 6 ^ k * x - o (x % P) := fun x hx => by
    have := ho (x % P)
    have : 6 ^ k * 1 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ hx
    omega
  refine ⟨o, ho, fun x hx h14 => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · refine mul_sub_one_mem_A mem_84 (hA x hx h14) ?_
    have h1 := ho (x % P)
    have h2 : 6 ^ 2 ≤ 6 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : 6 ^ k * 15 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h9 := (hmod x hx).2
    have h1 := hbig x hx
    unfold sfun
    rcases hρ with rfl | rfl
    · simp only [if_true] at h9; omega
    · simp only [show (23 : ℕ) ≠ 53 by norm_num, if_false] at h9; omega
  · have h1 := hbig x hx
    have : sfun P k o x + 1 = 84 * (6 ^ k * x - o (x % P)) := by unfold sfun; omega
    rw [this]
    exact Nat.mul_dvd_mul_left 84 (hmod x hx).1

end E424
