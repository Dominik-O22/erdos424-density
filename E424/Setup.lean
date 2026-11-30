module

public import E424.Defs

@[expose] public section

/-!
# Section 2: the input, Lemmas 2-4

Everything here is proved; the logarithmic form of Lemma 3 is in `E424/Setup/L3log.lean`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 2.** Words map `A ∩ (14, ∞)` into `A`. -/
theorem L2 {x : ℕ} (hx : x ∈ A) (h14 : 14 < x) (w : List ℕ)
    (hw : ∀ a ∈ w, Inp.Letter a) : Inp.eval w x ∈ A := by
  rw [mem_A_iff] at *
  exact Inp.eval_gen hx h14 w hw

/-- **Input K** in the form used: in every `K + 1` consecutive exponents there is a *good* one. -/
theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (Inp.q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n ∧
      ∀ x ∈ A, 14 < x → Inp.q ^ n * x - c ∈ A :=
  Inp.inputK

/-- The elements of `A` in `(u, v]`. -/
noncomputable def AIoc (u v : ℝ) : Finset ℕ :=
  open Classical in (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (· ∈ A)

/-- **Lemma 3**, counting form. -/
theorem L3 : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card :=
  Inp.lower_density

/-- **Lemma 3**, positive proportion in `(αx/2, x]`. -/
theorem L3_top : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x / 2 ≤ (AIoc (α * x / 2) x).card := by
  classical
  obtain ⟨α, hα, hα1, x0, hx0, h⟩ := L3
  refine ⟨α, hα, hα1, x0, hx0, fun x hx => ?_⟩
  have hxp : 0 < x := by linarith
  have hsub : AIoc 0 x ⊆ Ioc 0 ⌊α * x / 2⌋₊ ∪ AIoc (α * x / 2) x := by
    intro n hn
    simp only [AIoc, mem_filter, mem_Ioc, Nat.floor_zero, mem_union] at hn ⊢
    by_cases hle : n ≤ ⌊α * x / 2⌋₊
    · exact Or.inl ⟨hn.1.1, hle⟩
    · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' : ((AIoc 0 x).card : ℝ) ≤ ⌊α * x / 2⌋₊ + (AIoc (α * x / 2) x).card := by exact_mod_cast hc
  have hfl : (⌊α * x / 2⌋₊ : ℝ) ≤ α * x / 2 := Nat.floor_le (by positivity)
  have := h x hx
  linarith

/-- **Lemma 4**, `A ⊂ U`. -/
theorem A_subset_U : A ⊆ U := by
  intro n hn
  rw [mem_A_iff] at hn
  induction hn with
  | two => exact ⟨by norm_num, by norm_num⟩
  | three => exact ⟨by norm_num, by norm_num⟩
  | @mul_sub_one a b _ _ hab iha ihb =>
      obtain ⟨ha1, ha⟩ := iha
      obtain ⟨hb1, hb⟩ := ihb
      have h2 : 2 ≤ a * b := by
        rcases Nat.lt_or_gt_of_ne hab with h | h <;> nlinarith
      refine ⟨by omega, fun h => ?_⟩
      have h3 : a * b % 3 = 2 := by omega
      rw [Nat.mul_mod] at h3
      have : a % 3 = 0 ∨ a % 3 = 2 := by omega
      have : b % 3 = 0 ∨ b % 3 = 2 := by omega
      rcases ‹a % 3 = 0 ∨ a % 3 = 2› with h | h <;> rcases ‹b % 3 = 0 ∨ b % 3 = 2› with h' | h' <;>
        simp [h, h'] at h3

/-- **Lemma 4**, `f (s y - 1) ≤ f y`. -/
theorem L4 {s y : ℕ} (hs : s ∈ A) (hy : y ∈ U) (hne : s ≠ y) : f (s * y - 1) ≤ f y := by
  refine ind_mono fun h => ⟨hy, fun hyA => h.2 (mul_sub_one_mem_A hs hyA hne)⟩

theorem f_eq_zero_of_not_U {n : ℕ} (h : n ∉ U) : f n = 0 := ind_false fun hB => h hB.1
theorem f_eq_zero_of_mem_A {n : ℕ} (h : n ∈ A) : f n = 0 := ind_false fun hB => hB.2 h

theorem two_mem : 2 ∈ A := (mem_A_iff 2).mpr .two
theorem three_mem : 3 ∈ A := (mem_A_iff 3).mpr .three
theorem nine_mem : 9 ∈ A := (mem_A_iff 9).mpr Inp.Gen.nine
theorem mem_84 : 84 ∈ A := mul_sub_one_mem_A (a := 5) (b := 17)
  ((mem_A_iff 5).mpr Inp.Gen.five) ((mem_A_iff 17).mpr Inp.Gen.seventeen)
  (by norm_num)

/-- For `s ≡ 2 mod 3` the map `y ↦ s y - 1` preserves membership in `U` both ways. -/
theorem mem_U_iff_of_mod {s y : ℕ} (hs : s % 3 = 2) (hy : 1 ≤ y) : s * y - 1 ∈ U ↔ y ∈ U := by
  have h : s * y % 3 = 2 * (y % 3) % 3 := by rw [Nat.mul_mod, hs]
  have h1 : 2 ≤ s := by omega
  have h2 : 2 ≤ s * y := by nlinarith
  simp only [U, Set.mem_ofPred_eq]
  omega

end E424
