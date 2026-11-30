module

public import E424.NaturalDensity.L42
public import E424.Tools.T3

@[expose] public section

/-!
# Section 10: Lemma 43

Exchange the sums. For a fixed `n` in the window `(X/z^200, 2X/z]`, the `s ∈ S` with `n ∈ (X/s, 2X/s]`
are the `s` with `X/n < s ≤ 2X/n`. If `2X/n < z` there are none, since every `s ∈ S` exceeds `z`.
Otherwise they are `z`-rough numbers in an interval of length `2X/n ≥ z`, and T3 counts them by
`2X/(n log z)`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 43.** -/
theorem L43 : ∃ C > 0, ∀ z : ℝ, 4 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ X : ℝ, 1 ≤ X →
    ∑ s ∈ S, bcount (X / s) ≤ C * X / Real.log z * (Win.mk (X / z ^ 200) (2 * X / z)).sum f := by
  obtain ⟨C, hC, hT3⟩ := T3_rough_interval
  refine ⟨2 * C, by positivity, fun z hz S hS X hX => ?_⟩
  have hz0 : 0 < z := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hlog : 0 < Real.log z := Real.log_pos (by linarith)
  set V := Ioc ⌊X / z ^ 200⌋₊ ⌊2 * X / z⌋₊ with hV
  have hW : (Win.mk (X / z ^ 200) (2 * X / z)).sum f = ∑ n ∈ V, f n / n := rfl
  -- the `s`-term, as a sum over the window `V`
  have hsV : ∀ s ∈ S, bcount (X / s) =
      ∑ n ∈ V, if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0 := by
    intro s hs
    obtain ⟨hzs, hsz, -⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by linarith
    have hsub : Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊ ⊆ V := by
      intro n hn
      rw [mem_Ioc] at hn ⊢
      have h1 : X / z ^ 200 ≤ X / s := div_le_div_of_nonneg_left hX0 hs0 hsz
      have h2 : 2 * (X / s) ≤ 2 * X / z := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by linarith) hz0 hzs.le
      exact ⟨lt_of_le_of_lt (Nat.floor_mono h1) hn.1, hn.2.trans (Nat.floor_mono h2)⟩
    have hfilt : V.filter (fun n : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) =
        Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊ := by
      ext n
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨(Nat.floor_lt (div_nonneg hX0 hs0.le)).2 h1,
          (Nat.le_floor_iff (by have := div_nonneg hX0 hs0.le; linarith)).2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsub (mem_Ioc.2 ⟨h1, h2⟩), (Nat.floor_lt (div_nonneg hX0 hs0.le)).1 h1,
          (Nat.le_floor_iff (by have := div_nonneg hX0 hs0.le; linarith)).1 h2⟩
    unfold bcount
    rw [← sum_filter, hfilt]
  -- for a fixed `n` in the window, at most `2C X/(n log z)` divisors `s ∈ S`
  have key : ∀ n ∈ V, ((S.filter fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)).card : ℝ) ≤
      2 * C * X / n / Real.log z := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hiff : ∀ s : ℕ, 0 < (s : ℝ) →
        ((X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) ↔ (X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n))) := by
      intro s hs
      rw [div_lt_iff₀ hs, div_lt_iff₀ hn0, ← mul_div_assoc, le_div_iff₀ hs, ← mul_div_assoc,
        le_div_iff₀ hn0, mul_comm (n : ℝ) s]
    have hfilt : S.filter (fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) =
        S.filter (fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) :=
      filter_congr fun s hs => hiff s (by linarith [(hS s hs).1])
    rw [hfilt]
    rcases lt_or_ge (2 * (X / n)) z with hlt | hge
    · have hempty : S.filter (fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) = ∅ :=
        filter_eq_empty_iff.2 fun s hs hP => by linarith [(hS s hs).1, hP.2]
      rw [hempty, card_empty, Nat.cast_zero]
      have : 0 ≤ X / (n : ℝ) := div_nonneg hX0 hn0.le
      positivity
    · have hcard := hT3 z (2 * (X / n)) (X / n) (by linarith) hge (div_nonneg hX0 hn0.le)
        (S.filter fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) fun s hs => by
          have hsS := (mem_filter.1 hs).1
          have hP := (mem_filter.1 hs).2
          exact ⟨hP.1, by linarith [hP.2], (hS s hsS).2.2⟩
      calc _ ≤ _ := hcard
        _ = _ := by ring
  calc ∑ s ∈ S, bcount (X / s)
      = ∑ s ∈ S, ∑ n ∈ V, (if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0) :=
        sum_congr rfl hsV
    _ = ∑ n ∈ V, ∑ s ∈ S, (if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0) :=
        sum_comm
    _ = ∑ n ∈ V, f n * ((S.filter fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)).card : ℝ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ V, f n * (2 * C * X / n / Real.log z) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (key n hn) (f_nonneg n)
    _ = 2 * C * X / Real.log z * (Win.mk (X / z ^ 200) (2 * X / z)).sum f := by
        rw [hW, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        ring

end E424
