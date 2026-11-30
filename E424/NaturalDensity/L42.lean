module

public import E424.NaturalDensity.L41

@[expose] public section

/-!
# Section 10: Lemma 42 (proved from Lemma 41)
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `#(B ∩ (X, 2X])`. -/
noncomputable def bcount (X : ℝ) : ℝ := ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n

/-- **Lemma 42.** -/
theorem L42 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ X : ℝ, 2 ≤ X →
    (∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ X ^ (0.1 : ℝ)) →
    bcount X * ms T ≤ (∑ s ∈ T, bcount (X / s)) + C * Real.sqrt J * X + ms T := by
  obtain ⟨C, hC, h41⟩ := L41
  refine ⟨Real.sqrt (2 * C), by positivity, fun J T hT X hX hmem => ?_⟩
  have hX0 : 0 < X := by linarith
  set I := Ioc ⌊X⌋₊ ⌊2 * X⌋₊ with hI
  have hmemI : ∀ n ∈ I, X < n ∧ (n : ℝ) ≤ 2 * X := fun n hn => by
    rw [hI, mem_Ioc, Nat.floor_lt hX0.le, Nat.le_floor_iff (by positivity)] at hn; exact hn
  have hcardI : (I.card : ℝ) ≤ 2 * X := by
    have : I.card ≤ ⌊2 * X⌋₊ := by rw [hI, Nat.card_Ioc]; omega
    calc (I.card : ℝ) ≤ ⌊2 * X⌋₊ := by exact_mod_cast this
      _ ≤ 2 * X := Nat.floor_le (by positivity)
  -- shift by one
  have hshift : bcount X - 1 ≤ ∑ n ∈ I, f (n - 1) := by
    unfold bcount
    have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    have hre : ∑ n ∈ I, f (n - 1) = ∑ n ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊, f n := by
      refine sum_bij' (fun n _ => n - 1) (fun n _ => n + 1) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [hI, mem_Ioc, mem_Ico] <;> intros <;> first | omega | trivial
    rw [hre]
    have h1 : ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n ≤ (∑ n ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊, f n) + f ⌊2 * X⌋₊ := by
      have hsub : Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ insert ⌊2 * X⌋₊ (Ico ⌊X⌋₊ ⌊2 * X⌋₊) := by
        intro n hn
        simp only [mem_Ioc, mem_insert, mem_Ico] at hn ⊢
        omega
      refine (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => f_nonneg n).trans ?_
      rw [sum_insert (by simp)]
      linarith
    linarith [f_le_one ⌊2 * X⌋₊]
  -- divisor side
  have hdiv : ∑ n ∈ I, f (n - 1) * rc T n ≤ ∑ s ∈ T, bcount (X / s) := by
    have h1 : ∑ n ∈ I, f (n - 1) * rc T n = ∑ s ∈ T, ∑ n ∈ I with s ∣ n, f (n - 1) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [rc_eq_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [h1]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hsA, hs3, hsX⟩ := hmem s hs
    have hs1 : 1 ≤ s := by omega
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    unfold bcount
    have h2 : ∑ n ∈ I with s ∣ n, f (n - 1) =
        ∑ y ∈ Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊, f (s * y - 1) := by
      symm
      refine sum_bij' (fun y _ => s * y) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity),
          div_lt_iff₀ hs0, mul_div_assoc', le_div_iff₀ hs0] at hy
        rw [mem_filter, hI, mem_Ioc, Nat.floor_lt hX0.le, Nat.le_floor_iff (by positivity)]
        push_cast
        exact ⟨⟨by linarith, by linarith⟩, dvd_mul_right s y⟩
      · intro n hn
        obtain ⟨hn, y, rfl⟩ := mem_filter.mp hn
        have := hmemI _ hn
        rw [Nat.mul_div_cancel_left y hs1, mem_Ioc, Nat.floor_lt (by positivity),
          Nat.le_floor_iff (by positivity), div_lt_iff₀ hs0, mul_div_assoc', le_div_iff₀ hs0]
        push_cast at this
        exact ⟨by linarith, by linarith⟩
      · intro y _; exact Nat.mul_div_cancel_left y hs1
      · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
      · intro y _; rfl
    rw [h2]
    refine sum_le_sum fun y hy => ?_
    rw [mem_Ioc, Nat.floor_lt (by positivity), div_lt_iff₀ hs0] at hy
    by_cases hyU : y ∈ U
    · refine L4 hsA hyU fun hsy => ?_
      have h3 : (s : ℝ) * s ≤ X := by
        calc (s : ℝ) * s ≤ X ^ (0.1 : ℝ) * X ^ (0.1 : ℝ) := by gcongr
          _ = X ^ (0.2 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
          _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = X := Real.rpow_one X
      rw [← hsy] at hy
      linarith [hy.1]
    · rw [f_eq_zero_of_not_U hyU]
      refine (f_eq_zero_of_not_U fun hU => hyU ?_).le
      have hy1 : 1 ≤ y := by
        by_contra h0
        have : y = 0 := by omega
        rw [this] at hy
        have := hy.1
        simp at this
        linarith
      exact (mem_U_iff_of_mod hs3 hy1).mp hU
  -- Cauchy-Schwarz
  have hcs : ∑ n ∈ I, |rc T n - ms T| ≤ Real.sqrt (2 * C) * Real.sqrt J * X := by
    have h1 := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) fun n => |rc T n - ms T|
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
    have h2 := h41 J T hT X (by linarith) fun s hs => (hmem s hs).2.2
    have h3 : (∑ n ∈ I, |rc T n - ms T|) ^ 2 ≤ (Real.sqrt (2 * C) * Real.sqrt J * X) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc _ ≤ (I.card : ℝ) * ∑ n ∈ I, (rc T n - ms T) ^ 2 := h1
        _ ≤ 2 * X * (C * J * X) := by
            refine mul_le_mul hcardI h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    exact le_of_sq_le_sq h3 (by positivity)
  have hsplit : (∑ n ∈ I, f (n - 1)) * ms T ≤
      ∑ n ∈ I, f (n - 1) * rc T n + ∑ n ∈ I, |rc T n - ms T| := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    have h1 := neg_abs_le (rc T n - ms T)
    have h2 := f_nonneg (n - 1)
    have h3 := f_le_one (n - 1)
    have h4 := abs_nonneg (rc T n - ms T)
    nlinarith
  have hms := ms_nonneg T
  nlinarith

end E424
