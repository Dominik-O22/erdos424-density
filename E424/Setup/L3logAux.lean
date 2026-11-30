module

public import Mathlib

@[expose] public section

/-!
# Lemma 3, logarithmic form: discrete partial summation

For `c : ℕ → ℝ`, `cum c N = ∑_{k ∈ (0, N]} c k`.
* `abel`: partial summation of `∑_{n ∈ (m, K+1]} c n / n` against the counting function.
* `log_le_sum_inv`: `∑_{n ∈ (m, K]} 1/(n+1) ≥ log ((K+2)/(m+2))`, by telescoping `1/k ≥ log (1 + 1/k)`.
-/

set_option linter.style.header false

namespace E424

/-- Cumulative sum `∑_{k ∈ (0, N]} c k`. -/
noncomputable def cum (c : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.Ioc 0 N, c k

lemma cum_succ (c : ℕ → ℝ) (N : ℕ) : cum c (N + 1) = cum c N + c (N + 1) := by
  unfold cum
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]

/-- Partial summation for `∑_{n ∈ (m, K+1]} c n / n`, for `m ≤ K`. -/
lemma abel (c : ℕ → ℝ) (m : ℕ) (K : ℕ) (hK : m ≤ K) :
    ∑ n ∈ Finset.Ioc m (K + 1), c n / n
      = cum c (K + 1) / ((K : ℝ) + 1) - cum c m / ((m : ℝ) + 1)
        + ∑ n ∈ Finset.Ioc m K, cum c n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.sum_empty, cum_succ]
    push_cast
    ring
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top (hK.trans (Nat.le_succ K)), ih,
      Finset.sum_Ioc_succ_top hK, cum_succ c (K + 1)]
    push_cast
    field_simp
    ring

/-- Telescoping: `∑_{n ∈ (m, K]} 1/(n+1) ≥ log ((K+2)/(m+2))`, for `m ≤ K`. -/
lemma log_le_sum_inv (m : ℕ) (K : ℕ) (hK : m ≤ K) :
    Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) ≤ ∑ n ∈ Finset.Ioc m K, 1 / ((n : ℝ) + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.Ioc_self, Finset.sum_empty, div_self (by positivity), Real.log_one]
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top hK]
    have hK0 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hK1 : (0 : ℝ) < (K : ℝ) + 3 := by positivity
    have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : Real.log ((((K + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2))
        = Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) + Real.log (((K : ℝ) + 3) / ((K : ℝ) + 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hle : Real.log (((K : ℝ) + 3) / ((K : ℝ) + 2)) ≤ 1 / ((K : ℝ) + 2) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hK1 hK0)
      have e : ((K : ℝ) + 3) / ((K : ℝ) + 2) - 1 = 1 / ((K : ℝ) + 2) := by
        field_simp
        ring
      linarith
    have hterm : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) + 1) = 1 / ((K : ℝ) + 2) := by
      congr 1
      push_cast
      ring
    rw [hstep, hterm]
    linarith

end E424
