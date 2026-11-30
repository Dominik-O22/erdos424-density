module

public import E424.Tools.T11

@[expose] public section

/-!
# Erdős 424: helpers for tool T4 (mean value of Dirichlet polynomials).
Elementary bounds on the triangle kernel over integers in `[N, 16 N]`, and the Schur test.
-/

set_option linter.style.header false
open Finset

namespace E424

lemma tri_neg_arg (Q u : ℝ) : tri Q (-u) = tri Q u := by
  unfold tri; rw [abs_neg]

lemma tri_nonneg' (Q u : ℝ) (hQ : 0 < Q) : 0 ≤ tri Q u := by
  unfold tri
  exact mul_nonneg hQ.le (le_max_left _ _)

lemma tri_le_self (Q u : ℝ) (hQ : 0 < Q) : tri Q u ≤ Q := by
  unfold tri
  refine mul_le_of_le_one_right hQ.le (max_le zero_le_one ?_)
  nlinarith [abs_nonneg u]

/-- Outside the window `Q |u| < 1` the triangle vanishes. -/
lemma tri_ne_zero_imp (Q u : ℝ) (hQ : 0 < Q) (h : tri Q u ≠ 0) : Q * |u| < 1 := by
  by_contra hc
  push_neg at hc
  apply h
  apply tri_eq_zero Q u hQ
  rw [inv_eq_one_div, div_le_iff₀ hQ]
  linarith

/-- Logarithm comparison: `(y - x) / y ≤ log y - log x` for `0 < x ≤ y`. -/
lemma log_sub_ge' (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : (y - x) / y ≤ Real.log y - Real.log x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at *
  have e : (y - x) / y = 1 - (y / x)⁻¹ := by
    field_simp
  rw [e]
  linarith

/-- `|log m - log n| ≥ |m - n| / (16 N)` on `[N, 16 N]`. -/
lemma abs_log_sub_ge (N m n : ℝ) (hN : 1 ≤ N) (hm : N ≤ m) (hn : N ≤ n)
    (hm' : m ≤ 16 * N) (hn' : n ≤ 16 * N) :
    |m - n| / (16 * N) ≤ |Real.log m - Real.log n| := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  rcases le_total m n with h | h
  · have h1 := log_sub_ge' m n hm0 h
    have h2 : (n - m) / (16 * N) ≤ (n - m) / n :=
      div_le_div_of_nonneg_left (by linarith) hn0 hn'
    have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 h
    rw [abs_sub_comm m n, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n - m),
      abs_of_nonpos (by linarith : Real.log m - Real.log n ≤ 0)]
    linarith
  · have h1 := log_sub_ge' n m hn0 h
    have h2 : (m - n) / (16 * N) ≤ (m - n) / m :=
      div_le_div_of_nonneg_left (by linarith) hm0 hm'
    have hl : Real.log n ≤ Real.log m := Real.log_le_log hn0 h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m - n),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log m - Real.log n)]
    linarith

/-- Row sums of the Dirichlet kernel: for `c ∈ [N, 16 N]` and `s ⊆ [N, 16 N]`,
`∑_{m ∈ s} tri Q (log m - log c) ≤ 32 N + 3 Q`. Only the `≈ 16 N / Q` integers near `c` contribute. -/
lemma row_sum_le (N Q : ℝ) (hN : 1 ≤ N) (hQ : 0 < Q) (s : Finset ℕ) (c : ℕ)
    (hs : ∀ m ∈ s, N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 16 * N) (hc : N ≤ (c : ℝ) ∧ (c : ℝ) ≤ 16 * N) :
    ∑ m ∈ s, tri Q (Real.log m - Real.log c) ≤ 32 * N + 3 * Q := by
  set R : ℕ := ⌈16 * N / Q⌉₊ with hR
  set W : Finset ℕ := Finset.Icc (c - R) (c + R) with hW
  have hpt : ∀ m ∈ s, tri Q (Real.log m - Real.log c) ≤ if m ∈ W then Q else 0 := by
    intro m hm
    split_ifs with hmW
    · exact tri_le_self Q _ hQ
    · rcases eq_or_ne (tri Q (Real.log m - Real.log c)) 0 with h0 | hne
      · exact h0.le
      exfalso
      have hlt := tri_ne_zero_imp Q _ hQ hne
      have hab := abs_log_sub_ge N m c hN (hs m hm).1 hc.1 (hs m hm).2 hc.2
      have e1 : Q * (|(m : ℝ) - c| / (16 * N)) ≤ Q * |Real.log m - Real.log c| :=
        mul_le_mul_of_nonneg_left hab hQ.le
      have e3 : Q * |(m : ℝ) - c| < 16 * N := by
        have h := lt_of_le_of_lt e1 hlt
        rw [mul_div_assoc', div_lt_one (by linarith)] at h
        linarith
      have e4 : |(m : ℝ) - c| < R := by
        have : |(m : ℝ) - c| < 16 * N / Q := (lt_div_iff₀ hQ).mpr (by linarith)
        exact lt_of_lt_of_le this (Nat.le_ceil _)
      rw [abs_sub_lt_iff] at e4
      apply hmW
      rw [hW, Finset.mem_Icc]
      have h5 : m < c + R := by exact_mod_cast (by linarith [e4.1] : (m : ℝ) < c + R)
      have h6 : c < m + R := by exact_mod_cast (by linarith [e4.2] : (c : ℝ) < m + R)
      omega
  have hcard : (W.card : ℝ) ≤ 2 * R + 1 := by
    have : W.card ≤ 2 * R + 1 := by rw [hW, Nat.card_Icc]; omega
    exact_mod_cast this
  have hRle : (R : ℝ) ≤ 16 * N / Q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∑ m ∈ s, tri Q (Real.log m - Real.log c)
      ≤ ∑ m ∈ s, (if m ∈ W then Q else 0) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ s ∩ W, Q := Finset.sum_ite_mem _ _ _
    _ ≤ ∑ m ∈ W, Q := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => hQ.le)
    _ = (W.card : ℝ) * Q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) * Q := mul_le_mul_of_nonneg_right hcard hQ.le
    _ ≤ (2 * (16 * N / Q + 1) + 1) * Q := mul_le_mul_of_nonneg_right (by linarith) hQ.le
    _ = 32 * N + 3 * Q := by field_simp; ring

/-- Schur test for a kernel with row and column sums at most `B`. -/
lemma schur_bound (s : Finset ℕ) (b : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (hK : ∀ m n, 0 ≤ K m n) (B : ℝ)
    (hrow : ∀ m ∈ s, ∑ n ∈ s, K m n ≤ B) (hcol : ∀ n ∈ s, ∑ m ∈ s, K m n ≤ B) :
    ∑ m ∈ s, ∑ n ∈ s, b m * b n * K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
  have h1 : ∑ m ∈ s, ∑ n ∈ s, b m * b n * K m n ≤
      ∑ m ∈ s, ∑ n ∈ s, (b m ^ 2 * K m n + b n ^ 2 * K m n) / 2 := by
    apply Finset.sum_le_sum; intro m _
    apply Finset.sum_le_sum; intro n _
    nlinarith [mul_nonneg (sq_nonneg (b m - b n)) (hK m n)]
  have h2 : ∑ m ∈ s, ∑ n ∈ s, (b m ^ 2 * K m n + b n ^ 2 * K m n) / 2 =
      (∑ m ∈ s, b m ^ 2 * ∑ n ∈ s, K m n + ∑ n ∈ s, b n ^ 2 * ∑ m ∈ s, K m n) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun m n => b n ^ 2 * K m n)]
  have h3 : ∑ m ∈ s, b m ^ 2 * ∑ n ∈ s, K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    exact mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _) |>.trans_eq (by ring)
  have h4 : ∑ n ∈ s, b n ^ 2 * ∑ m ∈ s, K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    exact mul_le_mul_of_nonneg_left (hcol n hn) (sq_nonneg _) |>.trans_eq (by ring)
  linarith

end E424
