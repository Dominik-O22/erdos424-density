module

public import E424.Setup

@[expose] public section

/-!
# Section 7 of the outline: Basic
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

theorem gw_nonneg (x : ℝ) : 0 ≤ gw x := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.monotone (show Real.logb 2 x - 1 ≤ Real.logb 2 x by linarith)
    linarith
  · exact le_rfl

theorem gw_le_one (x : ℝ) : gw x ≤ 1 := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.le_one (Real.logb 2 x)
    have := Real.smoothTransition.nonneg (Real.logb 2 x - 1)
    linarith
  · exact zero_le_one

theorem gw_eq_zero {x : ℝ} (h : x ≤ 1 ∨ 4 ≤ x) : gw x = 0 := by
  unfold gw; split_ifs with hx
  · rcases h with h | h
    · have : Real.logb 2 x ≤ 0 := Real.logb_nonpos (by norm_num) hx.le h
      rw [Real.smoothTransition.zero_of_nonpos this,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    · have : 2 ≤ Real.logb 2 x := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hx]; norm_num; exact h
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rfl

/-- `gw` is smooth: it vanishes on `(-∞, 1]`, and on `(0, ∞)` it is a difference of smooth
transitions of `logb 2 x`, which is smooth away from `0`. -/
theorem gw_contDiff : ContDiff ℝ 3 gw := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 1 with hx | hx
  · have hev : gw =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact gw_eq_zero (Or.inl (le_of_lt hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : 0 < x := by linarith
    have hev : gw =ᶠ[nhds x] fun y => Real.smoothTransition (Real.logb 2 y)
        - Real.smoothTransition (Real.logb 2 y - 1) := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      unfold gw
      rw [if_pos (Set.mem_Ioi.1 hy)]
    have hlog : ContDiffAt ℝ 3 (fun y : ℝ => Real.logb 2 y) x := by
      have : (fun y : ℝ => Real.logb 2 y) = fun y => Real.log y / Real.log 2 := rfl
      rw [this]
      exact ((Real.contDiffAt_log.2 hx0.ne').div_const _)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (Real.smoothTransition.contDiffAt.comp x hlog).sub
      (Real.smoothTransition.contDiffAt.comp x (hlog.sub contDiffAt_const))

/-- The partition of unity: for `x > 0`, `∑_{k<n} gw(x/2^k) = 1` as soon as `4 ≤ x ≤ 2^n`. -/
theorem gw_sum (x : ℝ) (n : ℕ) (hx : 4 ≤ x) (hn : x ≤ 2 ^ n) : ∑ k ∈ range n, gw (x / 2 ^ k) = 1 := by
  have hx0 : 0 < x := by linarith
  have hL : 2 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]; norm_num; exact hx
  have hLn : Real.logb 2 x ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx0, Real.rpow_natCast]; exact hn
  have hterm : ∀ k ∈ range n, gw (x / 2 ^ k) =
      Real.smoothTransition (Real.logb 2 x - k) - Real.smoothTransition (Real.logb 2 x - (k + 1 : ℕ)) := by
    intro k _
    have : Real.logb 2 (x / 2 ^ k) = Real.logb 2 x - k := by
      rw [Real.logb_div hx0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    rw [gw, if_pos (by positivity), this]
    push_cast
    rw [sub_sub]
  rw [sum_congr rfl hterm, sum_range_sub' (fun k : ℕ => Real.smoothTransition (Real.logb 2 x - k))]
  rw [Nat.cast_zero, sub_zero, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem nit_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) : nit (m * n) t = nit m t * nit n t := by
  unfold nit
  rw [← Complex.exp_add]
  congr 1
  have h1 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul, Real.log_mul h1 h2]
  push_cast; ring

theorem norm_nit (n : ℕ) (t : ℝ) : ‖nit n t‖ = 1 := by
  unfold nit
  have : (-(t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_nit (n : ℕ) : Continuous (nit n) := by
  unfold nit
  fun_prop

theorem continuous_Fp (N : ℝ) : Continuous (Fp N) := by
  unfold Fp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)

theorem continuous_Err (S : Finset ℕ) (N : ℝ) : Continuous (Err S N) := by
  unfold Err
  refine (continuous_Fp N).sub (continuous_const.mul (continuous_finsetSum _ fun s _ => ?_))
  exact (continuous_const.mul (continuous_nit s)).mul (continuous_Fp _)

theorem continuous_Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) : Continuous (Pv lo S v) := by
  unfold Pv
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_nit s)

theorem isOpen_Ubad (lo : ℝ) (S : Finset ℕ) : IsOpen (Ubad lo S) := by
  have : Ubad lo S = ⋃ v, {t | (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖} := by
    ext t; simp [Ubad]
  rw [this]
  exact isOpen_iUnion fun v => isOpen_lt continuous_const (continuous_Pv lo S v).norm

end E424
