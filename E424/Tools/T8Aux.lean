module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: helpers for tool T8 (second derivative test).
-/

set_option linter.style.header false

namespace E424

open Real

/-- `∫_c^d dt/(t²+λ)` is at most `π/√λ` in absolute value, for any `c, d`. -/
theorem abs_intervalIntegral_inv_sq_add_le (c d lam : ℝ) (hlam : 0 < lam) :
    |∫ t in c..d, 1 / (t ^ 2 + lam)| ≤ π / √lam := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hs2 : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  set s := √lam with hs_def
  let F : ℝ → ℝ := fun t => arctan (t / s) / s
  have hF : ∀ t ∈ Set.uIcc c d, HasDerivAt F (1 / (t ^ 2 + lam)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t / s) (1 / s) t := (hasDerivAt_id t).div_const s
    have h2 := (h1.arctan).div_const s
    refine h2.congr_deriv ?_
    have hD : t ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg t] : (0:ℝ) < t ^ 2 + lam).ne'
    rw [div_pow]
    field_simp
    rw [hs2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have hb : |arctan (d / s) - arctan (c / s)| ≤ π := by
      have := arctan_lt_pi_div_two (d / s)
      have := neg_pi_div_two_lt_arctan (d / s)
      have := arctan_lt_pi_div_two (c / s)
      have := neg_pi_div_two_lt_arctan (c / s)
      rw [abs_le]; constructor <;> linarith
    show |arctan (d / s) / s - arctan (c / s) / s| ≤ π / s
    rw [← sub_div, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hb hs.le
  · exact (Continuous.div continuous_const (by fun_prop)
      (fun t => (by nlinarith [sq_nonneg t] : (0:ℝ) < t ^ 2 + lam).ne')).intervalIntegrable _ _

/-- Change of variables for the kernel `1/(g(x)²+λ) · g'(x)`: its integral is `∫ dt/(t²+λ)` over
`g(a)..g(b)`, hence at most `π/√λ` in absolute value. -/
theorem abs_intervalIntegral_kernel_le (a b lam : ℝ) (hlam : 0 < lam) (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b)) :
    |∫ x in a..b, 1 / (g x ^ 2 + lam) * g' x| ≤ π / √lam := by
  have hc : Continuous fun t : ℝ => 1 / (t ^ 2 + lam) :=
    continuous_const.div (by fun_prop) fun t => (by nlinarith [sq_nonneg t] : (0 : ℝ) < t ^ 2 + lam).ne'
  have := intervalIntegral.integral_comp_mul_deriv hg hg' hc
  simp only [Function.comp_apply] at this
  rw [this]
  exact abs_intervalIntegral_inv_sq_add_le _ _ lam hlam

/-- Derivative of `t ↦ t/(t²+λ)`. -/
theorem hasDerivAt_q (lam t : ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => t / (t ^ 2 + lam)) ((lam - t ^ 2) / (t ^ 2 + lam) ^ 2) t := by
  have hD : t ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg t] : (0 : ℝ) < t ^ 2 + lam).ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + lam) (2 * t) t :=
    ((hasDerivAt_pow 2 t).add_const lam).congr_deriv (by ring)
  refine ((hasDerivAt_id t).div h1 hD).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `|t/(t²+λ)| ≤ 1/(2√λ)` (AM-GM). -/
theorem abs_q_le (lam t : ℝ) (hlam : 0 < lam) :
    |t / (t ^ 2 + lam)| ≤ 1 / (2 * √lam) := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hs2 : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hD : 0 < t ^ 2 + lam := by nlinarith [sq_nonneg t]
  rw [abs_div, abs_of_pos hD, div_le_div_iff₀ hD (by positivity)]
  nlinarith [sq_nonneg (|t| - √lam), sq_abs t]

/-- `|(λ - t²)/(t²+λ)²| ≤ 1/(t²+λ)`. -/
theorem abs_q'_le (lam t : ℝ) (hlam : 0 < lam) :
    |(lam - t ^ 2) / (t ^ 2 + lam) ^ 2| ≤ 1 / (t ^ 2 + lam) := by
  have hD : 0 < t ^ 2 + lam := by nlinarith [sq_nonneg t]
  rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_div_iff₀ (pow_pos hD 2) hD]
  have h2 : |lam - t ^ 2| ≤ t ^ 2 + lam := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  nlinarith [abs_nonneg (lam - t ^ 2)]

end E424
