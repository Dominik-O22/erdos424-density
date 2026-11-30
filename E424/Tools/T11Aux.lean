module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: helpers for tool T11 (Fourier transform of the triangle kernel).
Derivative and piecewise-integration facts for `tri`, used by `T11_fourier_tri`.
-/

set_option linter.style.header false
open Complex MeasureTheory

namespace E424


/-- Antiderivative of `(p + q x) e^{cx}` for `c ≠ 0`. -/
lemma hasDerivAt_linExp (p q c : ℂ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (p + q * y) * exp (c * y) / c - q * exp (c * y) / c ^ 2)
      ((p + q * x) * exp (c * x)) x := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have he : HasDerivAt (fun y : ℝ => exp (c * y)) (exp (c * x) * (c * 1)) x :=
    (hy.const_mul c).cexp
  have h1 := (((hy.const_mul q).const_add p).mul he).div_const c
  have h2 := (he.const_mul q).div_const (c ^ 2)
  refine HasDerivAt.congr_deriv (h1.sub h2) ?_
  field_simp
  ring

lemma tri_eq_neg (Q x : ℝ) (hQ : 0 < Q) (hx : x ≤ 0) (hxa : -Q⁻¹ ≤ x) :
    tri Q x = Q + Q ^ 2 * x := by
  have hQx : -1 ≤ Q * x := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_neg, mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonpos hx, max_eq_right (by nlinarith)]
  ring

lemma tri_eq_pos (Q x : ℝ) (hQ : 0 < Q) (hx : 0 ≤ x) (hxa : x ≤ Q⁻¹) :
    tri Q x = Q - Q ^ 2 * x := by
  have hQx : Q * x ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonneg hx, max_eq_right (by nlinarith)]
  ring

lemma tri_eq_zero (Q x : ℝ) (hQ : 0 < Q) (hx : Q⁻¹ ≤ |x|) : tri Q x = 0 := by
  have : Q * |x| ≥ 1 := by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [max_eq_left (by linarith), mul_zero]



/-- Integral over `ℝ` of a function vanishing off `[-Q⁻¹, Q⁻¹]`, split at `0`. -/
lemma integral_split_tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ℝ) (hQ : 0 < Q)
    (g : ℝ → E) (hg : Continuous g) (hz : ∀ x, Q⁻¹ ≤ |x| → g x = 0) :
    ∫ x, g x = (∫ x in (-Q⁻¹)..0, g x) + ∫ x in (0)..Q⁻¹, g x := by
  have hpos : 0 ≤ Q⁻¹ := by positivity
  have hle : -Q⁻¹ ≤ Q⁻¹ := by linarith
  have h1 : ∫ x, g x = ∫ x in Set.Icc (-Q⁻¹) Q⁻¹, g x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    apply hz
    rcases le_or_gt (-Q⁻¹) x with h | h
    · have : Q⁻¹ < x := by
        by_contra h'
        exact hx ⟨h, not_lt.mp h'⟩
      exact le_abs.mpr (Or.inl this.le)
    · exact le_abs.mpr (Or.inr (by linarith))
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

lemma integral_poly (p q a b : ℝ) :
    ∫ x in a..b, (p + q * x) = (p * b + q * b ^ 2 / 2) - (p * a + q * a ^ 2 / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => p * x + q * x ^ 2 / 2)
    (fun x _ => by
      have h := (((hasDerivAt_id x).const_mul p).add
        ((((hasDerivAt_pow 2 x)).const_mul q).div_const 2))
      refine HasDerivAt.congr_deriv h ?_
      ring)
    (by apply Continuous.intervalIntegrable; fun_prop)]

lemma tri_continuous (Q : ℝ) : Continuous (tri Q) := by
  unfold tri
  fun_prop


/-- Algebra closing the `t ≠ 0` case of the triangle transform: the four exponential
terms collapse to `Q² (e^{ca} + e^{-ca} - 2) / c²`, which is the squared sinc. -/
lemma tri_fourier_alg (Q t : ℝ) (hQ : 0 < Q) (ht : t ≠ 0) (c : ℂ) (hc : c = -(t : ℂ) * I) :
    (((Q : ℂ) + (Q : ℂ) ^ 2 * (0 : ℝ)) * exp (c * (0 : ℝ)) / c - (Q : ℂ) ^ 2 * exp (c * (0 : ℝ)) / c ^ 2)
      - (((Q : ℂ) + (Q : ℂ) ^ 2 * (-Q⁻¹ : ℝ)) * exp (c * (-Q⁻¹ : ℝ)) / c - (Q : ℂ) ^ 2 * exp (c * (-Q⁻¹ : ℝ)) / c ^ 2)
      + (((Q : ℂ) + (-(Q : ℂ) ^ 2) * (Q⁻¹ : ℝ)) * exp (c * (Q⁻¹ : ℝ)) / c - (-(Q : ℂ) ^ 2) * exp (c * (Q⁻¹ : ℝ)) / c ^ 2)
      - (((Q : ℂ) + (-(Q : ℂ) ^ 2) * (0 : ℝ)) * exp (c * (0 : ℝ)) / c - (-(Q : ℂ) ^ 2) * exp (c * (0 : ℝ)) / c ^ 2)
      = ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hcne : c ≠ 0 := by rw [hc]; simp [ht0]
  have hc2 : c ^ 2 = -(t : ℂ) ^ 2 := by
    rw [hc]; linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  have hsum : exp (c * (-Q⁻¹ : ℝ)) + exp (c * (Q⁻¹ : ℝ))
      = 2 * (1 - 2 * Complex.sin ((t : ℂ) / (2 * Q)) ^ 2) := by
    have e1 : exp (c * ((-Q⁻¹ : ℝ) : ℂ)) = exp ((t : ℂ) / Q * I) := by
      congr 1; rw [hc]; push_cast; ring
    have e2 : exp (c * ((Q⁻¹ : ℝ) : ℂ)) = exp (-((t : ℂ) / Q) * I) := by
      congr 1; rw [hc]; push_cast; ring
    have hx : (t : ℂ) / Q = 2 * ((t : ℂ) / (2 * Q)) := by field_simp
    rw [e1, e2, ← Complex.two_cos, hx, Complex.cos_two_mul, Complex.sin_sq]
    ring
  have hy : t / (2 * Q) ≠ 0 := div_ne_zero ht (by positivity)
  rw [Real.sinc_of_ne_zero hy]
  push_cast at hsum ⊢
  generalize exp (c * (Q : ℂ)⁻¹) = u at *
  generalize exp (c * -(Q : ℂ)⁻¹) = v at *
  generalize Complex.sin ((t : ℂ) / (2 * Q)) = S at *
  have hv : v = 2 * (1 - 2 * S ^ 2) - u := by linear_combination hsum
  subst hv
  have hQi : (Q : ℂ) + -(Q : ℂ) ^ 2 * (Q : ℂ)⁻¹ = 0 := by field_simp; ring
  simp only [mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one, hQi, zero_div]
  rw [hc2]
  field_simp
  ring

/-- `sinc² y ≤ 2 / (1 + y²)`, the integrable majorant of `sinc²`. -/
lemma sinc_sq_le (y : ℝ) : Real.sinc y ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
  by_cases hy : |y| ≤ 1
  · have h1 : Real.sinc y ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one y
      nlinarith [abs_nonneg (Real.sinc y), sq_abs (Real.sinc y)]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    have h2 : 1 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    linarith
  · have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have hy2 : 1 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [Real.sinc_of_ne_zero hy0, div_pow]
    calc Real.sin y ^ 2 / y ^ 2 ≤ 1 / y ^ 2 :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one y) (by positivity)
      _ ≤ 2 * (1 + y ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith

/-- `t ↦ sinc (t / (2 Q))²` is integrable on `ℝ` for `Q > 0`. -/
lemma integrable_sinc_sq (Q : ℝ) (hQ : 0 < Q) :
    Integrable (fun t : ℝ => Real.sinc (t / (2 * Q)) ^ 2) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + (t / (2 * Q)) ^ 2)⁻¹) ?_ ?_ ?_
  · have := (integrable_inv_one_add_sq.comp_mul_left' (R := 1 / (2 * Q))
      (by positivity)).const_mul 2
    convert this using 1
    funext t
    ring_nf
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Real.sinc (t / (2 * Q)) ^ 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sinc_sq_le _

end E424
