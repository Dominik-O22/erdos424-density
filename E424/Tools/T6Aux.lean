module

public import E424.Tools.T11

@[expose] public section

/-!
# Erdős 424: helpers for T6 (Gallagher). Mathlib only.

Sinc bounds, integrability of `sinc²`, and the log-scale kernel: the triangle `tri T (log n - log m)`
is `T²` times the integral over `y > 0` of `1/y` on the set where both `m` and `n` lie in `(y, e^{1/T} y]`.
-/

set_option linter.style.header false
open Finset MeasureTheory Set

namespace E424

/-- `sinc² y ≤ 2/(1+y²)`, so `sinc²` is integrable. -/
lemma sinc_sq_le_inv (y : ℝ) : Real.sinc y ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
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

/-- `t ↦ sinc²(t/(2T))` is integrable on `ℝ`. -/
lemma sinc_sq_integrable (T : ℝ) (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2) := by
  have hint := (integrable_inv_one_add_sq.comp_mul_left' (R := 1 / (2 * T)) (by positivity)).const_mul 2
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + (1 / (2 * T) * t) ^ 2)⁻¹) hint
    (by fun_prop : Continuous fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sinc_sq_le_inv (t / (2 * T))
  rw [show 1 / (2 * T) * t = t / (2 * T) by ring]
  exact this

/-- On `|t| ≤ T`, `sinc²(t/(2T)) ≥ 1/2`. -/
lemma half_le_sinc_sq (T t : ℝ) (hT : 0 < T) (ht : |t| ≤ T) :
    1 / 2 ≤ Real.sinc (t / (2 * T)) ^ 2 := by
  -- `y = t/(2T)` lies in `[-1/2, 1/2]` and `sinc y ≥ 1 - y²/6 ≥ 23/24` there
  set y := t / (2 * T) with hy
  have hy' : |y| ≤ 1 / 2 := by
    rw [hy, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * T), div_le_iff₀ (by positivity)]
    linarith
  -- for `0 < z ≤ 1/2`: `sin z / z ≥ 1 - z²/6 ≥ 23/24`
  have pos : ∀ z : ℝ, 0 < z → z ≤ 1 / 2 → 23 / 24 ≤ Real.sin z / z := by
    intro z hz hz2
    rw [le_div_iff₀ hz]
    have := Real.sin_gt_sub_cube hz
    have h2 : z ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : z ^ 3 ≤ z / 4 := by nlinarith
    nlinarith
  have hs : 23 / 24 ≤ Real.sinc y := by
    by_cases h0 : y = 0
    · rw [h0]; norm_num
    rw [Real.sinc_of_ne_zero h0]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hyb : -y ≤ 1 / 2 := by rw [abs_of_neg hneg] at hy'; linarith
      rw [show Real.sin y / y = Real.sin (-y) / (-y) by rw [Real.sin_neg, neg_div_neg_eq]]
      exact pos (-y) (by linarith) hyb
    · have hyb : y ≤ 1 / 2 := by rw [abs_of_pos hpos] at hy'; linarith
      exact pos y hpos hyb
  have h23 : (23 / 24 : ℝ) ^ 2 ≥ 1 / 2 := by norm_num
  nlinarith [sq_nonneg (Real.sinc y)]

/-- `∫_{y>0} 1[A ≤ y < B] / y = max 0 (log B - log A)` for `0 < A`, `0 < B`. -/
lemma kernel_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∫ y in Ioi (0 : ℝ), (if A ≤ y ∧ y < B then y⁻¹ else 0) = max 0 (Real.log B - Real.log A) := by
  have hind : (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) =
      (Ico A B).indicator (fun y => y⁻¹) := by
    funext y; simp only [Set.indicator_apply, Set.mem_Ico]
  rw [hind, setIntegral_indicator measurableSet_Ico]
  rcases lt_or_ge A B with hAB | hAB
  · rw [show Ioi (0:ℝ) ∩ Ico A B = Ico A B from
      Set.Subset.antisymm Set.inter_subset_right (fun y hy => ⟨lt_of_lt_of_le hA hy.1, hy⟩)]
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hAB.le, integral_inv_of_pos hA hB,
      Real.log_div hB.ne' hA.ne', max_eq_right]
    linarith [Real.log_lt_log hA hAB]
  · rw [Set.Ico_eq_empty (not_lt.mpr hAB), Set.inter_empty, setIntegral_empty,
      max_eq_left (by linarith [Real.log_le_log hB hAB])]

lemma exp_mul_le_iff (L m y : ℝ) : m ≤ Real.exp L * y ↔ Real.exp (-L) * m ≤ y := by
  constructor
  · intro h
    calc Real.exp (-L) * m ≤ Real.exp (-L) * (Real.exp L * y) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos (-L)).le
      _ = y := by rw [← mul_assoc, ← Real.exp_add]; simp
  · intro h
    calc m = Real.exp L * (Real.exp (-L) * m) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp L * y := mul_le_mul_of_nonneg_left h (Real.exp_pos L).le

/-- The `log`-length of the set of `y` with `m, n ∈ (y, e^{1/T} y]`: `1/T - |log n - log m|`. -/
lemma log_gap (T m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Real.log (min m n) - Real.log (Real.exp (-(1 / T)) * max m n) =
      1 / T - |Real.log n - Real.log m| := by
  rw [Real.log_mul (Real.exp_pos _).ne' (lt_max_of_lt_left hm).ne', Real.log_exp]
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm h))]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn h))]
    ring

/-- The pair condition `m, n ∈ (y, e^{1/T} y]` is the window `e^{-1/T} max(m,n) ≤ y < min(m,n)`. -/
lemma pair_cond_iff (T m n : ℝ) (y : ℝ) :
    ((y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)) ↔
      (Real.exp (-(1 / T)) * max m n ≤ y ∧ y < min m n) := by
  rw [exp_mul_le_iff, exp_mul_le_iff]
  rcases le_total m n with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h4, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) h1⟩,
        ⟨by linarith, h1⟩⟩
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · rintro ⟨⟨_, h3⟩, ⟨h2, _⟩⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h1⟩,
        ⟨h2, le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) h1⟩⟩

/-- The triangle kernel as a `1/y` integral over the log-scale window. -/
lemma pair_kernel (T m n : ℝ) (hT : 0 < T) (hm : 0 < m) (hn : 0 < n) :
    T ^ 2 * ∫ y in Ioi (0 : ℝ),
        (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0)
      = tri T (Real.log n - Real.log m) := by
  simp only [pair_cond_iff T m n]
  have hA : 0 < Real.exp (-(1 / T)) * max m n := mul_pos (Real.exp_pos _) (lt_max_of_lt_left hm)
  have hB : 0 < min m n := lt_min hm hn
  rw [kernel_integral _ _ hA hB, log_gap T m n hm hn]
  unfold tri
  rw [show ∀ x : ℝ, T ^ 2 * max 0 (1 / T - x) = T * max 0 (1 - T * x) from fun x => by
    rw [mul_max_of_nonneg _ _ (sq_nonneg T), mul_max_of_nonneg _ _ hT.le]
    congr 1
    · ring
    · field_simp]

/-- The kernel `1[A ≤ y < B] / y` is integrable on `(0, ∞)` when `0 < A`. -/
lemma kernel_integrableOn (A B : ℝ) (hA : 0 < A) :
    IntegrableOn (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) (Ioi (0 : ℝ)) := by
  have hind : (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) =
      (Ico A B).indicator (fun y => y⁻¹) := by
    funext y; simp only [Set.indicator_apply, Set.mem_Ico]
  rw [hind]
  refine ((integrable_indicator_iff measurableSet_Ico).mpr ?_).integrableOn
  refine IntegrableOn.mono_set ?_ Set.Ico_subset_Icc_self
  refine ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ continuousOn_id fun y hy => ?_)
  exact (lt_of_lt_of_le hA hy.1).ne'

/-- `t ↦ sinc²(t/(2T)) · exp(i t u)` is integrable on `ℝ`. -/
lemma sinc_sq_mul_exp_integrable (T u : ℝ) (hT : 0 < T) :
    Integrable (fun t : ℝ => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)) := by
  have h1 : Integrable (fun t : ℝ => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ)) :=
    (sinc_sq_integrable T hT).ofReal
  refine h1.mul_bdd (c := 1) ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Complex.norm_exp_ofReal_mul_I]

/-- The pair kernel is integrable on `(0, ∞)`. -/
lemma pair_kernel_integrableOn (T m n : ℝ) (hm : 0 < m) :
    IntegrableOn (fun y : ℝ => if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
        (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) (Ioi (0 : ℝ)) := by
  simp only [pair_cond_iff T m n]
  exact kernel_integrableOn _ _ (mul_pos (Real.exp_pos _) (lt_max_of_lt_left hm))

end E424
