module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: helpers for tool T9 (trapezoid error on a unit interval).
-/

set_option linter.style.header false

namespace E424

open MeasureTheory intervalIntegral

/-- Weight of the trapezoid error on `[a, a+1]`; it vanishes at both ends and lies in `[0, 1/8]`. -/
noncomputable def trapW (a x : ℝ) : ℝ := (x - a) * (a + 1 - x) / 2

/-- Trapezoid identity on a unit interval, by integrating by parts twice. -/
theorem trap_unit_identity (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (a : ℝ) :
    (f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x =
      ∫ x in a..(a + 1), (trapW a x : ℂ) * deriv (deriv f) x := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) := h1.differentiable (by norm_num)
  have hc : Continuous (deriv (deriv f)) := h1.continuous_deriv (by norm_num)
  have hcf : Continuous f := hf.continuous
  have hK : ∀ x, HasDerivAt (fun y => (trapW a y : ℂ)) (((2 * a + 1 - 2 * x) / 2 : ℝ) : ℂ) x := by
    intro x
    have : HasDerivAt (fun y => trapW a y) ((2 * a + 1 - 2 * x) / 2) x := by
      unfold trapW
      refine ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub (a + 1))).div_const 2).congr_deriv ?_
      simp only [id]
      ring
    exact this.ofReal_comp
  have hK' : ∀ x, HasDerivAt (fun y : ℝ => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := by
    intro x
    have : HasDerivAt (fun y : ℝ => (2 * a + 1 - 2 * y) / 2) (-1 : ℝ) x := by
      refine ((((hasDerivAt_id x).const_mul 2).const_sub (2 * a + 1)).div_const 2).congr_deriv ?_
      ring
    exact this.ofReal_comp
  have hf' : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hdf x).hasDerivAt
  have hdf' : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x => (hddf x).hasDerivAt
  have hint : ∀ g : ℝ → ℂ, Continuous g → IntervalIntegrable g volume a (a + 1) :=
    fun g hg => hg.intervalIntegrable _ _
  -- first integration by parts: ∫ K f'' = - ∫ K' f'
  have step1 := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (u := fun y => (trapW a y : ℂ)) (v := deriv f)
    (u' := fun y => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) (v' := deriv (deriv f))
    (fun x _ => hK x) (fun x _ => hdf' x)
    (hint _ (by fun_prop)) (hint _ hc)
  -- second: ∫ K' f' = K'(a+1) f(a+1) - K'(a) f(a) - ∫ f
  have step2 := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (u := fun y => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) (v := f) (u' := fun _ => ((-1 : ℝ) : ℂ))
    (v' := deriv f)
    (fun x _ => hK' x) (fun x _ => hf' x)
    (hint _ continuous_const) (hint _ (hddf.continuous))
  have e0 : trapW a a = 0 := by unfold trapW; ring
  have e1 : trapW a (a + 1) = 0 := by unfold trapW; ring
  have k0 : (2 * a + 1 - 2 * a) / 2 = (1 / 2 : ℝ) := by ring
  have k1 : (2 * a + 1 - 2 * (a + 1)) / 2 = (-1 / 2 : ℝ) := by ring
  have hneg : ∫ x in a..(a + 1), ((-1 : ℝ) : ℂ) * f x = -∫ x in a..(a + 1), f x := by
    simp
  simp only [e0, e1, k0, k1, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub, hneg] at step1 step2
  rw [step1, step2]
  push_cast
  ring

/-- The trapezoid error on `[a, a+1]` is at most the integral of `‖f''‖` there (weight `≤ 1/8 ≤ 1`). -/
theorem trap_unit_bound (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (a : ℝ) :
    ‖(f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x‖ ≤ ∫ x in a..(a + 1), ‖deriv (deriv f) x‖ := by
  rw [trap_unit_identity f hf a]
  have hc : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.continuous_deriv (by norm_num)
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun x hx => ?_
  · have hK : Continuous fun x => (trapW a x : ℂ) := Complex.continuous_ofReal.comp (by unfold trapW; fun_prop)
    exact ((hK.mul hc).norm).intervalIntegrable _ _
  · exact hc.norm.intervalIntegrable _ _
  · have h0 : 0 ≤ trapW a x := by
      unfold trapW; nlinarith [hx.1, hx.2]
    have h1 : trapW a x ≤ 1 := by
      unfold trapW; nlinarith [hx.1, hx.2, sq_nonneg (x - a - 1 / 2)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

end E424
