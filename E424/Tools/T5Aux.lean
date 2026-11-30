module

public import E424.Tools.T4

@[expose] public section

/-!
# Erdős 424: helpers for T5 (pointwise bound of `‖D t‖²` by a unit-window integral).
-/

set_option linter.style.header false
open Finset MeasureTheory Set

namespace E424

/-- For a `C¹` function `D`, `‖D t‖²` is at most the integral of `‖D‖² + 2‖D‖‖D'‖` over the
unit window around `t`. -/
lemma pointwise_le_window (D D' : ℝ → ℂ) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : Continuous D') (t : ℝ) :
    ‖D t‖ ^ 2 ≤ ∫ u in Icc (t - 1 / 2) (t + 1 / 2), (‖D u‖ ^ 2 + 2 * ‖D u‖ * ‖D' u‖) := by
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  set I : Set ℝ := Icc (t - 1 / 2) (t + 1 / 2) with hI
  set h : ℝ → ℝ := fun u => 2 * ‖D u‖ * ‖D' u‖ with hh
  have hhc : Continuous h := by simp only [hh]; fun_prop
  set g' : ℝ → ℝ := fun x => 2 * inner ℝ (D x) (D' x) with hg'
  have hg'c : Continuous g' := by
    simp only [hg']; exact continuous_const.mul (hDc.inner hD')
  have hg'h : ∀ x, |g' x| ≤ h x := fun x => by
    simp only [hg', hh, abs_mul]
    have := abs_real_inner_le_norm (D x) (D' x)
    rw [abs_two]; linarith [mul_comm ‖D x‖ ‖D' x‖]
  set K : ℝ := ∫ v in I, h v with hK
  have hIvol : volume I = 1 := by simp [hI]; norm_num
  have hIint : IntegrableOn (fun u => ‖D u‖ ^ 2) I := (by fun_prop : Continuous fun u => ‖D u‖ ^ 2).continuousOn.integrableOn_Icc
  have key : ∀ u ∈ I, ‖D t‖ ^ 2 ≤ ‖D u‖ ^ 2 + K := by
    intro u hu
    have hftc : ∫ v in u..t, g' v = ‖D t‖ ^ 2 - ‖D u‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ‖D x‖ ^ 2)
        (fun x _ => (hD x).norm_sq) (hg'c.intervalIntegrable _ _)
    have h1 : ‖D t‖ ^ 2 - ‖D u‖ ^ 2 ≤ |∫ v in u..t, g' v| := by rw [hftc]; exact le_abs_self _
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc] at h1
    have hsub : uIoc u t ⊆ I := by
      intro x hx
      rw [uIoc_eq_union] at hx
      simp only [hI, Set.mem_Icc] at hu ⊢
      rcases hx with hx | hx <;> simp only [Set.mem_Ioc] at hx <;> constructor <;> linarith [hx.1, hx.2]
    have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (uIoc u t) :=
      fun f hf => (hf.integrableOn_Icc (a := min u t) (b := max u t)).mono_set
        (by intro x hx; simp only [uIoc, Set.mem_Ioc, Set.mem_Icc] at hx ⊢; exact ⟨hx.1.le, hx.2⟩)
    have h2 : |∫ v in uIoc u t, g' v| ≤ ∫ v in uIoc u t, h v := by
      have := norm_integral_le_integral_norm (μ := volume.restrict (uIoc u t)) g'
      simp only [Real.norm_eq_abs] at this
      refine this.trans (integral_mono ?_ (hint _ hhc) hg'h)
      exact (hint _ hg'c).abs
    have h3 : ∫ v in uIoc u t, h v ≤ K :=
      setIntegral_mono_set (hhc.integrableOn_Icc) (Filter.Eventually.of_forall fun x => by
        simp only [hh]; positivity) (Filter.Eventually.of_forall hsub)
    linarith
  have hconst : ∫ _ in I, ‖D t‖ ^ 2 = ‖D t‖ ^ 2 := by
    simp [Measure.real, hIvol]
  calc ‖D t‖ ^ 2 = ∫ _ in I, ‖D t‖ ^ 2 := hconst.symm
    _ ≤ ∫ u in I, (‖D u‖ ^ 2 + K) :=
        setIntegral_mono_on (integrableOn_const (by simp [hIvol])) (hIint.add (integrableOn_const (by simp [hIvol])))
          measurableSet_Icc key
    _ = ∫ u in I, (‖D u‖ ^ 2 + h u) := by
        rw [integral_add hIint (integrableOn_const (by simp [hIvol])), integral_add hIint hhc.integrableOn_Icc]
        simp [Measure.real, hIvol, hK]
    _ = _ := rfl

/-- Termwise derivative of a Dirichlet polynomial in `t`. -/
lemma hasDerivAt_nit_sum (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ s, a n * nit n t)
      (∑ n ∈ s, (a n * (-(Real.log n : ℂ) * Complex.I)) * nit n t) t := by
  apply HasDerivAt.fun_sum
  intro n _
  have h1 : HasDerivAt (fun t : ℝ => -((t * Real.log n : ℝ) : ℂ) * Complex.I)
      (-(Real.log n : ℂ) * Complex.I) t := by
    have : HasDerivAt (fun t : ℝ => -(t * Real.log n)) (-Real.log n) t := by
      exact (hasDerivAt_mul_const (Real.log n)).neg
    have := (this.ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := (h1.cexp).const_mul (a n)
  unfold nit
  exact h2.congr_deriv (by ring)

end E424
