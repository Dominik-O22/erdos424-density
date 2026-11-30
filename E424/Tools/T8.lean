module

public import E424.ToolDefs
public import E424.Tools.T8Aux

@[expose] public section

/-!
# Erdős 424: tool T8. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset MeasureTheory intervalIntegral

namespace E424

/-- **T8**, second derivative test for integrals. Proof: with `μ = √λ` and `q(t) = t/(t²+λ)`,
`G e^{iφ} = (-i G q(φ')) (i φ' e^{iφ}) + G λ/(φ'²+λ) e^{iφ}`. Integrate the first term by parts
(`|q| ≤ 1/(2μ)`, `∫|(Gq)'| ≤ G1 (b-a)/(2μ) + G0 ∫ φ''/(φ'²+λ)`), and bound the second by
`G0 ∫ φ''/(φ'²+λ)`. The last integral is `≤ π/μ` by the substitution `t = φ'(x)`. -/
theorem T8_second_derivative_integral : ∃ C > 0,
    ∀ (a b lam G0 G1 : ℝ) (φ φ' φ'' G G' : ℝ → ℝ),
    a ≤ b → 0 < lam → 0 ≤ G0 → 0 ≤ G1 →
    (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧ lam ≤ φ'' x) →
    ContinuousOn φ'' (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G x| ≤ G0 ∧ |G' x| ≤ G1) →
    ContinuousOn G' (Set.Icc a b) →
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤
      C * (G0 + G1 * (b - a)) / Real.sqrt lam := by
  refine ⟨8, by norm_num, ?_⟩
  intro a b lam G0 G1 φ φ' φ'' G G' hab hlam hG0 hG1 hφ hφ''c hG hG'c
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have huI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ0 : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x := fun x hx => (hφ x hx).1
  have hφ1 : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x := fun x hx => (hφ x hx).2.1
  have hφlb : ∀ x ∈ Set.Icc a b, lam ≤ φ'' x := fun x hx => (hφ x hx).2.2
  have cφ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ0 x hx).continuousAt.continuousWithinAt
  have cφ' : ContinuousOn φ' (Set.Icc a b) := fun x hx => (hφ1 x hx).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (Set.Icc a b) := fun x hx => (hG x hx).1.continuousAt.continuousWithinAt
  have cK : ContinuousOn (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) (Set.Icc a b) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_) hφ''c
    nlinarith [sq_nonneg (φ' x)]
  -- the pieces of the integrand
  have hDerivP : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => G x * (φ' x / (φ' x ^ 2 + lam)))
      (G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)) x :=
    fun x hx => (hG x hx).1.mul ((hasDerivAt_q lam (φ' x) hlam).comp x (hφ1 x hx))
  have hDerivE : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => Complex.exp ((φ x : ℂ) * Complex.I))
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) x := by
    intro x hx
    refine (((hφ0 x hx).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    ring
  -- bounds on the real pieces
  have hPb : ∀ x ∈ Set.Icc a b, |G x * (φ' x / (φ' x ^ 2 + lam))| ≤ G0 * (1 / (2 * √lam)) := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hG x hx).2.1 (abs_q_le lam (φ' x) hlam) (abs_nonneg _) hG0
  have hPd' : ∀ x ∈ Set.Icc a b,
      |G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)|
        ≤ G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x) := by
    intro x hx
    have hK0 : 0 ≤ φ'' x := by linarith [hφlb x hx]
    have e1 : |G' x * (φ' x / (φ' x ^ 2 + lam))| ≤ G1 * (1 / (2 * √lam)) := by
      rw [abs_mul]
      exact mul_le_mul (hG x hx).2.2 (abs_q_le lam (φ' x) hlam) (abs_nonneg _) hG1
    have e2 : |G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)|
        ≤ G0 * (1 / (φ' x ^ 2 + lam) * φ'' x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK0]
      have h4 : |(lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2| * φ'' x ≤ 1 / (φ' x ^ 2 + lam) * φ'' x :=
        mul_le_mul_of_nonneg_right (abs_q'_le lam (φ' x) hlam) hK0
      exact mul_le_mul (hG x hx).2.1 h4 (mul_nonneg (abs_nonneg _) hK0) hG0
    exact (abs_add_le _ _).trans (add_le_add e1 e2)
  have hK : ∀ x ∈ Set.Icc a b, 0 ≤ 1 / (φ' x ^ 2 + lam) * φ'' x := fun x hx =>
    mul_nonneg (one_div_nonneg.mpr (by nlinarith [sq_nonneg (φ' x)])) (by linarith [hφlb x hx])
  -- continuity on [a, b] of the pieces of the integrand
  have cP : ContinuousOn (fun x => G x * (φ' x / (φ' x ^ 2 + lam))) (Set.Icc a b) :=
    fun x hx => (hDerivP x hx).continuousAt.continuousWithinAt
  have cE : ContinuousOn (fun x => Complex.exp ((φ x : ℂ) * Complex.I)) (Set.Icc a b) :=
    fun x hx => (hDerivE x hx).continuousAt.continuousWithinAt
  have cPd : ContinuousOn (fun x => G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)) (Set.Icc a b) := by
    have hq : ContinuousOn (fun x => φ' x / (φ' x ^ 2 + lam)) (Set.Icc a b) :=
      ContinuousOn.div cφ' (by fun_prop) fun x _ => by nlinarith [sq_nonneg (φ' x)]
    have hq' : ContinuousOn (fun x => (lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2) (Set.Icc a b) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ => by nlinarith [sq_nonneg (φ' x)]
    exact (hG'c.mul hq).add (cG.mul (hq'.mul hφ''c))
  -- splitting the integrand: `G e^{iφ} = (-i G q(φ')) (i φ' e^{iφ}) + G λ/(φ'²+λ) e^{iφ}`
  have hsplit : ∀ x ∈ Set.Icc a b, (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I) =
      ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
        (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) +
      ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I) := by
    intro x hx
    have hD : φ' x ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg (φ' x)] : (0 : ℝ) < φ' x ^ 2 + lam).ne'
    have hDc : (φ' x : ℂ) ^ 2 + lam ≠ 0 := by exact_mod_cast hD
    have hr : (G x : ℂ) * ((φ' x : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) * (φ' x : ℂ) +
        (G x : ℂ) * ((lam : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) = G x := by
      field_simp
    push_cast
    linear_combination ((G x : ℂ) * ((φ' x : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) * (φ' x : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) * Complex.I_mul_I - Complex.exp ((φ x : ℂ) * Complex.I) * hr
  -- continuity of the two integrands
  have cPc : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn cP
  have cφc : ContinuousOn (fun x => (φ' x : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn cφ'
  have cF1 : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))) (Set.Icc a b) :=
    (cPc.mul continuousOn_const).mul (continuousOn_const.mul cφc |>.mul cE)
  have cF2 : ContinuousOn (fun x => ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) (Set.Icc a b) := by
    have cm : ContinuousOn (fun x => G x * (lam / (φ' x ^ 2 + lam))) (Set.Icc a b) :=
      cG.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun x _ =>
        (by nlinarith [sq_nonneg (φ' x)] : (0 : ℝ) < φ' x ^ 2 + lam).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn cm).mul cE
  -- integration by parts on the first piece `(-i G q(φ')) · (i φ' e^{iφ})`
  have hu : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I))
        (((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) :
          ℝ) : ℂ) * (-Complex.I)) x := by
    intro x hx
    rw [huI] at hx
    exact (hDerivP x hx).ofReal_comp.mul_const _
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => Complex.exp ((φ x : ℂ) * Complex.I))
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) x := by
    intro x hx
    rw [huI] at hx
    exact hDerivE x hx
  have cPd' : ContinuousOn (fun x => ((G' x * (φ' x / (φ' x ^ 2 + lam)) +
      G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I))
      (Set.uIcc a b) := by
    rw [huI]
    exact (Complex.continuous_ofReal.comp_continuousOn cPd).mul continuousOn_const
  have cF1' : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))) (Set.uIcc a b) := by
    rw [huI]; exact cF1
  have cF2' : ContinuousOn (fun x => ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) (Set.uIcc a b) := by
    rw [huI]; exact cF2
  have cV : ContinuousOn (fun x => Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (Set.uIcc a b) := by
    rw [huI]; exact (continuousOn_const.mul cφc).mul cE
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv cPd'.intervalIntegrable
    cV.intervalIntegrable
  beta_reduce at ibp
  -- the integrand splits into the two pieces
  have hsplitI : Set.EqOn (fun x => (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
        (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) +
      ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (Set.uIcc a b) := fun x hx => by rw [huI] at hx; exact hsplit x hx
  rw [intervalIntegral.integral_congr hsplitI,
    intervalIntegral.integral_add cF1'.intervalIntegrable cF2'.intervalIntegrable, ibp]
  -- norms: each piece of the bound
  have hE1 : ∀ x : ℝ, ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 :=
    fun x => Complex.norm_exp_ofReal_mul_I (φ x)
  -- the kernel `1/(φ'²+λ) · φ''` and its integral
  have hKi : IntervalIntegrable (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) volume a b :=
    (show ContinuousOn (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) (Set.uIcc a b) by
      rw [huI]; exact cK).intervalIntegrable
  have hIK : ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ Real.pi / √lam :=
    le_trans (le_abs_self _) (abs_intervalIntegral_kernel_le a b lam hlam φ' φ''
      (fun x hx => by rw [huI] at hx; exact hφ1 x hx) (by rw [huI]; exact hφ''c))
  -- endpoint terms
  have hend : ∀ x ∈ Set.Icc a b, ‖((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤ G0 * (1 / (2 * √lam)) := by
    intro x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
      hE1, mul_one, mul_one]
    exact hPb x hx
  -- the derivative term
  have hD1 : ‖∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) +
      G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤
      ∫ x in a..b, (G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hx => ?_) ?_
    · have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
        hE1, mul_one, mul_one]
      exact hPd' x hx'
    · exact (show ContinuousOn (fun x => G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x))
        (Set.uIcc a b) by rw [huI]; exact continuousOn_const.add (continuousOn_const.mul cK)).intervalIntegrable
  have hgint : ∫ x in a..b, (G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x)) =
      (b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hKi.const_mul G0),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  -- the second piece
  have hD2 : ‖∫ x in a..b, ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤ G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hx => ?_) (hKi.const_mul G0)
    have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
    have hD : 0 < φ' x ^ 2 + lam := by nlinarith [sq_nonneg (φ' x)]
    have hm : lam / (φ' x ^ 2 + lam) ≤ 1 / (φ' x ^ 2 + lam) * φ'' x := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφlb x hx') hD.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE1, mul_one, abs_mul,
      abs_of_nonneg (div_nonneg hlam.le hD.le)]
    exact mul_le_mul (hG x hx').2.1 hm (by positivity) hG0
  -- assemble
  have hIK' := hIK
  have hLa : 0 ≤ b - a := by linarith
  have hA := hend b ⟨hab, le_refl b⟩
  have hB := hend a ⟨le_refl a, hab⟩
  have hsum : ‖((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) - ((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) - (∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ x : ℂ) * Complex.I))‖ ≤ G0 * (1 / (2 * √lam)) + G0 * (1 / (2 * √lam)) +
      ((b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x) := by
    have h1 := norm_sub_le (((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I)) (((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I))
    have h2 := norm_sub_le (((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) - ((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I)) (∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ x : ℂ) * Complex.I))
    linarith
  rw [hgint] at hD1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hfinal : G0 * (1 / (2 * √lam)) + G0 * (1 / (2 * √lam)) +
      ((b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x) +
      G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ 8 * (G0 + G1 * (b - a)) / √lam := by
    have ht : 0 < 1 / √lam := by positivity
    have hI2 : ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ Real.pi * (1 / √lam) := by
      rw [← div_eq_mul_one_div]; exact hIK
    have e1 : 1 / (2 * √lam) = (1 / √lam) * (1 / 2) := by rw [one_div_mul_one_div]; ring
    have e2 : 8 * (G0 + G1 * (b - a)) / √lam = 8 * (G0 + G1 * (b - a)) * (1 / √lam) := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg hG0 ht.le, mul_nonneg (mul_nonneg hG1 hLa) ht.le,
      mul_le_mul_of_nonneg_left hI2 hG0, mul_nonneg hG0 (by linarith : (0:ℝ) ≤ 3.15 - Real.pi)]
  refine (norm_add_le _ _).trans ?_
  linarith [hsum, hD2, hfinal]

end E424
