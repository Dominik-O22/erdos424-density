module

public import E424.Tools.T11Aux

@[expose] public section

/-!
# Erdős 424: tool T11. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset Complex MeasureTheory Filter Topology
open scoped FourierTransform

namespace E424

/-- **T11**, Fourier transform of the triangle. -/
theorem T11_fourier_tri (Q t : ℝ) (hQ : 0 < Q) :
    ∫ x, (tri Q x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) := by
  have hcont : Continuous (fun x : ℝ => (tri Q x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) := by
    have := tri_continuous Q
    fun_prop
  rw [integral_split_tri Q hQ _ hcont
    (fun x hx => by simp only [tri_eq_zero Q x hQ hx, Complex.ofReal_zero, zero_mul])]
  have hle : -Q⁻¹ ≤ 0 := by have := inv_pos.mpr hQ; linarith
  have hle' : (0 : ℝ) ≤ Q⁻¹ := (inv_pos.mpr hQ).le
  have hQ0 : Q ≠ 0 := hQ.ne'
  by_cases ht : t = 0
  · subst ht
    have r1 : ∫ x in (-Q⁻¹)..0, tri Q x = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => Q + Q ^ 2 * x)
        (fun x hx => by
          rw [Set.uIcc_of_le hle] at hx
          exact tri_eq_neg Q x hQ hx.2 hx.1), integral_poly]
      field_simp
      ring
    have r2 : ∫ x in (0)..Q⁻¹, tri Q x = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => Q + (-Q ^ 2) * x)
        (fun x hx => by
          rw [Set.uIcc_of_le hle'] at hx
          rw [tri_eq_pos Q x hQ hx.1 hx.2]
          ring), integral_poly]
      field_simp
      ring
    simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, r1, r2]
    norm_num
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(t : ℂ) * I := ⟨_, rfl⟩
    have hcne : c ≠ 0 := by rw [hc]; simp [ht]
    have hexp : ∀ x : ℝ, Complex.exp (-(t * x : ℝ) * Complex.I) = Complex.exp (c * x) := by
      intro x; congr 1; rw [hc]; push_cast; ring
    simp only [hexp]
    have hL : ∫ x in (-Q⁻¹)..0, (tri Q x : ℂ) * exp (c * x) =
        ∫ x in (-Q⁻¹)..0, ((Q : ℂ) + (Q : ℂ) ^ 2 * x) * exp (c * x) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        simp only [tri_eq_neg Q x hQ hx.2 hx.1]
        push_cast
        ring)
    have hR : ∫ x in (0)..Q⁻¹, (tri Q x : ℂ) * exp (c * x) =
        ∫ x in (0)..Q⁻¹, ((Q : ℂ) + (-(Q : ℂ) ^ 2) * x) * exp (c * x) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hle'] at hx
        simp only [tri_eq_pos Q x hQ hx.1 hx.2]
        push_cast
        ring)
    have f1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Q⁻¹) (b := 0)
      (f := fun y : ℝ => ((Q : ℂ) + (Q : ℂ) ^ 2 * y) * exp (c * y) / c - (Q : ℂ) ^ 2 * exp (c * y) / c ^ 2)
      (f' := fun x : ℝ => ((Q : ℂ) + (Q : ℂ) ^ 2 * x) * exp (c * x))
      (fun x _ => hasDerivAt_linExp _ _ c hcne x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have f2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Q⁻¹)
      (f := fun y : ℝ => ((Q : ℂ) + (-(Q : ℂ) ^ 2) * y) * exp (c * y) / c - (-(Q : ℂ) ^ 2) * exp (c * y) / c ^ 2)
      (f' := fun x : ℝ => ((Q : ℂ) + (-(Q : ℂ) ^ 2) * x) * exp (c * x))
      (fun x _ => hasDerivAt_linExp _ _ c hcne x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [hL, hR, f1, f2]
    linear_combination tri_fourier_alg Q t hQ ht c hc

/-- **T11**, Fejér's identity, the inverse transform. It gives T4 and T6 by expanding squares. -/
theorem T11_fejer (T u : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I) =
      ((2 * Real.pi * tri T u : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun x => ((tri T x : ℝ) : ℂ) with hg_def
  have hgc : Continuous g := Complex.continuous_ofReal.comp (tri_continuous T)
  have hgi : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport hgc
      (HasCompactSupport.intro (isCompact_Icc (a := -T⁻¹) (b := T⁻¹)) fun x hx => ?_)
    have hx' : T⁻¹ ≤ |x| := by
      by_contra h
      exact hx (Set.mem_Icc.mpr ⟨(abs_lt.mp (not_le.mp h)).1.le, (abs_lt.mp (not_le.mp h)).2.le⟩)
    simp only [hg_def, tri_eq_zero T x hT hx', Complex.ofReal_zero]
  have hFT : ∀ w : ℝ, FourierTransform.fourier g w = ((Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2 : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul, ← T11_fourier_tri T (2 * Real.pi * w) hT]
    congr 1
    funext v
    simp only [smul_eq_mul, hg_def]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hFTint : Integrable (FourierTransform.fourier g) := by
    have e : FourierTransform.fourier g = fun w : ℝ =>
        ((Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2 : ℝ) : ℂ) := funext hFT
    rw [e]
    apply Integrable.ofReal
    refine Integrable.mono' (g := fun w : ℝ => 2 * (1 + (2 * Real.pi * w / (2 * T)) ^ 2)⁻¹) ?_ ?_ ?_
    · have := (integrable_inv_one_add_sq.comp_mul_left' (R := 2 * Real.pi / (2 * T))
        (by positivity)).const_mul 2
      convert this using 1
      funext w
      ring_nf
    · exact (by fun_prop : Continuous fun w : ℝ =>
        Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sinc_sq_le _
  have hinv := Continuous.fourierInv_fourier_eq hgc hgi hFTint
  have hu := congrFun hinv u
  rw [Real.fourierInv_eq'] at hu
  simp_rw [hFT, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hu
  set F : ℝ → ℂ := fun t => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I)
    with hF
  have key : ∫ w, F (2 * Real.pi * w) = ((tri T u : ℝ) : ℂ) := by
    rw [show ((tri T u : ℝ) : ℂ) = g u from rfl, ← hu]
    congr 1
    funext w
    simp only [hF]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hc := MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)
  rw [key, abs_of_pos (by positivity), Complex.real_smul] at hc
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_mul, hc]
  push_cast
  field_simp

theorem T11_sinc (x : ℝ) : 0 ≤ 1 - Real.sinc (x / 2) ^ 2 ∧ 1 - Real.sinc (x / 2) ^ 2 ≤ min 1 |x| := by
  have h1 : Real.sinc (x / 2) ≤ 1 := Real.sinc_le_one _
  have h2 : -1 ≤ Real.sinc (x / 2) := Real.neg_one_le_sinc _
  have h3 : 1 - Real.sinc (x / 2) ≤ x ^ 2 / 24 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hy : x / 2 ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero hy]
      have key := Real.abs_sub_sin_le (x / 2)
      have e : 1 - Real.sin (x / 2) / (x / 2) = (x / 2 - Real.sin (x / 2)) / (x / 2) := by
        field_simp
      have hpos : 0 < |x / 2| := abs_pos.mpr hy
      calc 1 - Real.sin (x / 2) / (x / 2)
          ≤ |(x / 2 - Real.sin (x / 2)) / (x / 2)| := by rw [← e]; exact le_abs_self _
        _ = |x / 2 - Real.sin (x / 2)| / |x / 2| := abs_div _ _
        _ ≤ (|x / 2| ^ 3 / 6) / |x / 2| := div_le_div_of_nonneg_right key hpos.le
        _ = x ^ 2 / 24 := by
          rw [show |x / 2| ^ 3 / 6 / |x / 2| = |x / 2| ^ 2 / 6 by field_simp]
          rw [sq_abs]
          ring
  have h4 : 1 - Real.sinc (x / 2) ^ 2 ≤ x ^ 2 / 12 := by nlinarith
  refine ⟨by nlinarith, le_min ?_ ?_⟩
  · nlinarith [sq_nonneg (Real.sinc (x / 2))]
  · by_cases hx : |x| ≤ 1
    · have : x ^ 2 ≤ |x| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      nlinarith
    · have : 1 ≤ |x| := by linarith
      nlinarith [sq_nonneg (Real.sinc (x / 2))]

/-- Fourier transform with kernel `e^{-itx}`. -/
noncomputable def uhat (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, u x * Complex.exp (-(t * x : ℝ) * Complex.I)

lemma norm_negexp (a : ℝ) : ‖Complex.exp (-(a : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(a : ℂ) * Complex.I = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section
variable {u : ℝ → ℂ}

lemma uhat_cont (hu : Continuous u) (hi : Integrable u) : Continuous (uhat u) := by
  unfold uhat
  refine continuous_of_dominated (bound := fun x => ‖u x‖) (fun t => ?_) (fun t => ?_) hi.norm ?_
  · exact (by fun_prop : Continuous fun x : ℝ =>
      u x * Complex.exp (-(t * x : ℝ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_negexp, mul_one]
  · exact Filter.Eventually.of_forall fun x => by fun_prop

lemma uhat_bound (t : ℝ) : ‖uhat u t‖ ≤ ∫ x, ‖u x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp only [norm_mul, norm_negexp, mul_one]

lemma conj_uhat (t : ℝ) :
    (starRingEnd ℂ) (uhat u t) = ∫ y, (starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I) := by
  unfold uhat
  rw [← integral_conj]
  congr 1; funext y
  rw [map_mul, ← Complex.exp_conj]
  simp


lemma exp_mul_exp (t x y : ℝ) :
    Complex.exp (-(t * x : ℝ) * Complex.I) * Complex.exp ((t * y : ℝ) * Complex.I) =
      Complex.exp ((t * (y - x) : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_posexp (a : ℝ) : ‖Complex.exp ((a : ℝ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Inner transform of `uhat` against the Fejér weight, collapsed by `T11_fejer`. -/
lemma inner_fejer (hu : Continuous u) (hi : Integrable u) (T y : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t * Complex.exp ((t * y : ℝ) * Complex.I) =
      2 * Real.pi * ∫ x, u x * ((tri T (y - x) : ℝ) : ℂ) := by
  have hK := integrable_sinc_sq T hT
  have h1 : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
      Complex.exp ((t * y : ℝ) * Complex.I) =
      ∫ x, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (u x * Complex.exp ((t * (y - x) : ℝ) * Complex.I)) := by
    intro t
    unfold uhat
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1; funext x
    rw [← exp_mul_exp t x y]; ring
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (x : ℝ) =>
      ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (u x * Complex.exp ((t * (y - x) : ℝ) * Complex.I)))
      (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : ℝ × ℝ => Real.sinc (z.1 / (2 * T)) ^ 2 * ‖u z.2‖)
      (hK.mul_prod hi.norm) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
        ((Real.sinc (z.1 / (2 * T)) ^ 2 : ℝ) : ℂ) *
          (u z.2 * Complex.exp ((z.1 * (y - z.2) : ℝ) * Complex.I))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_posexp, mul_one,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1; funext x
  have := T11_fejer T (y - x) hT
  calc _ = u x * ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * (y - x) : ℝ) * Complex.I) := by
        rw [← integral_const_mul]; congr 1; funext t; ring
    _ = _ := by rw [this]; push_cast; ring

/-- Fejér-weighted Plancherel identity, before letting `T → ∞`. -/
lemma weighted_identity (hu : Continuous u) (hi : Integrable u) (T : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t)) =
      2 * Real.pi * ∫ y, (starRingEnd ℂ) (u y) * ∫ x, u x * ((tri T (y - x) : ℝ) : ℂ) := by
  have hK := integrable_sinc_sq T hT
  have hc := uhat_cont hu hi
  set C := ∫ x, ‖u x‖
  have h1 : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t)) =
      ∫ y, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        ((starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I)) := by
    intro t
    rw [integral_const_mul, ← conj_uhat]; ring
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (y : ℝ) =>
      ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        ((starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I)))
      (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : ℝ × ℝ => (Real.sinc (z.1 / (2 * T)) ^ 2 * C) * ‖u z.2‖)
      ((hK.mul_const C).mul_prod hi.norm) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
        ((Real.sinc (z.1 / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u z.1 *
          ((starRingEnd ℂ) (u z.2) * Complex.exp ((z.1 * z.2 : ℝ) * Complex.I))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_posexp, mul_one,
        Real.norm_eq_abs, RCLike.norm_conj]
      rw [abs_of_nonneg (sq_nonneg _)]
      have := uhat_bound (u := u) z.1
      gcongr
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1; funext y
  have := inner_fejer hu hi T y hT
  calc _ = (starRingEnd ℂ) (u y) * ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        Complex.exp ((t * y : ℝ) * Complex.I) := by
        rw [← integral_const_mul]; congr 1; funext t; ring
    _ = _ := by rw [this]; ring

lemma tri_nonneg (Q x : ℝ) (hQ : 0 ≤ Q) : 0 ≤ tri Q x := by
  unfold tri; positivity

lemma tri_integral (Q : ℝ) (hQ : 0 < Q) : ∫ x, tri Q x = 1 := by
  have h := T11_fourier_tri Q 0 hQ
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
    zero_div, Real.sinc_zero, one_pow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma tri_support (Q x : ℝ) (hQ : 0 < Q) (hx : tri Q x ≠ 0) : |x| < Q⁻¹ := by
  by_contra h
  exact hx (tri_eq_zero Q x hQ (not_lt.mp h))

/-- Approximate identity: `∫ u x · tri_{n+1}(y - x) dx → u y`. -/
lemma tri_conv_tendsto (hu : Continuous u) (y : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ)) atTop (𝓝 (u y)) := by
  have h := convolution_tendsto_right (μ := volume) (l := atTop) (g := fun _ : ℕ => u)
    (x₀ := y) (z₀ := u y) (φ := fun n : ℕ => tri ((n : ℝ) + 1)) (k := fun _ => y)
    (Filter.Eventually.of_forall fun n x => tri_nonneg _ _ (by positivity))
    (Filter.Eventually.of_forall fun n => tri_integral _ (by positivity))
    ?_ (Filter.Eventually.of_forall fun _ => hu.aestronglyMeasurable)
    ((hu.tendsto y).comp tendsto_snd) tendsto_const_nhds
  · refine h.congr fun n => ?_
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← integral_sub_left_eq_self (fun t => tri ((n : ℝ) + 1) t • u (y - t)) volume y]
    congr 1; funext x
    simp only [sub_sub_cancel, Complex.real_smul]
    ring
  · rw [tendsto_smallSets_iff]
    intro t ht
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    apply hεt
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have h1 := tri_support _ x (by positivity) hx
    refine h1.trans ?_
    rw [inv_lt_comm₀ (by positivity) hε]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have := inv_lt_of_inv_lt₀ (by positivity) hN
    linarith

lemma tri_integrable (Q : ℝ) (hQ : 0 < Q) : Integrable (tri Q) := by
  refine Continuous.integrable_of_hasCompactSupport (tri_continuous Q)
    (HasCompactSupport.intro (isCompact_Icc (a := -Q⁻¹) (b := Q⁻¹)) fun x hx => ?_)
  exact tri_eq_zero Q x hQ (by
    by_contra h
    exact hx (Set.mem_Icc.mpr ⟨(abs_lt.mp (not_le.mp h)).1.le, (abs_lt.mp (not_le.mp h)).2.le⟩))

/-- The autocorrelation side converges to `∫ ‖u‖²`. -/
lemma rhs_tendsto (hu : Continuous u) (hs : HasCompactSupport u) :
    Tendsto (fun n : ℕ => ∫ y, (starRingEnd ℂ) (u y) * ∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ))
      atTop (𝓝 (((∫ x, ‖u x‖ ^ 2 : ℝ)) : ℂ)) := by
  obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support hs
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hs
  rw [← integral_complex_ofReal]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖u y‖ * M) ?_ (hi.norm.mul_const M) ?_ ?_
  · intro n
    have hc : Continuous fun p : ℝ × ℝ => u p.2 * ((tri ((n : ℝ) + 1) (p.1 - p.2) : ℝ) : ℂ) := by
      have := tri_continuous ((n : ℝ) + 1)
      fun_prop
    exact (Complex.continuous_conj.comp hu).aestronglyMeasurable.mul hc.aestronglyMeasurable.integral_prod_right'
  · intro n
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hI := tri_integrable _ hQ
    calc ‖∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ)‖
        ≤ ∫ x, M * tri ((n : ℝ) + 1) (y - x) := by
          refine norm_integral_le_of_norm_le ((hI.comp_sub_left y).const_mul M)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _ hQ.le)]
          exact mul_le_mul_of_nonneg_right (hM x) (tri_nonneg _ _ hQ.le)
      _ = M := by
          rw [integral_const_mul, integral_sub_left_eq_self (tri ((n : ℝ) + 1)) volume y,
            tri_integral _ hQ, mul_one]
  · refine Filter.Eventually.of_forall fun y => ?_
    have := (tri_conv_tendsto hu y).const_mul ((starRingEnd ℂ) (u y))
    convert this using 2
    rw [Complex.conj_mul', Complex.ofReal_pow]

lemma sinc_weight_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => t / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    apply Filter.Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := ((Real.continuous_sinc.tendsto 0).comp h0).pow 2
  simpa using this

lemma sinc_sq_le_one (y : ℝ) : Real.sinc y ^ 2 ≤ 1 := by
  have h1 := Real.sinc_le_one y
  have h2 := Real.neg_one_le_sinc y
  nlinarith

/-- **T11**, Plancherel for continuous compactly supported functions (via Fejér weights). -/
theorem plancherel_core (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ∫ t, ‖uhat u t‖ ^ 2 = 2 * Real.pi * ∫ x, ‖u x‖ ^ 2 := by
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hs
  have hc := uhat_cont hu hi
  set f : ℝ → ℝ := fun t => ‖uhat u t‖ ^ 2 with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  set K : ℕ → ℝ → ℝ := fun n t => Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2 with hK
  have hKc : ∀ n, Continuous (K n) := fun n => by simp only [hK]; fun_prop
  have hK1 : ∀ n t, K n t ≤ 1 := fun n t => sinc_sq_le_one _
  have hK0 : ∀ n t, 0 ≤ K n t := fun n t => sq_nonneg _
  have hKint : ∀ n, Integrable (fun t => K n t * f t) := by
    intro n
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hKi := integrable_sinc_sq _ hQ
    have hb := uhat_bound (u := u)
    refine Integrable.mono' (g := fun t => K n t * (∫ x, ‖u x‖) ^ 2) (hKi.mul_const _)
      ((hKc n).mul hfc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 n t) (hf0 t))]
    refine mul_le_mul_of_nonneg_left ?_ (hK0 n t)
    simp only [hf]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  -- the weighted integrals converge to `2π ∫ ‖u‖²`
  have hL : Tendsto (fun n : ℕ => ∫ t, K n t * f t) atTop (𝓝 (2 * Real.pi * ∫ x, ‖u x‖ ^ 2)) := by
    have h := (rhs_tendsto hu hs).const_mul (2 * (Real.pi : ℂ))
    have h2 := (Complex.continuous_re.tendsto _).comp h
    simp only [Function.comp_def] at h2
    rw [show (2 * (Real.pi : ℂ) * ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ)) = ((2 * Real.pi * ∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re] at h2
    refine h2.congr fun n => ?_
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := weighted_identity hu hi _ hQ
    have e : ∀ t, ((Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t))
        = ((K n t * f t : ℝ) : ℂ) := by
      intro t; rw [Complex.mul_conj']; simp [hK, hf]
    simp_rw [e, integral_complex_ofReal] at this
    rw [← this]
    simp
  -- Fatou
  have hfin : Integrable f := by
    refine ⟨hfc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    have hfat := lintegral_liminf_le (μ := volume) (u := atTop)
      (f := fun n t => ENNReal.ofReal (K n t * f t))
      (fun n => ((hKc n).mul hfc).measurable.ennreal_ofReal)
    have e1 : ∀ t, liminf (fun n => ENNReal.ofReal (K n t * f t)) atTop = ENNReal.ofReal (f t) := by
      intro t
      refine Tendsto.liminf_eq ?_
      refine ENNReal.tendsto_ofReal ?_
      simpa using (sinc_weight_tendsto t).mul_const (f t)
    have e2 : ∀ n, ∫⁻ t, ENNReal.ofReal (K n t * f t) = ENNReal.ofReal (∫ t, K n t * f t) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hKint n)
        (Filter.Eventually.of_forall fun t => mul_nonneg (hK0 n t) (hf0 t))).symm
    simp_rw [e1, e2] at hfat
    have e3 : liminf (fun n : ℕ => ENNReal.ofReal (∫ t, K n t * f t)) atTop =
        ENNReal.ofReal (2 * Real.pi * ∫ x, ‖u x‖ ^ 2) :=
      Tendsto.liminf_eq (ENNReal.tendsto_ofReal hL)
    rw [e3] at hfat
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  have hD := tendsto_integral_of_dominated_convergence (μ := volume) f
    (fun n => ((hKc n).mul hfc).aestronglyMeasurable) hfin
    (fun n => Filter.Eventually.of_forall fun t => by
      show ‖K n t * f t‖ ≤ f t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 n t) (hf0 t))]
      exact mul_le_of_le_one_left (hf0 t) (hK1 n t))
    (Filter.Eventually.of_forall fun t => by
      simpa using (sinc_weight_tendsto t).mul_const (f t))
  exact tendsto_nhds_unique hD hL

end

/-- **T11**, Plancherel for continuous compactly supported functions, kernel `e^{-itx}`. -/
theorem T11_plancherel (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ∫ t, ‖∫ x, u x * Complex.exp (-(t * x : ℝ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∫ x, ‖u x‖ ^ 2 :=
  plancherel_core u hu hs

end E424
