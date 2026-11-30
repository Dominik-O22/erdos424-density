module

public import E424.DirichletError.Basic
public import E424.Tools.T7
public import E424.Tools.T8
public import E424.Tools.T9

@[expose] public section

/-!
# Lemma 32, auxiliary part 1: the weight `qw`, the scaled summand `HH`, its second derivative
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `gw v / v`, smooth with support in `[1,4]`. -/
noncomputable def qw (v : ℝ) : ℝ := gw v / v

theorem qw_eq_zero {v : ℝ} (h : v ≤ 1 ∨ 4 ≤ v) : qw v = 0 := by
  rw [qw, gw_eq_zero h, zero_div]

theorem qw_contDiff : ContDiff ℝ 2 qw := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw using qw_eq_zero (Or.inl (le_of_lt hw))
  · exact (gw_contDiff.contDiffAt.of_le (by norm_num)).div contDiffAt_id (by simp; linarith)

theorem qw_hasDerivAt (v : ℝ) : HasDerivAt qw (deriv qw v) v :=
  (qw_contDiff.differentiable (by norm_num) v).hasDerivAt

theorem qw'_contDiff : ContDiff ℝ 1 (deriv qw) := by
  have := qw_contDiff
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
  exact this.2.2

theorem qw'_hasDerivAt (v : ℝ) : HasDerivAt (deriv qw) (deriv (deriv qw) v) v :=
  (qw'_contDiff.differentiable (by norm_num) v).hasDerivAt

theorem qw_compact : HasCompactSupport qw :=
  HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact qw_eq_zero (hx.imp le_of_lt le_of_lt)

theorem qw_bound : ∃ B : ℝ, 0 < B ∧ ∀ v, |qw v| ≤ B ∧ |deriv qw v| ≤ B ∧ |deriv (deriv qw) v| ≤ B := by
  obtain ⟨b0, h0⟩ := qw_compact.exists_bound_of_continuous qw_contDiff.continuous
  obtain ⟨b1, h1⟩ := qw_compact.deriv.exists_bound_of_continuous qw'_contDiff.continuous
  obtain ⟨b2, h2⟩ := qw_compact.deriv.deriv.exists_bound_of_continuous
    (qw'_contDiff.continuous_deriv le_rfl)
  refine ⟨max 1 (max b0 (max b1 b2)), by positivity, fun v => ⟨?_, ?_, ?_⟩⟩
  · exact (h0 v).trans (by simp)
  · exact (h1 v).trans (by simp)
  · exact (h2 v).trans (by simp)

/-- Scaled summand of the Gram sum, `v = (y - j')/Y`, `κ = (j - j')/Y`. -/
noncomputable def HH (κ t t' v : ℝ) : ℂ :=
  ((qw (v - κ) * qw v : ℝ) : ℂ) *
    Complex.exp (((t' * Real.log v - t * Real.log (v - κ) : ℝ) : ℂ) * Complex.I)

theorem HH_eq_zero {κ t t' v : ℝ} (h : v ≤ 1 ∨ 4 ≤ v) : HH κ t t' v = 0 := by
  simp [HH, qw_eq_zero h]

theorem HH_compact (κ t t' : ℝ) : HasCompactSupport (HH κ t t') :=
  HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact HH_eq_zero (hx.imp le_of_lt le_of_lt)

theorem Q_contDiff (s : ℝ) : ContDiff ℝ 2 fun v : ℝ =>
    ((qw v : ℝ) : ℂ) * Complex.exp (((s * Real.log v : ℝ) : ℂ) * Complex.I) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw
    simp [qw_eq_zero (Or.inl (le_of_lt hw))]
  · have hv : v ≠ 0 := by linarith
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp v qw_contDiff.contDiffAt).mul ?_
    refine ContDiffAt.cexp (ContDiffAt.mul ?_ contDiffAt_const)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (contDiffAt_const.mul (Real.contDiffAt_log.2 hv))

theorem HH_contDiff (κ t t' : ℝ) : ContDiff ℝ 2 (HH κ t t') := by
  have h1 := (Q_contDiff (-t)).comp (contDiff_id.sub (contDiff_const (c := κ)))
  have h2 := h1.mul (Q_contDiff t')
  refine (congrArg (ContDiff ℝ 2) (funext fun v => ?_)).mpr h2
  simp only [HH, Function.comp, id]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Second derivative of `G e^{iφ}`. -/
theorem L32_second_bound {U : Set ℝ} (hU : IsOpen U) {G G1 G2 φ φ1 φ2 : ℝ → ℝ}
    (hG : ∀ x ∈ U, HasDerivAt G (G1 x) x) (hG1 : ∀ x ∈ U, HasDerivAt G1 (G2 x) x)
    (hφ : ∀ x ∈ U, HasDerivAt φ (φ1 x) x) (hφ1 : ∀ x ∈ U, HasDerivAt φ1 (φ2 x) x)
    {x : ℝ} (hx : x ∈ U) :
    ‖deriv (deriv fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) x‖ ≤
      |G2 x| + 2 * |G1 x| * |φ1 x| + |G x| * (|φ2 x| + |φ1 x| ^ 2) := by
  have hE : ∀ v ∈ U, HasDerivAt (fun v => Complex.exp ((φ v : ℂ) * Complex.I))
      (Complex.exp ((φ v : ℂ) * Complex.I) * ((φ1 v : ℂ) * Complex.I)) v := fun v hv =>
    (((hφ v hv).ofReal_comp).mul_const Complex.I).cexp
  have h1 : ∀ v ∈ U, HasDerivAt (fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I))
      (((G1 v : ℂ) + (G v : ℂ) * ((φ1 v : ℂ) * Complex.I)) *
        Complex.exp ((φ v : ℂ) * Complex.I)) v := fun v hv => by
    refine ((hG v hv).ofReal_comp.mul (hE v hv)).congr_deriv ?_
    ring
  have h2 : deriv (fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) =ᶠ[nhds x]
      fun v => ((G1 v : ℂ) + (G v : ℂ) * ((φ1 v : ℂ) * Complex.I)) *
        Complex.exp ((φ v : ℂ) * Complex.I) := by
    filter_upwards [hU.mem_nhds hx] with v hv using (h1 v hv).deriv
  have h3 := (((hG1 x hx).ofReal_comp.add ((hG x hx).ofReal_comp.mul
    ((hφ1 x hx).ofReal_comp.mul_const Complex.I))).mul (hE x hx))
  rw [h2.deriv_eq]
  refine (le_of_eq (congrArg norm (HasDerivAt.deriv h3))).trans ?_
  have hn : ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set E := Complex.exp ((φ x : ℂ) * Complex.I)
  have hrw : ((G2 x : ℂ) + ((G1 x : ℂ) * ((φ1 x : ℂ) * Complex.I) +
        (G x : ℂ) * ((φ2 x : ℂ) * Complex.I))) * E +
      ((G1 x : ℂ) + (G x : ℂ) * ((φ1 x : ℂ) * Complex.I)) * (E * ((φ1 x : ℂ) * Complex.I)) =
      ((G2 x : ℂ) + 2 * (G1 x : ℂ) * (φ1 x : ℂ) * Complex.I +
        (G x : ℂ) * ((φ2 x : ℂ) * Complex.I + (φ1 x : ℂ) ^ 2 * Complex.I ^ 2)) * E := by ring
  refine (le_of_eq (congrArg norm hrw)).trans ?_
  rw [norm_mul, hn, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · simp
  · simp
  · rw [norm_mul]
    refine mul_le_mul (by simp) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) (abs_nonneg _)

theorem L32_psi_deriv {κ t t' v : ℝ} (h1 : v ≠ 0) (h2 : v - κ ≠ 0) :
    HasDerivAt (fun v => t' * Real.log v - t * Real.log (v - κ)) (t' * v⁻¹ - t * (v - κ)⁻¹) v := by
  have := ((hasDerivAt_id v).sub_const κ).log h2
  refine (((Real.hasDerivAt_log h1).const_mul t').sub (this.const_mul t)).congr_deriv ?_
  simp [one_div]

theorem L32_psi_deriv2 {κ t t' v : ℝ} (h1 : v ≠ 0) (h2 : v - κ ≠ 0) :
    HasDerivAt (fun v => t' * v⁻¹ - t * (v - κ)⁻¹) (t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2) v := by
  have := ((hasDerivAt_id v).sub_const κ).fun_inv h2
  refine (((hasDerivAt_inv h1).const_mul t').sub (this.const_mul t)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The derivatives of the weight `qw (v - κ) qw v`. -/
theorem Gq_deriv (κ v : ℝ) : HasDerivAt (fun v => qw (v - κ) * qw v)
    (deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v) v :=
  ((qw_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw_hasDerivAt v)

theorem Gq_deriv2 (κ v : ℝ) :
    HasDerivAt (fun v => deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v)
    ((deriv (deriv qw) (v - κ) * qw v + deriv qw (v - κ) * deriv qw v) +
      (deriv qw (v - κ) * deriv qw v + qw (v - κ) * deriv (deriv qw) v)) v :=
  (((qw'_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw_hasDerivAt v)).add
    (((qw_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw'_hasDerivAt v))

theorem HH_deriv2_eq_zero {κ t t' v : ℝ} (h : v < 1 ∨ 4 < v) :
    deriv (deriv (HH κ t t')) v = 0 := by
  have hop : ∃ U : Set ℝ, IsOpen U ∧ v ∈ U ∧ ∀ w ∈ U, HH κ t t' w = 0 := by
    rcases h with h | h
    · exact ⟨Set.Iio 1, isOpen_Iio, h, fun w hw => HH_eq_zero (Or.inl (le_of_lt hw))⟩
    · exact ⟨Set.Ioi 4, isOpen_Ioi, h, fun w hw => HH_eq_zero (Or.inr (le_of_lt hw))⟩
  obtain ⟨U, hU, hv, hz⟩ := hop
  have h0 : HH κ t t' =ᶠ[nhds v] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hv] with w hw using hz w hw
  have h1 := h0.deriv.deriv_eq
  rw [h1]; simp

theorem HH_second : ∃ C > 0, ∀ κ t t' : ℝ, |κ| ≤ 1 / 4 → ∀ v,
    ‖deriv (deriv (HH κ t t')) v‖ ≤ C * (1 + |t' - t| + |t * κ|) ^ 2 := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  refine ⟨30 * B ^ 2, by positivity, fun κ t t' hκ v => ?_⟩
  rcases lt_or_ge v 1 with hv | hv
  · rw [HH_deriv2_eq_zero (Or.inl hv), norm_zero]; positivity
  have hκ' := abs_le.1 hκ
  have hb := L32_second_bound (U := Set.Ioi (3 / 4)) isOpen_Ioi
    (fun x _ => Gq_deriv κ x) (fun x _ => Gq_deriv2 κ x)
    (fun x hx => L32_psi_deriv (κ := κ) (t := t) (t' := t')
      (by rw [Set.mem_Ioi] at hx; linarith) (by rw [Set.mem_Ioi] at hx; linarith))
    (fun x hx => L32_psi_deriv2 (by rw [Set.mem_Ioi] at hx; linarith)
      (by rw [Set.mem_Ioi] at hx; linarith)) (x := v) (by rw [Set.mem_Ioi]; linarith)
  refine (show ‖deriv (deriv (HH κ t t')) v‖ ≤ _ from hb).trans ?_
  clear hb
  have ha0 : 0 ≤ v⁻¹ := by positivity
  have hb0 : 0 ≤ (v - κ)⁻¹ := inv_nonneg.2 (by linarith)
  have ha2 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have hb2 : (v - κ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hab : v⁻¹ - (v - κ)⁻¹ = -κ * v⁻¹ * (v - κ)⁻¹ := by
    have : v - κ ≠ 0 := by linarith
    have : v ≠ 0 := by linarith
    field_simp; ring
  set a := v⁻¹
  set b := (v - κ)⁻¹
  set u := t' - t with hu
  have e1 : t' * a - t * b = u * a - t * κ * (a * b) := by
    rw [hu]; linear_combination t * hab
  have e2 : t * b ^ 2 - t' * a ^ 2 = -(u * a ^ 2) + t * κ * (a * b * (a + b)) := by
    rw [hu]; linear_combination (-t * (a + b)) * hab
  have f1 : |t' * a - t * b| ≤ |u| + 2 * |t * κ| := by
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (t * κ), abs_of_nonneg ha0, abs_of_nonneg (mul_nonneg ha0 hb0)]
    have : a * b ≤ 2 := by nlinarith
    nlinarith [abs_nonneg u, abs_nonneg (t * κ)]
  have f2 : |t * b ^ 2 - t' * a ^ 2| ≤ |u| + 6 * |t * κ| := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul (t * κ), abs_of_nonneg (by positivity : 0 ≤ a ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ a * b * (a + b))]
    have h1 : a * b ≤ 2 := by nlinarith
    have h2 : a * b * (a + b) ≤ 6 := by nlinarith [mul_nonneg ha0 hb0]
    have h3 : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg u, abs_nonneg (t * κ)]
  have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
    rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
  obtain ⟨q0, q1, q2⟩ := hq v
  obtain ⟨p0, p1, p2⟩ := hq (v - κ)
  have g0 := pm _ _ p0 q0
  have g1 : |deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v| ≤ 2 * B ^ 2 :=
    (abs_add_le _ _).trans (by linarith [pm _ _ p1 q0, pm _ _ p0 q1])
  have g2 : |(deriv (deriv qw) (v - κ) * qw v + deriv qw (v - κ) * deriv qw v) +
      (deriv qw (v - κ) * deriv qw v + qw (v - κ) * deriv (deriv qw) v)| ≤ 4 * B ^ 2 :=
    (abs_add_le _ _).trans (by
      linarith [pm _ _ p2 q0, pm _ _ p1 q1, pm _ _ p0 q2,
        abs_add_le (deriv (deriv qw) (v - κ) * qw v) (deriv qw (v - κ) * deriv qw v),
        abs_add_le (deriv qw (v - κ) * deriv qw v) (qw (v - κ) * deriv (deriv qw) v)])
  set U := |u|
  set K := |t * κ|
  have hU : 0 ≤ U := abs_nonneg _
  have hK : 0 ≤ K := abs_nonneg _
  calc _ ≤ 4 * B ^ 2 + 2 * (2 * B ^ 2) * (U + 2 * K) + B ^ 2 * ((U + 6 * K) + (U + 2 * K) ^ 2) := by
        gcongr
    _ = B ^ 2 * (4 + 4 * (U + 2 * K) + (U + 6 * K) + (U + 2 * K) ^ 2) := by ring
    _ ≤ B ^ 2 * (30 * (1 + U + K) ^ 2) := by
        gcongr; nlinarith [mul_nonneg hU hK, sq_nonneg U, sq_nonneg K]
    _ = _ := by ring

/-- Riemann sums of a `C²` function with compact support, from T9. -/
theorem L32_riemann_sum (H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (hc : HasCompactSupport H)
    (Y s : ℝ) (hY : 0 < Y) :
    ‖(Y : ℂ)⁻¹ * ∑' n : ℤ, H (((n : ℝ) - s) / Y) - ∫ v, H v‖ ≤
      (Y ^ 2)⁻¹ * ∫ v, ‖deriv (deriv H) v‖ := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - s) / Y) (1 / Y) x := fun x =>
    ((hasDerivAt_id x).sub_const s).div_const Y
  have hH' : ContDiff ℝ 1 (deriv H) := by
    have := hH
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have d1 : deriv (fun x : ℝ => H ((x - s) / Y)) = fun x => (1 / Y : ℝ) • deriv H ((x - s) / Y) := by
    ext x
    exact ((hH.differentiable (by norm_num) _).hasDerivAt.scomp x (hl x)).deriv
  have d2 : deriv (deriv fun x : ℝ => H ((x - s) / Y)) =
      fun x => (1 / Y : ℝ) • (1 / Y : ℝ) • deriv (deriv H) ((x - s) / Y) := by
    rw [d1]
    ext x
    exact (((hH'.differentiable (by norm_num) _).hasDerivAt.scomp x (hl x)).const_smul (1 / Y : ℝ)).deriv
  have key := T9_euler_maclaurin (fun x => H ((x - s) / Y))
    (hH.comp ((contDiff_id.sub contDiff_const).div_const Y))
    (hc.comp_isClosedEmbedding (((Homeomorph.addRight (-s)).trans
      (Homeomorph.mulRight₀ Y⁻¹ (inv_ne_zero hY0))).isClosedEmbedding))
  have i1 : ∫ x : ℝ, H ((x - s) / Y) = (Y : ℂ) * ∫ v, H v := by
    rw [integral_sub_right_eq_self (fun x => H (x / Y)) s, Measure.integral_comp_div, abs_of_pos hY,
      Complex.real_smul]
  have i2 : ∫ x : ℝ, ‖deriv (deriv fun x : ℝ => H ((x - s) / Y)) x‖ =
      Y⁻¹ * ∫ v, ‖deriv (deriv H) v‖ := by
    rw [d2]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hY)]
    rw [integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun x => ‖deriv (deriv H) (x / Y)‖) s,
      Measure.integral_comp_div (fun x => ‖deriv (deriv H) x‖), abs_of_pos hY, smul_eq_mul]
    field_simp
  rw [i1, i2] at key
  have e : (Y : ℂ)⁻¹ * ∑' n : ℤ, H (((n : ℝ) - s) / Y) - ∫ v, H v =
      (Y : ℂ)⁻¹ * (∑' n : ℤ, H (((n : ℝ) - s) / Y) - (Y : ℂ) * ∫ v, H v) := by
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc _ ≤ Y⁻¹ * (Y⁻¹ * ∫ v, ‖deriv (deriv H) v‖) := by gcongr
    _ = _ := by ring

theorem HH_riemann : ∃ C > 0, ∀ κ t t' Y s : ℝ, |κ| ≤ 1 / 4 → 0 < Y →
    ‖(Y : ℂ)⁻¹ * ∑' n : ℤ, HH κ t t' (((n : ℝ) - s) / Y) - ∫ v, HH κ t t' v‖ ≤
      C * (Y ^ 2)⁻¹ * (1 + |t' - t| + |t * κ|) ^ 2 := by
  obtain ⟨C, hC, h⟩ := HH_second
  refine ⟨3 * C, by positivity, fun κ t t' Y s hκ hY => ?_⟩
  refine (L32_riemann_sum _ (HH_contDiff κ t t') (HH_compact κ t t') Y s hY).trans ?_
  have hI : ∫ v, ‖deriv (deriv (HH κ t t')) v‖ ≤ C * (1 + |t' - t| + |t * κ|) ^ 2 * 3 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc 1 4) (fun x hx => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rw [HH_deriv2_eq_zero hx, norm_zero])]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (1 : ℝ) 4)
      (f := fun v => ‖deriv (deriv (HH κ t t')) v‖) (C := C * (1 + |t' - t| + |t * κ|) ^ 2)
      (by simp) (fun x _ => by rw [norm_norm]; exact h κ t t' hκ x)
    refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
    norm_num [Measure.real]
  calc _ ≤ (Y ^ 2)⁻¹ * (C * (1 + |t' - t| + |t * κ|) ^ 2 * 3) := by gcongr
    _ = _ := by ring

end E424
