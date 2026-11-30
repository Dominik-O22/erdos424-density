module

public import E424.HighBand.L32Aux1

@[expose] public section

/-!
# Lemma 32, auxiliary part 2: the integral of `HH` (diagonal and off-diagonal) and the sum test
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `qw (e^x - κ) qw (e^x) e^x`. -/
noncomputable def GE (κ x : ℝ) : ℝ := qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x

theorem HH_integral (κ t t' : ℝ) : ∫ v, HH κ t t' v =
    ∫ x in (0 : ℝ)..Real.log 4, (GE κ x : ℂ) *
      Complex.exp (((t' * x - t * Real.log (Real.exp x - κ) : ℝ) : ℂ) * Complex.I) := by
  have h1 : ∫ v in (1 : ℝ)..4, HH κ t t' v = ∫ v, HH κ t t' v := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun v hv => ?_
    by_contra hc
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hc
    exact hv (HH_eq_zero (hc.imp id le_of_lt))
  have h2 := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := Real.log 4) (f := Real.exp)
    (f' := Real.exp) (g := HH κ t t') (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (HH_contDiff κ t t').continuous
  rw [Real.exp_zero, Real.exp_log (by norm_num)] at h2
  rw [← h1, ← h2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp, HH, GE, Real.log_exp, Complex.real_smul]
  push_cast
  ring

/-- Integration by L32_parts against `e^{iux}`. -/
theorem L32_parts (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (u : ℝ) :
    ((u : ℂ) * Complex.I) * ∫ x : ℝ, F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) =
      -∫ x : ℝ, deriv F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) * ((u : ℂ) * Complex.I)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul u).ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have cE : Continuous fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by fun_prop
  have cF := hF.continuous
  have cF' := hF.continuous_deriv le_rfl
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F) (u' := deriv F)
    (v := fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))
    (v' := fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) * ((u : ℂ) * Complex.I))
    (fun x _ => (hF.differentiable (by norm_num) x).hasDerivAt) (fun x _ => hE x)
    ((cF.mul (cE.mul continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((cF'.mul cE).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((cF.mul cE).integrable_of_hasCompactSupport hc.mul_right)
  rw [← key, ← integral_const_mul]
  congr 1; ext x; ring

theorem GE_contDiff (κ : ℝ) : ContDiff ℝ 2 (GE κ) := by
  unfold GE
  have he : ContDiff ℝ 2 Real.exp := Real.contDiff_exp
  exact ((qw_contDiff.comp (he.sub contDiff_const)).mul (qw_contDiff.comp he)).mul he

theorem GE_eq_zero {κ x : ℝ} (h : x ≤ 0 ∨ Real.log 4 ≤ x) : GE κ x = 0 := by
  have : qw (Real.exp x) = 0 := qw_eq_zero (h.imp Real.exp_le_one_iff.2 fun h =>
    (Real.log_le_iff_le_exp (by norm_num)).1 h)
  simp [GE, this]

theorem GE_compact (κ : ℝ) : HasCompactSupport fun x => (GE κ x : ℂ) :=
  HasCompactSupport.intro (K := Set.Icc 0 (Real.log 4)) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [GE_eq_zero (hx.imp le_of_lt le_of_lt), Complex.ofReal_zero]

/-- Diagonal case. -/
theorem L32_caseA : ∃ C > 0, ∀ t t' : ℝ, ‖∫ v, HH 0 t t' v‖ ≤ C / (1 + |t' - t|) ^ 2 := by
  have hc : ContDiff ℝ 2 fun x => (GE 0 x : ℂ) := Complex.ofRealCLM.contDiff.comp (GE_contDiff 0)
  set F : ℝ → ℂ := fun x => (GE 0 x : ℂ) with hFdef
  have hF' : ContDiff ℝ 1 (deriv F) := by
    have := hc
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have hk : HasCompactSupport F := GE_compact 0
  have hn : ∀ (f : ℝ → ℂ) (u : ℝ),
      ‖∫ x : ℝ, f x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∫ x, ‖f x‖ := fun f u => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  set M0 := ∫ x, ‖F x‖
  set M2 := ∫ x, ‖deriv (deriv F) x‖
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ => norm_nonneg _
  have hM2 : 0 ≤ M2 := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * (M0 + M2) + 1, by positivity, fun t t' => ?_⟩
  have hI : ∫ v, HH 0 t t' v =
      ∫ x : ℝ, F x * Complex.exp ((((t' - t) * x : ℝ) : ℂ) * Complex.I) := by
    rw [HH_integral, ← intervalIntegral.integral_eq_integral_of_support_subset (a := 0)
      (b := Real.log 4)]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sub_zero, Real.log_exp, hFdef, sub_mul]
    · intro x hx
      by_contra hcon
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hcon
      exact hx (by simp [hFdef, GE_eq_zero (hcon.imp id le_of_lt)])
  rw [hI]
  set u := t' - t
  have p1 := L32_parts F (hc.of_le (by norm_num)) hk u
  have p2 := L32_parts (deriv F) hF' hk.deriv u
  set I0 := ∫ x : ℝ, F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
  have b0 : ‖I0‖ ≤ M0 := hn F u
  have b2 : u ^ 2 * ‖I0‖ ≤ M2 := by
    have e : ((u : ℂ) * Complex.I) * (((u : ℂ) * Complex.I) * I0) =
        ∫ x : ℝ, deriv (deriv F) x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
      rw [p1, mul_neg, p2, neg_neg]
    have := hn (deriv (deriv F)) u
    rw [← e] at this
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at this
    rw [← mul_assoc, ← sq, sq_abs] at this
    exact this
  rw [le_div_iff₀ (by positivity)]
  have h3 : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by
    nlinarith [sq_abs u, sq_nonneg (1 - |u|)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg I0)]

/-- Off-diagonal case. -/
theorem L32_caseB : ∃ C > 0, ∀ κ t t' : ℝ, |κ| ≤ 1 / 4 → 0 < t * κ →
    ‖∫ v, HH κ t t' v‖ ≤ C / Real.sqrt (t * κ) := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  obtain ⟨C, hC, hT⟩ := T8_second_derivative_integral
  refine ⟨C * (4 * B ^ 2 + 36 * B ^ 2 * Real.log 4) * 5, by positivity, fun κ t t' hκ htκ => ?_⟩
  have hκ' := abs_le.1 hκ
  have hl : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hx : ∀ x ∈ Set.Icc 0 (Real.log 4), 1 ≤ Real.exp x ∧ Real.exp x ≤ 4 := fun x hx =>
    ⟨Real.one_le_exp hx.1, (Real.le_log_iff_exp_le (by norm_num)).1 hx.2⟩
  have hne : ∀ x ∈ Set.Icc 0 (Real.log 4), 0 < Real.exp x - κ := fun x h => by
    linarith [(hx x h).1]
  rw [HH_integral]
  have key := hT 0 (Real.log 4) (t * κ / 25) (4 * B ^ 2) (36 * B ^ 2)
    (fun x => t' * x - t * Real.log (Real.exp x - κ))
    (fun x => t' - t * (Real.exp x / (Real.exp x - κ)))
    (fun x => t * κ * (Real.exp x / (Real.exp x - κ) ^ 2))
    (GE κ)
    (fun x => (deriv qw (Real.exp x - κ) * Real.exp x * qw (Real.exp x) +
      qw (Real.exp x - κ) * (deriv qw (Real.exp x) * Real.exp x)) * Real.exp x +
      qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x)
    hl (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · refine key.trans ?_
    rw [Real.sqrt_div htκ.le, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [sub_zero]
    apply le_of_eq
    field_simp
  · intro x hxI
    have hn := (hne x hxI).ne'
    have hd : HasDerivAt (fun x => Real.exp x - κ) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const κ
    refine ⟨?_, ?_, ?_⟩
    · refine (((hasDerivAt_id x).const_mul t').sub ((hd.log hn).const_mul t)).congr_deriv ?_
      simp
    · refine ((((Real.hasDerivAt_exp x).div hd hn).const_mul t).const_sub t').congr_deriv ?_
      field_simp
      ring
    · have h1 : 1 / 25 ≤ Real.exp x / (Real.exp x - κ) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by have := hne x hxI; positivity)]
        nlinarith [hx x hxI, hne x hxI]
      calc t * κ / 25 = t * κ * (1 / 25) := by ring
        _ ≤ _ := by gcongr
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hxI
    have := hne x hxI
    positivity
  · intro x hxI
    have hd : HasDerivAt (fun x => Real.exp x - κ) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const κ
    obtain ⟨e1, e4⟩ := hx x hxI
    have e0 := Real.exp_pos x
    have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
    obtain ⟨q0, q1, -⟩ := hq (Real.exp x)
    obtain ⟨p0, p1, -⟩ := hq (Real.exp x - κ)
    refine ⟨?_, ?_, ?_⟩
    · exact (((qw_hasDerivAt _).comp x hd).mul ((qw_hasDerivAt _).comp x (Real.hasDerivAt_exp x))).mul
        (Real.hasDerivAt_exp x)
    · rw [GE, abs_mul, abs_of_pos e0]
      nlinarith [pm _ _ p0 q0, abs_nonneg (qw (Real.exp x - κ) * qw (Real.exp x))]
    · have r1 := pm _ _ p1 q0
      have r2 := pm _ _ p0 q1
      have r3 := pm _ _ p0 q0
      have e : (deriv qw (Real.exp x - κ) * Real.exp x * qw (Real.exp x) +
          qw (Real.exp x - κ) * (deriv qw (Real.exp x) * Real.exp x)) * Real.exp x +
          qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x =
          (deriv qw (Real.exp x - κ) * qw (Real.exp x) + qw (Real.exp x - κ) * deriv qw (Real.exp x)) *
            Real.exp x ^ 2 + qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul _ (Real.exp x), abs_of_pos e0,
        abs_of_nonneg (by positivity : 0 ≤ Real.exp x ^ 2)]
      have r4 := (abs_add_le (deriv qw (Real.exp x - κ) * qw (Real.exp x))
        (qw (Real.exp x - κ) * deriv qw (Real.exp x))).trans (add_le_add r1 r2)
      have s1 : Real.exp x ^ 2 ≤ 16 := by nlinarith
      calc _ ≤ (B ^ 2 + B ^ 2) * 16 + B ^ 2 * 4 := by gcongr
        _ = _ := by ring
  · have c := qw_contDiff.continuous
    have c' := qw'_contDiff.continuous
    exact Continuous.continuousOn (by fun_prop)

theorem L32_psi2_bounds {κ t t' v : ℝ} (hκ : |κ| ≤ 1 / 4) (h1 : 3 / 4 ≤ v) (h2 : v ≤ 5)
    (hκt : 800 * |t * κ| ≤ t - t') :
    (t - t') / 50 ≤ t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2 ∧
      t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2 ≤ 2 * (t - t') := by
  have hκ' := abs_le.1 hκ
  have ha0 : 0 ≤ v⁻¹ := inv_nonneg.2 (by linarith)
  have hb0 : 0 ≤ (v - κ)⁻¹ := inv_nonneg.2 (by linarith)
  have ha2 : v⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have ha5 : 1 / 5 ≤ v⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hb2 : (v - κ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hab : v⁻¹ - (v - κ)⁻¹ = -κ * v⁻¹ * (v - κ)⁻¹ := by
    have : v ≠ 0 := by linarith
    have : v - κ ≠ 0 := by linarith
    field_simp; ring
  generalize v⁻¹ = a at *
  generalize (v - κ)⁻¹ = b at *
  have e2 : t * b ^ 2 - t' * a ^ 2 = (t - t') * a ^ 2 + t * κ * (a * b * (a + b)) := by
    linear_combination (-t * (a + b)) * hab
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h3 : |t * κ * (a * b * (a + b))| ≤ |t * κ| * 9 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * b * (a + b))]
    have : a * b ≤ 8 / 3 := by nlinarith
    have : a * b * (a + b) ≤ 9 := by nlinarith
    gcongr
  have h4 := abs_le.1 h3
  have a1 : 1 / 25 ≤ a ^ 2 := by nlinarith
  have a2 : a ^ 2 ≤ 16 / 9 := by nlinarith
  have hu : 0 ≤ t - t' := le_trans (by positivity) hκt
  have m1 := mul_le_mul_of_nonneg_left a1 hu
  have m2 := mul_le_mul_of_nonneg_left a2 hu
  rw [e2]
  constructor <;> linarith [h4.1, h4.2]

/-- Large difference: van der Corput. -/
theorem L32_caseC : ∃ C > 0, ∀ κ t t' Y s : ℝ, |κ| ≤ 1 / 4 → 1 ≤ Y → 0 ≤ s → s ≤ Y / 4 →
    t' < t → 800 * |t * κ| ≤ t - t' → t - t' ≤ Y ^ 2 →
    ‖∑ n ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((n : ℝ) - s) / Y)‖ ≤
      C * (Real.sqrt (t - t') + Y / Real.sqrt (t - t')) := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  obtain ⟨C, hC, hT⟩ := T7_second_derivative_sum
  refine ⟨C * 100 * (9 * B ^ 2) * 20, by positivity, fun κ t t' Y s hκ hY hs hsY htt hκt hu => ?_⟩
  have hκ' := abs_le.1 hκ
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < t - t' := by linarith
  have hπ := Real.pi_pos
  set w := Real.sqrt (100 * Real.pi) with hw
  have hw2 : w ^ 2 = 100 * Real.pi := Real.sq_sqrt (by positivity)
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw1 : 1 ≤ w := by nlinarith [Real.pi_gt_three]
  have hw20 : w ≤ 20 := by nlinarith [Real.pi_lt_four]
  set r := Real.sqrt (t - t') with hr
  have hr2 : r ^ 2 = t - t' := Real.sq_sqrt hu0.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hu0
  have hlam : Real.sqrt ((t - t') / (100 * Real.pi * Y ^ 2)) = r / (w * Y) := by
    rw [Real.sqrt_div hu0.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hY0.le]
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - s) / Y) (1 / Y) x := fun x =>
    ((hasDerivAt_id x).sub_const s).div_const Y
  have hv : ∀ x ∈ Set.Icc Y (5 * Y), 3 / 4 ≤ (x - s) / Y ∧ (x - s) / Y ≤ 5 := fun x hx =>
    ⟨by rw [le_div_iff₀ hY0]; linarith [hx.1], by rw [div_le_iff₀ hY0]; linarith [hx.2]⟩
  have key := hT Y (5 * Y) ((t - t') / (100 * Real.pi * Y ^ 2)) 100 (B ^ 2) (2 * B ^ 2 / Y)
    (fun x => (t' * Real.log ((x - s) / Y) - t * Real.log ((x - s) / Y - κ)) / (2 * Real.pi))
    (fun x => (t' * ((x - s) / Y)⁻¹ - t * ((x - s) / Y - κ)⁻¹) * (1 / Y) / (2 * Real.pi))
    (fun x => (t * (((x - s) / Y - κ)⁻¹) ^ 2 - t' * (((x - s) / Y)⁻¹) ^ 2) * (1 / Y) * (1 / Y) /
      (2 * Real.pi))
    (fun x => qw ((x - s) / Y - κ) * qw ((x - s) / Y))
    (fun x => (deriv qw ((x - s) / Y - κ) * qw ((x - s) / Y) +
      qw ((x - s) / Y - κ) * deriv qw ((x - s) / Y)) * (1 / Y))
    hY0.le (by linarith) (by positivity) ?_ (by norm_num) (by positivity) (by positivity) ?_ ?_
  · have e : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((n : ℝ) - s) / Y) =
        ((qw (((n : ℝ) - s) / Y - κ) * qw (((n : ℝ) - s) / Y) : ℝ) : ℂ) *
        ee ((t' * Real.log (((n : ℝ) - s) / Y) - t * Real.log (((n : ℝ) - s) / Y - κ)) /
          (2 * Real.pi)) := fun n _ => by
      rw [HH, ee, mul_div_cancel₀ _ (by positivity)]
    rw [sum_congr rfl e]
    refine key.trans ?_
    rw [hlam]
    have e1 : B ^ 2 + 2 * B ^ 2 / Y * (5 * Y - Y) = 9 * B ^ 2 := by field_simp; ring
    have e2 : 1 / (r / (w * Y)) = w * (Y / r) := by field_simp
    have e3 : (5 * Y - Y) * (r / (w * Y)) = 4 * r / w := by field_simp; ring
    rw [e1, e2, e3, mul_assoc (C * 100 * (9 * B ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 4 * r / w ≤ 20 * r := by
      rw [div_le_iff₀ hw0]; nlinarith
    have h5 : w * (Y / r) ≤ 20 * (Y / r) := by gcongr
    linarith
  · rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three, sq_nonneg Y]
  · intro x hx
    obtain ⟨h1, h2⟩ := hv x hx
    have n1 : (x - s) / Y ≠ 0 := by linarith
    have n2 : (x - s) / Y - κ ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact ((L32_psi_deriv n1 n2).comp x (hl x)).div_const _
    · exact (((L32_psi_deriv2 n1 n2).comp x (hl x)).mul_const _).div_const _
    · obtain ⟨l1, l2⟩ := L32_psi2_bounds hκ h1 h2 hκt
      constructor
      · calc (t - t') / (100 * Real.pi * Y ^ 2) = (t - t') / 50 * (1 / Y) * (1 / Y) / (2 * Real.pi) := by
              field_simp; ring
          _ ≤ _ := by gcongr
      · calc _ ≤ 2 * (t - t') * (1 / Y) * (1 / Y) / (2 * Real.pi) := by gcongr
          _ = 100 * ((t - t') / (100 * Real.pi * Y ^ 2)) := by field_simp
  · intro x hx
    have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
    obtain ⟨q0, q1, -⟩ := hq ((x - s) / Y)
    obtain ⟨p0, p1, -⟩ := hq ((x - s) / Y - κ)
    refine ⟨(Gq_deriv κ _).comp x (hl x), pm _ _ p0 q0, ?_⟩
    rw [abs_mul, abs_of_pos (one_div_pos.2 hY0), mul_one_div]
    have := (abs_add_le (deriv qw ((x - s) / Y - κ) * qw ((x - s) / Y))
      (qw ((x - s) / Y - κ) * deriv qw ((x - s) / Y))).trans (add_le_add (pm _ _ p1 q0) (pm _ _ p0 q1))
    gcongr
    linarith

end E424
