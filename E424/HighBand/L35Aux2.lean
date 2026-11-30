module

public import E424.HighBand.L35Aux1

@[expose] public section

/-!
# Lemma 35, part 2: the Fourier side
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424.Sm35

/-- Coefficients of `Fp N`. -/
noncomputable def cf (N : ℝ) (n : ℕ) : ℝ := gw (n / N) * F n / n

/-- `∑ gw(n/N) F(n)/n ψ_r(x - log n)`. -/
noncomputable def Sm (N r x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊4 * N⌋₊, cf N n * tri r (x - Real.log n)

theorem cf_nonneg (N : ℝ) (n : ℕ) : 0 ≤ cf N n :=
  div_nonneg (mul_nonneg (gw_nonneg _) (F_nonneg n)) n.cast_nonneg

theorem cf_le (N : ℝ) (n : ℕ) : cf N n ≤ 1 / n := by
  unfold cf
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  nlinarith [gw_nonneg (n / N), gw_le_one (n / N), F_nonneg n, F_le_one n]

theorem cf_eq_zero {N : ℝ} (hN : 0 < N) {n : ℕ} (h : (n : ℝ) ≤ N ∨ 4 * N ≤ n) : cf N n = 0 := by
  unfold cf
  rw [gw_eq_zero, zero_mul, zero_div]
  rcases h with h | h
  · exact Or.inl ((div_le_one hN).mpr h)
  · exact Or.inr ((le_div_iff₀ hN).mpr h)

theorem hasCompactSupport_tri {r : ℝ} (hr : 0 < r) (a : ℝ) :
    HasCompactSupport fun x => tri r (x - a) := by
  refine HasCompactSupport.intro (K := Set.Icc (a - 1 / r) (a + 1 / r)) isCompact_Icc fun x hx => ?_
  refine tri_eq_zero hr ?_
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact hx ⟨by linarith, by linarith⟩

theorem continuous_Sm (N r : ℝ) : Continuous (Sm N r) := by
  unfold Sm
  exact continuous_finsetSum _ fun n _ => continuous_const.mul ((continuous_tri r).comp (by fun_prop))

theorem hasCompactSupport_Sm {r : ℝ} (N : ℝ) (hr : 0 < r) : HasCompactSupport (Sm N r) := by
  unfold Sm
  induction Icc 1 ⌊4 * N⌋₊ using Finset.induction_on with
  | empty => simp only [sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
      simp only [sum_insert ha]
      exact ((hasCompactSupport_tri hr _).mul_left).add ih

theorem ft_shift {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    ∫ x, (tri r (x - a) : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 : ℝ) : ℂ) * Complex.exp (-(t * a : ℝ) * Complex.I) := by
  rw [← T11_fourier_tri r t hr, ← integral_mul_const]
  rw [← integral_sub_right_eq_self (fun x => (tri r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) *
    Complex.exp (-(t * a : ℝ) * Complex.I)) a]
  congr 1
  funext x
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem ft_Sm {r : ℝ} (hr : 0 < r) (N t : ℝ) :
    ∫ x, (Sm N r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 : ℝ) : ℂ) * Fp N t := by
  have e : ∀ x, (Sm N r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ∑ n ∈ Icc 1 ⌊4 * N⌋₊, (cf N n : ℂ) * ((tri r (x - Real.log n) : ℂ) *
        Complex.exp (-(t * x : ℝ) * Complex.I)) := by
    intro x
    unfold Sm
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by ring
  simp_rw [e]
  rw [integral_finsetSum]
  · unfold Fp
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, ft_shift hr]
    unfold nit cf
    ring
  · intro n _
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.mul ?_ (by fun_prop)
      exact Complex.continuous_ofReal.comp ((continuous_tri r).comp (by fun_prop))
    · exact ((hasCompactSupport_tri hr _).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)).mul_right

/-- Plancherel for the difference of two smoothings. -/
theorem plancherel_Sm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (N : ℝ) :
    ∫ t, (Real.sinc (t / (2 * r)) ^ 2 - Real.sinc (t / (2 * s)) ^ 2) ^ 2 * ‖Fp N t‖ ^ 2 =
      2 * Real.pi * ∫ x, (Sm N r x - Sm N s x) ^ 2 := by
  have hc : ∀ q, Continuous fun x => (Sm N q x : ℂ) := fun q =>
    Complex.continuous_ofReal.comp (continuous_Sm N q)
  have hcs : ∀ q, 0 < q → HasCompactSupport fun x => (Sm N q x : ℂ) := fun q hq =>
    (hasCompactSupport_Sm N hq).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have h := T11_plancherel (fun x => (Sm N r x : ℂ) - (Sm N s x : ℂ)) ((hc r).sub (hc s))
    ((hcs r hr).sub (hcs s hs))
  have e1 : ∀ x, ‖(Sm N r x : ℂ) - (Sm N s x : ℂ)‖ ^ 2 = (Sm N r x - Sm N s x) ^ 2 := by
    intro x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ t : ℝ, ∫ x, ((Sm N r x : ℂ) - (Sm N s x : ℂ)) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 - Real.sinc (t / (2 * s)) ^ 2 : ℝ) : ℂ) * Fp N t := by
    intro t
    simp_rw [sub_mul]
    rw [integral_sub, ft_Sm hr, ft_Sm hs]
    · push_cast; ring
    · exact ((hc r).mul (by fun_prop)).integrable_of_hasCompactSupport (hcs r hr).mul_right
    · exact ((hc s).mul (by fun_prop)).integrable_of_hasCompactSupport (hcs s hs).mul_right
  simp_rw [e1, e2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- T4 for `Fp N`. -/
theorem mean_Fp : ∃ K > 0, ∀ N T : ℝ, 1 ≤ N → 0 ≤ T →
    ∫ t in Set.Icc (-T) T, ‖Fp N t‖ ^ 2 ≤ K * ((T + N) / N) := by
  obtain ⟨C, hC, h⟩ := T4_mean_value
  refine ⟨4 * C, by positivity, fun N T hN hT => ?_⟩
  have hN0 : 0 < N := by linarith
  set s := (Icc 1 ⌊4 * N⌋₊).filter fun n : ℕ => N ≤ n ∧ (n : ℝ) ≤ 4 * N with hs
  have e : ∀ t, Fp N t = ∑ n ∈ s, (cf N n : ℂ) * nit n t := by
    intro t
    unfold Fp
    symm
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    have : cf N n = 0 := by
      refine cf_eq_zero hN0 ?_
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact hn' (mem_filter.mpr ⟨hn, hc.1.le, hc.2.le⟩)
    rw [this]; simp
  have h1 := h N T hN hT s (fun n => (cf N n : ℂ)) (fun n hn => by
    have := (mem_filter.mp hn).2
    exact ⟨this.1, by linarith⟩)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
  simp_rw [e]
  refine h1.trans ?_
  have h2 : ∑ n ∈ s, ‖(cf N n : ℂ)‖ ^ 2 ≤ 4 * N * (1 / N ^ 2) := by
    have : ∀ n ∈ s, ‖(cf N n : ℂ)‖ ^ 2 ≤ 1 / N ^ 2 := by
      intro n hn
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, ← inv_pow]
      refine pow_le_pow_left₀ (cf_nonneg N n) ((cf_le N n).trans ?_) 2
      rw [← one_div]
      exact one_div_le_one_div_of_le hN0 (mem_filter.mp hn).2.1
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := card_le (M := ⌊4 * N⌋₊) (a := N) (b := 4 * N) (by linarith)
    linarith
  calc _ ≤ C * (T + N) * (4 * N * (1 / N ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- From bounds on `[-R, R]` to a bound on `ℝ`. -/
theorem integral_le_of_forall {f : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (h : ∀ J : ℕ, ∫ t in Set.Icc (-(2 ^ J * T)) (2 ^ J * T), f t ≤ B) : ∫ t, f t ≤ B := by
  by_cases hf : Integrable f
  · have ht : Filter.Tendsto (fun J : ℕ => 2 ^ J * T) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hT
    have := intervalIntegral_tendsto_integral hf (Filter.tendsto_neg_atTop_atBot.comp ht) ht
    refine le_of_tendsto' this fun J => ?_
    have hJ : -(2 ^ J * T) ≤ 2 ^ J * T := by
      have : 0 < 2 ^ J * T := by positivity
      linarith
    change ∫ t in (-(2 ^ J * T))..(2 ^ J * T), f t ≤ B
    rw [intervalIntegral.integral_of_le hJ, ← integral_Icc_eq_integral_Ioc]
    exact h J
  · rw [integral_undef hf]; exact hB

theorem sinc_sq_le {t r : ℝ} (ht : t ≠ 0) (hr : 0 < r) :
    Real.sinc (t / (2 * r)) ^ 2 ≤ 4 * (r / |t|) ^ 2 := by
  have h0 : t / (2 * r) ≠ 0 := div_ne_zero ht (by positivity)
  rw [Real.sinc_of_ne_zero h0, div_pow (Real.sin _), div_pow r]
  have h1 : 0 < |t| := abs_pos.mpr ht
  have h2 : (t / (2 * r)) ^ 2 = |t| ^ 2 / (4 * r ^ 2) := by rw [div_pow, sq_abs]; ring
  rw [h2]
  calc Real.sin (t / (2 * r)) ^ 2 / (|t| ^ 2 / (4 * r ^ 2)) ≤ 1 / (|t| ^ 2 / (4 * r ^ 2)) := by
        gcongr; exact Real.sin_sq_le_one _
    _ = _ := by field_simp

theorem dyadic {T y : ℝ} (h : T < y) : ∀ J : ℕ, y ≤ 2 ^ J * T →
    ∃ j < J, 2 ^ j * T < y ∧ y ≤ 2 ^ (j + 1) * T := by
  intro J
  induction J with
  | zero => intro hy; simp at hy; linarith
  | succ J ih =>
      intro hy
      by_cases hc : y ≤ 2 ^ J * T
      · obtain ⟨j, hj, h1⟩ := ih hc; exact ⟨j, by omega, h1⟩
      · exact ⟨J, by omega, not_le.mp hc, hy⟩

/-- The three ranges of `t`. -/
theorem weight_bound : ∃ K > 0, ∀ N T1 T0 q Q : ℝ, 1 ≤ N → 0 ≤ T1 → T1 ≤ N → 0 < T0 → T0 ≤ N →
    0 < Q → Q ≤ q →
    ∫ t, (Real.sinc (t / (2 * q)) ^ 2 - Real.sinc (t / (2 * Q)) ^ 2) ^ 2 * ‖Fp N t‖ ^ 2 ≤
      K * ((T1 / Q) ^ 2 + (q / T0) ^ 4) + ∫ t in {t : ℝ | T1 ≤ |t| ∧ |t| ≤ T0}, ‖Fp N t‖ ^ 2 := by
  obtain ⟨K, hK, hm⟩ := mean_Fp
  refine ⟨2 * K + 16 * K * 8, by positivity, fun N T1 T0 q Q hN hT1 hT1N hT0 hT0N hQ hQq => ?_⟩
  have hq : 0 < q := hQ.trans_le hQq
  have hN0 : 0 < N := by linarith
  set G : ℝ → ℝ := fun t => ‖Fp N t‖ ^ 2 with hG
  have hGc : Continuous G := ((continuous_Fp N).norm).pow 2
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  set w : ℝ → ℝ := fun t => Real.sinc (t / (2 * q)) ^ 2 - Real.sinc (t / (2 * Q)) ^ 2 with hw
  have hsc : ∀ r t : ℝ, 0 ≤ 1 - Real.sinc (t / (2 * r)) ^ 2 ∧
      1 - Real.sinc (t / (2 * r)) ^ 2 ≤ min 1 |t / r| := by
    intro r t
    have := T11_sinc (t / r)
    rwa [div_div, mul_comm r 2] at this
  have hw1 : ∀ t, w t ^ 2 ≤ 1 := by
    intro t
    have a := hsc q t
    have b := hsc Q t
    have a' := sq_nonneg (Real.sinc (t / (2 * q)))
    have b' := sq_nonneg (Real.sinc (t / (2 * Q)))
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> simp only [hw] <;> linarith
  have hwlow : ∀ t, |t| ≤ T1 → w t ^ 2 ≤ (T1 / Q) ^ 2 := by
    intro t ht
    have a := hsc q t
    have b := hsc Q t
    have hd : ∀ r, Q ≤ r → min 1 |t / r| ≤ T1 / Q := by
      intro r hr
      refine (min_le_right _ _).trans ?_
      rw [abs_div, abs_of_pos (hQ.trans_le hr)]
      gcongr
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    have := hd q hQq
    have := hd Q le_rfl
    constructor <;> simp only [hw] <;> linarith
  have hwhigh : ∀ t, t ≠ 0 → w t ^ 2 ≤ 16 * (q / |t|) ^ 4 := by
    intro t ht
    have a := sinc_sq_le ht hq
    have b := sinc_sq_le ht hQ
    have a' := sq_nonneg (Real.sinc (t / (2 * q)))
    have b' := sq_nonneg (Real.sinc (t / (2 * Q)))
    have c : 4 * (Q / |t|) ^ 2 ≤ 4 * (q / |t|) ^ 2 := by gcongr
    have e : 16 * (q / |t|) ^ 4 = (4 * (q / |t|) ^ 2) ^ 2 := by ring
    rw [e, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> simp only [hw] <;> linarith
  set Bd : Set ℝ := {t : ℝ | T1 ≤ |t| ∧ |t| ≤ T0} with hBd
  have hBdc : IsCompact Bd := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · exact (Metric.isBounded_Icc (-T0) T0).subset fun t ht => abs_le.mp ht.2
  have hind : ∀ S : Set ℝ, IsCompact S → Integrable (S.indicator G) := fun S hS =>
    (integrable_indicator_iff hS.measurableSet).mpr (hGc.continuousOn.integrableOn_compact hS)
  set Ij : ℕ → Set ℝ := fun j => Set.Icc (-(2 ^ (j + 1) * T0)) (2 ^ (j + 1) * T0) with hIj
  have hint0 : 0 ≤ ∫ t in Bd, G t := integral_nonneg fun t => hG0 t
  refine integral_le_of_forall (T := T0) hT0 (by positivity) fun J => ?_
  set H : ℝ → ℝ := fun t => (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t + Bd.indicator G t +
    ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (Ij j).indicator G t with hH
  have hHi : Integrable H := by
    refine (((hind _ isCompact_Icc).const_mul _).add (hind _ hBdc)).add ?_
    exact integrable_finsetSum _ fun j _ => (hind _ isCompact_Icc).const_mul _
  have hi0 : ∀ (S : Set ℝ) t, 0 ≤ S.indicator G t := fun S t => Set.indicator_nonneg (fun t _ => hG0 t) t
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (hi0 _ _)) (hi0 _ _)) ?_
    exact sum_nonneg fun j _ => mul_nonneg (by positivity) (hi0 _ _)
  have hpt : ∀ t ∈ Set.Icc (-(2 ^ J * T0)) (2 ^ J * T0), w t ^ 2 * G t ≤ H t := by
    intro t ht
    have ht' : |t| ≤ 2 ^ J * T0 := abs_le.mpr ht
    have p1 : 0 ≤ (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t := mul_nonneg (by positivity) (hi0 _ _)
    have p2 := hi0 Bd t
    have p3 : ∀ j ∈ range J, 0 ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (Ij j).indicator G t :=
      fun j _ => mul_nonneg (by positivity) (hi0 _ _)
    by_cases c1 : |t| ≤ T1
    · have : (Set.Icc (-T1) T1).indicator G t = G t := Set.indicator_of_mem (show t ∈ Set.Icc (-T1) T1 from abs_le.mp c1) G
      have h1 : w t ^ 2 * G t ≤ (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t := by
        rw [this]; exact mul_le_mul_of_nonneg_right (hwlow t c1) (hG0 t)
      have := sum_nonneg p3
      simp only [hH]; linarith
    rw [not_le] at c1
    by_cases c2 : |t| ≤ T0
    · have : Bd.indicator G t = G t := Set.indicator_of_mem (show t ∈ Bd from ⟨c1.le, c2⟩) G
      have h1 : w t ^ 2 * G t ≤ Bd.indicator G t := by
        rw [this]; have := hG0 t; have := hw1 t; nlinarith
      have := sum_nonneg p3
      simp only [hH]; linarith
    rw [not_le] at c2
    obtain ⟨j, hj, h1, h2⟩ := dyadic c2 J ht'
    have h3 := single_le_sum p3 (mem_range.mpr hj)
    have : (Ij j).indicator G t = G t := Set.indicator_of_mem (show t ∈ Ij j from abs_le.mp h2) G
    rw [this] at h3
    have hne : t ≠ 0 := by
      rintro rfl; rw [abs_zero] at c2; linarith
    have h4 : w t ^ 2 ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j := by
      refine (hwhigh t hne).trans ?_
      have : (q / |t|) ^ 4 ≤ (q / (2 ^ j * T0)) ^ 4 := by gcongr
      calc 16 * (q / |t|) ^ 4 ≤ 16 * (q / (2 ^ j * T0)) ^ 4 := by gcongr
        _ = 16 * (q / T0) ^ 4 * (1 / 16) ^ j := by
          have e16 : (16 : ℝ) ^ j = (2 ^ j) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow 1, one_pow, e16]; field_simp
    have h5 : w t ^ 2 * G t ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * G t :=
      mul_le_mul_of_nonneg_right h4 (hG0 t)
    simp only [hH]; linarith
  have hfin : ∫ t in Set.Icc (-(2 ^ J * T0)) (2 ^ J * T0), w t ^ 2 * G t ≤ ∫ t, H t := by
    have hwc : Continuous fun t => w t ^ 2 * G t := by
      have : Continuous Real.sinc := Real.continuous_sinc
      simp only [hw]; fun_prop
    refine (setIntegral_mono_on (hwc.continuousOn.integrableOn_compact isCompact_Icc) hHi.integrableOn
      measurableSet_Icc hpt).trans ?_
    exact setIntegral_le_integral hHi (Filter.Eventually.of_forall hH0)
  refine hfin.trans ?_
  have hH_int : ∫ t, H t = (T1 / Q) ^ 2 * (∫ t in Set.Icc (-T1) T1, G t) + (∫ t in Bd, G t) +
      ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * ∫ t in Ij j, G t := by
    simp only [hH]
    rw [integral_add, integral_add, integral_const_mul, integral_indicator measurableSet_Icc,
      integral_indicator hBdc.measurableSet, integral_finsetSum]
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator measurableSet_Icc]
    · exact fun j _ => (hind _ isCompact_Icc).const_mul _
    · exact (hind _ isCompact_Icc).const_mul _
    · exact hind _ hBdc
    · exact ((hind _ isCompact_Icc).const_mul _).add (hind _ hBdc)
    · exact integrable_finsetSum _ fun j _ => (hind _ isCompact_Icc).const_mul _
  rw [hH_int]
  have b1 : ∫ t in Set.Icc (-T1) T1, G t ≤ 2 * K := by
    refine (hm N T1 hN hT1).trans ?_
    have : (T1 + N) / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
    nlinarith
  have b2 : ∀ j, ∫ t in Ij j, G t ≤ K * (4 * 2 ^ j) := by
    intro j
    refine (hm N (2 ^ (j + 1) * T0) hN (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [div_le_iff₀ hN0, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h1 : 2 ^ j * T0 ≤ 2 ^ j * N := by gcongr
    nlinarith
  have b3 : ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (∫ t in Ij j, G t) ≤
      16 * K * 8 * (q / T0) ^ 4 := by
    have : ∀ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (∫ t in Ij j, G t) ≤
        64 * K * (q / T0) ^ 4 * (1 / 8) ^ j := by
      intro j _
      calc _ ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (K * (4 * 2 ^ j)) := by gcongr; exact b2 j
        _ = 64 * K * (q / T0) ^ 4 * ((1 / 16) ^ j * 2 ^ j) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    have hg : ∑ j ∈ range J, (1 / 8 : ℝ) ^ j ≤ 2 := by
      have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).sum_le_tsum
        (range J) (fun j _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
      refine this.trans (by norm_num)
    calc _ ≤ 64 * K * (q / T0) ^ 4 * 2 := by gcongr
      _ = _ := by ring
  have b4 : (T1 / Q) ^ 2 * (∫ t in Set.Icc (-T1) T1, G t) ≤ (T1 / Q) ^ 2 * (2 * K) := by gcongr
  have b5 : 0 ≤ 2 * K * (q / T0) ^ 4 := by positivity
  have b6 : 0 ≤ 16 * K * 8 * (T1 / Q) ^ 2 := by positivity
  nlinarith

end E424.Sm35
