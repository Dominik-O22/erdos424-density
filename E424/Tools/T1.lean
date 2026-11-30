module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: tool T1. Absolute existential constants; Mathlib only.

Gallagher's proof: Sobolev's inequality on disjoint intervals around the points, then Parseval.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

namespace LS

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  exact Complex.norm_exp_ofReal_mul_I _

theorem ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [ee_add, ee_int, mul_one]

theorem conj_ee (x : ℝ) : starRingEnd ℂ (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem hasDerivAt_ee (m x : ℝ) :
    HasDerivAt (fun x : ℝ => ee (m * x)) ((2 * Real.pi * m : ℝ) * Complex.I * ee (m * x)) x := by
  unfold ee
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (m * x)) (2 * Real.pi * m) x := by
    simpa [mul_assoc] using ((hasDerivAt_id x).const_mul m).const_mul (2 * Real.pi)
  convert (h1.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

theorem continuous_ee (m : ℝ) : Continuous fun x : ℝ => ee (m * x) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ee m x).continuousAt

@[fun_prop]
theorem continuous_ee' : Continuous ee := by simpa using continuous_ee 1

theorem integral_ee (k : ℤ) : ∫ x in (-1 : ℝ)..2, ee (k * x) = if k = 0 then 3 else 0 := by
  split_ifs with hk
  · subst hk
    simp [ee]
    norm_num
  · have hne : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 2, HasDerivAt
        (fun x : ℝ => ee (k * x) / (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)) (ee (k * x)) x := by
      intro x _
      exact ((hasDerivAt_ee k x).div_const (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)).congr_deriv
        (mul_div_cancel_left₀ _ hne)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_ee k).intervalIntegrable _ _)]
    have h1 : ee ((k : ℝ) * 2) = 1 := by exact_mod_cast ee_int (k * 2)
    have h2 : ee ((k : ℝ) * (-1)) = 1 := by exact_mod_cast ee_int (k * (-1))
    rw [h1, h2, sub_self]

/-- Trigonometric polynomial with frequencies `n - M`. -/
noncomputable def tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ T, c n * ee (((n - M : ℤ) : ℝ) * x)

theorem continuous_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) : Continuous (tpoly T M c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_ee _)

theorem hasDerivAt_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (tpoly T M c)
      (tpoly T M (fun n => (2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * c n) x) x := by
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum fun n _ =>
    (hasDerivAt_ee ((n - M : ℤ) : ℝ) x).const_mul (c n)) (sum_congr rfl fun n _ => by ring)

/-- Parseval on three periods. -/
theorem integral_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) :
    ∫ x in (-1 : ℝ)..2, ‖tpoly T M c x‖ ^ 2 = 3 * ∑ n ∈ T, ‖c n‖ ^ 2 := by
  have key : ((∫ x in (-1 : ℝ)..2, ‖tpoly T M c x‖ ^ 2 : ℝ) : ℂ) =
      ((3 * ∑ n ∈ T, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h1 : ∀ x : ℝ, ((‖tpoly T M c x‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ T, ∑ m ∈ T, c n * starRingEnd ℂ (c m) * ee (((n - m : ℤ) : ℝ) * x) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', tpoly, map_sum, sum_mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      rw [map_mul, conj_ee]
      have : ((n - m : ℤ) : ℝ) * x = ((n - M : ℤ) : ℝ) * x + -(((m - M : ℤ) : ℝ) * x) := by
        push_cast; ring
      rw [this, ee_add]
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · exact fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    swap
    · exact fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [intervalIntegral.integral_const_mul, integral_ee, sub_eq_zero]
    rw [sum_eq_single n (fun m _ hm => by rw [if_neg hm.symm, mul_zero]) (fun h => absurd hn h)]
    rw [if_pos rfl, Complex.mul_conj']
    push_cast
    ring
  exact_mod_cast key

/-- Sobolev's inequality on an interval. -/
theorem sobolev_point {g g' h : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hh : Continuous h) (hle : ∀ x, |g' x| ≤ h x) {γ δ : ℝ} (hδ : 0 < δ) :
    g γ ≤ ∫ x in (γ - δ / 2)..(γ + δ / 2), (1 / δ * g x + h x) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hh0 : ∀ x, 0 ≤ h x := fun x => (abs_nonneg _).trans (hle x)
  set I := ∫ x in (γ - δ / 2)..(γ + δ / 2), h x with hI
  have hpt : ∀ x ∈ Set.Icc (γ - δ / 2) (γ + δ / 2), g γ - I ≤ g x := by
    intro x hx
    have h1 : g γ - g x = ∫ y in x..γ, g' y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
        (hg'.intervalIntegrable _ _)).symm
    have h2 : |∫ y in x..γ, g' y| ≤ |∫ y in x..γ, h y| := by
      refine intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (f := g') (g := h) ?_
        (hh.intervalIntegrable _ _)
      exact Filter.Eventually.of_forall fun y => hle y
    have h3 : |∫ y in x..γ, h y| ≤ I := by
      rw [abs_le]
      rcases le_total x γ with hxγ | hxγ
      · have h4 : 0 ≤ ∫ y in x..γ, h y := intervalIntegral.integral_nonneg hxγ fun y _ => hh0 y
        have h5 : ∫ y in x..γ, h y ≤ I :=
          intervalIntegral.integral_mono_interval hx.1 hxγ (by linarith)
            (Filter.Eventually.of_forall hh0) (hh.intervalIntegrable _ _)
        constructor <;> linarith
      · have h4 : 0 ≤ ∫ y in γ..x, h y := intervalIntegral.integral_nonneg hxγ fun y _ => hh0 y
        have h5 : ∫ y in γ..x, h y ≤ I :=
          intervalIntegral.integral_mono_interval (by linarith) hxγ hx.2
            (Filter.Eventually.of_forall hh0) (hh.intervalIntegrable _ _)
        rw [intervalIntegral.integral_symm]
        constructor <;> linarith
    have := (le_abs_self _).trans (h2.trans h3)
    linarith
  have hint : ∫ _x in (γ - δ / 2)..(γ + δ / 2), (g γ - I) ≤ ∫ x in (γ - δ / 2)..(γ + δ / 2), g x :=
    intervalIntegral.integral_mono_on (by linarith) (by simp) (hgc.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (u := fun x => 1 / δ * g x)
    (by fun_prop) _ _) (hh.intervalIntegrable _ _), intervalIntegral.integral_const_mul, ← hI]
  have : g γ - I ≤ 1 / δ * ∫ x in (γ - δ / 2)..(γ + δ / 2), g x := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  linarith

/-- The core estimate, points in `[0,1)`, `δ ≤ 1`. -/
theorem large_sieve_core {ι : Type} (s : Finset ι) (γ : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h01 : ∀ i ∈ s, 0 ≤ γ i ∧ γ i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |γ i - γ j|)
    (M : ℤ) (N : ℕ) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ∑ i ∈ s, ‖tpoly (Ico M (M + N)) M a (γ i)‖ ^ 2 ≤
      3 * (1 / δ + N + 4 * Real.pi ^ 2 * N) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  set T := Ico M (M + N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set S := tpoly T M a with hS
  set S' := tpoly T M (fun n => (2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n) with hS'
  have hSc : Continuous S := continuous_tpoly _ _ _
  have hSc' : Continuous S' := continuous_tpoly _ _ _
  set h : ℝ → ℝ := fun x => N * ‖S x‖ ^ 2 + 1 / N * ‖S' x‖ ^ 2 with hh
  have hhc : Continuous h := by fun_prop
  set G : ℝ → ℝ := fun x => 1 / δ * ‖S x‖ ^ 2 + h x with hG
  have hGc : Continuous G := by fun_prop
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [hG, hh]; positivity
  have hpt : ∀ i ∈ s, ‖S (γ i)‖ ^ 2 ≤ ∫ x in Set.Ioo (γ i - δ / 2) (γ i + δ / 2), G x := by
    intro i _
    have := sobolev_point (g := fun x => ‖S x‖ ^ 2) (g' := fun x => 2 * inner ℝ (S x) (S' x))
      (h := h) (fun x => (hasDerivAt_tpoly T M a x).norm_sq)
      (by fun_prop) hhc (fun x => ?_) (γ := γ i) hδ
    · rwa [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at this
    · have h1 := abs_real_inner_le_norm (S x) (S' x)
      have h2 : 0 ≤ 1 / (N : ℝ) * (N * ‖S x‖ - ‖S' x‖) ^ 2 := by positivity
      have h3 : 1 / (N : ℝ) * (N * ‖S x‖ - ‖S' x‖) ^ 2 =
          N * ‖S x‖ ^ 2 - 2 * (‖S x‖ * ‖S' x‖) + 1 / N * ‖S' x‖ ^ 2 := by
        field_simp; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [hh]
      linarith
  have hdisj : Set.Pairwise (s : Set ι)
      (Function.onFun Disjoint fun i => Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    have := hsep i hi j hj hij
    have : |γ i - γ j| < δ := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    linarith
  have hGi : IntegrableOn G (Set.Ioc (-1) 2) :=
    (hGc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsub : (⋃ i ∈ s, Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) ⊆ Set.Ioc (-1) 2 := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have := h01 i hi
    constructor <;> linarith [hx.1, hx.2]
  have hsum : ∑ i ∈ s, ∫ x in Set.Ioo (γ i - δ / 2) (γ i + δ / 2), G x ≤
      ∫ x in (-1 : ℝ)..2, G x := by
    rw [← integral_biUnion_finset s (fun i _ => measurableSet_Ioo) hdisj
      (fun i hi => hGi.mono_set ((Set.subset_biUnion_of_mem (u := fun i =>
        Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) hi).trans hsub)),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hGi (Filter.Eventually.of_forall hG0) hsub.eventuallyLE
  refine (sum_le_sum hpt).trans (hsum.trans ?_)
  have hGint : ∫ x in (-1 : ℝ)..2, G x = 1 / δ * (3 * ∑ n ∈ T, ‖a n‖ ^ 2) +
      (N * (3 * ∑ n ∈ T, ‖a n‖ ^ 2) + 1 / N * (3 * ∑ n ∈ T,
        ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2)) := by
    simp only [hG, hh]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, hS, hS', integral_tpoly]
  rw [hGint]
  have hder : ∑ n ∈ T, ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2 ≤
      4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn := mem_Ico.mp hn
    have h1 : (0 : ℝ) ≤ ((n - M : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n - M)
    have h2 : ((n - M : ℤ) : ℝ) ≤ N := by exact_mod_cast (by omega : n - M ≤ (N : ℤ))
    have h3 : ((n - M : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
    have : 0 < Real.pi ^ 2 := by positivity
    rw [mul_pow, mul_pow]
    nlinarith
  have h4 : 1 / (N : ℝ) * (3 * ∑ n ∈ T, ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2) ≤
      1 / (N : ℝ) * (3 * (4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2)) := by gcongr
  have h5 : 1 / (N : ℝ) * (3 * (4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2)) =
      3 * (4 * Real.pi ^ 2 * N) * ∑ n ∈ T, ‖a n‖ ^ 2 := by field_simp
  nlinarith

end LS

open LS in
/-- **T1**, large sieve. `γ` is `δ`-separated mod 1. -/
theorem T1_large_sieve : ∃ C > 0, ∀ (ι : Type) (s : Finset ι) (γ : ι → ℝ) (δ : ℝ), 0 < δ →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, δ ≤ |γ i - γ j - k|) →
    ∀ (M : ℤ) (N : ℕ) (a : ℤ → ℂ),
    ∑ i ∈ s, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ ^ 2 ≤
      C * (N + 1 / δ) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  refine ⟨3 * (2 + 4 * Real.pi ^ 2), by positivity, fun ι s γ δ hδ hsep M N a => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hfr : ∀ i, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ =
      ‖tpoly (Ico M (M + N)) M a (Int.fract (γ i))‖ := by
    intro i
    have : ∑ n ∈ Ico M (M + N), a n * ee (n * γ i) =
        ee (M * γ i) * tpoly (Ico M (M + N)) M a (Int.fract (γ i)) := by
      rw [tpoly, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have h : (n : ℝ) * γ i = M * γ i + (((n - M : ℤ) : ℝ) * Int.fract (γ i) +
          ((n - M) * ⌊γ i⌋ : ℤ)) := by
        simp only [Int.fract]; push_cast; ring
      rw [h, ee_add, ee_add_int]
      ring
    rw [this, norm_mul, norm_ee, one_mul]
  rw [sum_congr rfl fun i _ => by rw [hfr i]]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcore := large_sieve_core s (fun i => Int.fract (γ i)) (δ := min δ 1)
    (lt_min hδ one_pos) (min_le_right _ _)
    (fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun i hi j hj hij => ?_) M N hN a
  · refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    have h1 : 1 / min δ 1 ≤ 1 / δ + N := by
      rcases min_choice δ 1 with h | h <;> rw [h]
      · linarith
      · have : 0 < 1 / δ := by positivity
        linarith
    have h2 : 0 < Real.pi ^ 2 := by positivity
    have h3 : 0 < 1 / δ := by positivity
    nlinarith [mul_pos h2 h3]
  · refine (min_le_left _ _).trans ?_
    have h := hsep i hi j hj hij (⌊γ i⌋ - ⌊γ j⌋)
    have h' : Int.fract (γ i) - Int.fract (γ j) =
        γ i - γ j - ((⌊γ i⌋ - ⌊γ j⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    change δ ≤ |Int.fract (γ i) - Int.fract (γ j)|
    rwa [h']

end E424
