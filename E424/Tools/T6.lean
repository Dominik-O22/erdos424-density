module

public import E424.Tools.T6Aux

@[expose] public section

/-!
# Erdős 424: tool T6. Absolute existential constants; Mathlib only.

Gallagher's lemma with `C = 4π`. Proof: `sinc²(t/(2T)) ≥ 1/2` on `[-T, T]`, so
`∫_{-T}^T |F|² ≤ 2 ∫ sinc² |F|²`. Expanding `|F|²` gives a double sum, and Fejér's identity (T11)
turns each `∫ sinc² e^{it(log n - log m)}` into `2π tri T (log n - log m)`, which is `2π T²` times a
`1/y` integral over the log-scale window (`pair_kernel`). Summing over the pairs gives `|S(y)|²`.
-/

set_option linter.style.header false
open Finset MeasureTheory Set

namespace E424

/-- `‖z‖² = z · conj z` as a complex number. -/
lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

/-- Expansion of `|Σ a_n n^{-it}|²` as a double sum over pairs. -/
lemma norm_sq_expand (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ s, ∑ n ∈ s,
      a m * star (a n) * Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I) := by
  have hnit : ∀ m n : ℕ, nit m t * star (nit n t) =
      Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I) := by
    intro m n
    unfold nit
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [ofReal_norm_sq_eq_mul_star, Complex.star_def, map_sum]
  simp only [map_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [← hnit m n]
  simp only [Complex.star_def] at *
  ring

/-- Fourier side: `∫ sinc² |F|²` equals `2π` times the sum of triangle kernels. -/
lemma fourier_side (T : ℝ) (hT : 0 < T) (s : Finset ℕ) (a : ℕ → ℂ) :
    ((∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((2 * Real.pi * tri T (Real.log n - Real.log m) : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 * ‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * star (a n)) *
        (((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I)) := by
    intro t
    rw [Complex.ofReal_mul, norm_sq_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [← integral_complex_ofReal, funext hpt]
  rw [integral_finsetSum s fun m _ =>
    integrable_finsetSum s fun n _ => (sinc_sq_mul_exp_integrable T _ hT).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum s fun n _ => (sinc_sq_mul_exp_integrable T _ hT).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, T11_fejer T _ hT]

/-- Sum side: the pair kernels against `a_m conj a_n` give `∫ |S(y)|² / y`. -/
lemma y_side (T : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) (hs : ∀ n ∈ s, 1 ≤ n) :
    ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ)
      = ((∫ y in Ioi (0 : ℝ),
          ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y
          : ℝ) : ℂ) := by
  have hpos : ∀ n ∈ s, (0 : ℝ) < n := fun n hn => by
    have := hs n hn
    exact_mod_cast (show 0 < n from by omega)
  have hint : ∀ m ∈ s, ∀ n ∈ s,
      a m * star (a n) * ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) =
        ∫ y in Ioi (0 : ℝ), a m * star (a n) * (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) := by
    intro m hm n hn
    rw [← integral_complex_ofReal, integral_const_mul]
  have hI : ∀ m ∈ s, ∀ n ∈ s, IntegrableOn (fun y : ℝ => a m * star (a n) *
      (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
        then y⁻¹ else 0) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun m hm n hn =>
    (Integrable.ofReal (pair_kernel_integrableOn T m n (hpos m hm))).const_mul _
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hint m hm n hn]
  have hsum : ∑ m ∈ s, ∑ n ∈ s, ∫ y in Ioi (0 : ℝ), a m * star (a n) *
        (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0) : ℝ) : ℂ)
      = ∫ y in Ioi (0 : ℝ), ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0) : ℝ) : ℂ) := by
    rw [integral_finsetSum s fun m hm => integrable_finsetSum s fun n hn => hI m hm n hn]
    exact Finset.sum_congr rfl fun m hm => (integral_finsetSum s fun n hn => hI m hm n hn).symm
  rw [hsum, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [Finset.sum_filter, Complex.ofReal_div, ofReal_norm_sq_eq_mul_star, div_eq_mul_inv _ (y : ℂ)]
  have hstar : star (∑ n ∈ s, if (y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) then a n else 0) =
      ∑ n ∈ s, if (y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) then star (a n) else 0 := by
    rw [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hstar, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : y < m ∧ (m : ℝ) ≤ Real.exp (1 / T) * y <;>
    by_cases h2 : y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y
  · rw [if_pos (And.intro h1 h2), if_pos h1, if_pos h2, Complex.ofReal_inv]
  · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_pos h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2]; simp

/-- `‖nit n t‖ = 1`. -/
lemma norm_nit (n : ℕ) (t : ℝ) : ‖nit n t‖ = 1 := by
  unfold nit
  rw [show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

open Classical in
/-- **T6**, Gallagher's lemma. -/
theorem T6_gallagher : ∃ C > 0, ∀ (T : ℝ), 0 < T → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, 1 ≤ n) →
    ∫ t in (-T)..T, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤
      C * T ^ 2 * ∫ y in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y := by
  refine ⟨4 * Real.pi, by positivity, fun T hT s a hs => ?_⟩
  set F : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hF
  -- `|F|²` is bounded and continuous, so `sinc² |F|²` is integrable
  have hbound : ∀ t : ℝ, ‖F t‖ ^ 2 ≤ (∑ n ∈ s, ‖a n‖) ^ 2 := by
    intro t
    have h1 : ‖F t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      rw [norm_mul, norm_nit, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcont : Continuous F := by
    simp only [hF]
    unfold nit
    fun_prop
  have hint : Integrable (fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) := by
    refine (sinc_sq_integrable T hT).mul_bdd (c := (∑ n ∈ s, ‖a n‖) ^ 2) ?_ ?_
    · exact (hcont.norm.pow 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound t
  -- Step 1: on `[-T, T]`, `sinc² ≥ 1/2`, so the interval integral is at most twice the weighted one
  have hA : ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ 2 * ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc ∫ t in Ioc (-T) T, ‖F t‖ ^ 2
        ≤ ∫ t in Ioc (-T) T, 2 * (Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) := by
          refine setIntegral_mono_on ((hcont.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (hint.const_mul 2).integrableOn measurableSet_Ioc
            fun t ht => ?_
          have hsq := half_le_sinc_sq T t hT (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg ‖F t‖)]
      _ ≤ ∫ t, 2 * (Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) :=
          setIntegral_le_integral (hint.const_mul 2)
            (Filter.Eventually.of_forall fun t => by positivity)
      _ = 2 * ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 := integral_const_mul _ _
  -- Step 2: the weighted integral is `2π T²` times the `1/y` integral, by Fejér and the kernel identity
  have hF2 : ((∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi * T ^ 2 : ℂ) * ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) := by
    have hpos : ∀ n ∈ s, (0 : ℝ) < n := fun n hn => by
      have := hs n hn
      exact_mod_cast (show 0 < n from by omega)
    rw [fourier_side T hT s a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← pair_kernel T m n hT (hpos m hm) (hpos n hn)]
    push_cast
    ring
  rw [y_side T s a hs] at hF2
  have hI : ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 = 2 * Real.pi * T ^ 2 *
      ∫ y in Ioi (0 : ℝ), ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y := by
    exact_mod_cast hF2
  rw [hI] at hA
  show ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ _
  linarith

end E424
