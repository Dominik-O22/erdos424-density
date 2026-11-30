module

public import E424.Tools.T4Aux

@[expose] public section

/-!
# Erdős 424: tool T4. Absolute existential constants; Mathlib only.

Mean value of a Dirichlet polynomial over `[-T, T]`. The window `sinc²(t/(4T))` is at least `1/2`
on `[-T, T]`, and its Fourier transform is the triangle `tri (2T)` (`T11_fejer`). The double sum
`∑ a_m conj(a_n) tri(2T, log n - log m)` is then bounded by the Schur test, since each row sum over
`[N, 16 N]` is `≤ 32 N + 6 T` (`row_sum_le`).
-/

set_option linter.style.header false
open Finset Complex MeasureTheory

namespace E424

lemma norm_nit (n : ℕ) (t : ℝ) : ‖nit n t‖ = 1 := by
  unfold nit
  rw [show -((t * Real.log n : ℝ) : ℂ) * I = ((-(t * Real.log n) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma nit_mul_conj (m n : ℕ) (t : ℝ) :
    nit m t * (starRingEnd ℂ) (nit n t) =
      Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I) := by
  unfold nit
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The Fejér-weighted exponential `sinc²(t/(2Q)) e^{i t u}` is integrable. -/
lemma integrable_W_exp (Q u : ℝ) (hQ : 0 < Q) :
    Integrable (fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * I)) := by
  have h := Integrable.bdd_mul (f := fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I))
    (g := fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ)) (c := 1)
    (integrable_sinc_sq Q hQ).ofReal
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)

/-- **T4**, mean value of a Dirichlet polynomial supported in `[N, 16N]`. -/
theorem T4_mean_value : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 0 ≤ T → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N) →
    ∫ t in (-T)..T, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤ C * (T + N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  refine ⟨128 * Real.pi, by positivity, fun N T hN hT s a hs => ?_⟩
  rcases hT.eq_or_lt with rfl | hT0
  · rw [neg_zero, intervalIntegral.integral_same]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sum_nonneg fun _ _ => by positivity)
  -- the Fejér window has width `Q = 2T`
  set Q : ℝ := 2 * T with hQdef
  have hQ : 0 < Q := by positivity
  set P : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hP
  have hPcont : Continuous P := by
    apply continuous_finsetSum
    intro n _
    unfold nit
    fun_prop
  have hPb : ∀ t, ‖P t‖ ≤ ∑ n ∈ s, ‖a n‖ := fun t => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro n _
    rw [norm_mul, norm_nit, mul_one]
  -- `W ≥ 1/2` on `[-T, T]`
  have hWwin : ∀ t ∈ Set.Icc (-T) T, 1 / 2 ≤ Real.sinc (t / (2 * Q)) ^ 2 := by
    intro t ht
    have hax : |t| ≤ T := abs_le.mpr ht
    have e : t / (2 * T) / 2 = t / (2 * Q) := by rw [hQdef]; ring
    have h := (T11_sinc (t / (2 * T))).2
    rw [e] at h
    have hx : |t / (2 * T)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T), div_le_iff₀ (by positivity)]
      linarith
    have hmin : min 1 |t / (2 * T)| ≤ 1 / 2 := (min_le_right _ _).trans hx
    linarith
  have hWint : Integrable (fun t => (Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) := by
    have h := Integrable.bdd_mul (f := fun t => ‖P t‖ ^ 2) (g := fun t => Real.sinc (t / (2 * Q)) ^ 2) (c := (∑ n ∈ s, ‖a n‖) ^ 2)
      (integrable_sinc_sq Q hQ)
      (by fun_prop : Continuous fun t => ‖P t‖ ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPb t) 2)
    exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)
  -- Step 1: the Fejér window dominates `[-T, T]`
  have hstep1 : ∫ t in (-T)..T, ‖P t‖ ^ 2 ≤ ∫ t in (-T)..T, 2 * ((Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (by fun_prop : Continuous fun t => ‖P t‖ ^ 2).intervalIntegrable _ _
    · exact (hWint.const_mul 2).intervalIntegrable
    · intro t ht
      have hw := hWwin t ht
      have hn : 0 ≤ ‖P t‖ ^ 2 := sq_nonneg _
      nlinarith
  have hstep1b : ∫ t in (-T)..T, 2 * ((Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) ≤ 2 * ∫ t, (Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact setIntegral_le_integral hWint
      (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- Step 2: the integral over `ℝ` is the double sum `∑ a_m conj(a_n) · 2π tri(Q, log n - log m)`
  set J : ℝ := ∫ t, Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 with hIdef
  have hInn : 0 ≤ J := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt : ∀ t, ((Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
        (((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I)) := by
    intro t
    have hsq : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * (starRingEnd ℂ) (P t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hPP : P t * (starRingEnd ℂ) (P t) =
        ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) * (nit m t * (starRingEnd ℂ) (nit n t)) := by
      simp only [hP, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _
      ring
    rw [Complex.ofReal_mul, hsq, hPP, Finset.mul_sum]
    apply sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro n _
    rw [nit_mul_conj]
    ring
  have hIcast : (J : ℂ) = ∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
      ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ) := by
    have hcast : (J : ℂ) = ∫ t, ((Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hcast]
    simp_rw [hpt]
    rw [integral_finset_sum]
    · apply sum_congr rfl; intro m _
      rw [integral_finset_sum]
      · apply sum_congr rfl; intro n _
        rw [integral_const_mul, T11_fejer Q (Real.log n - Real.log m) hQ]
      · intro n _
        exact (integrable_W_exp Q _ hQ).const_mul _
    · intro m _
      exact integrable_finset_sum _ fun n _ => (integrable_W_exp Q _ hQ).const_mul _
  -- Step 3: the norm of the double sum, then Schur
  have hJle : J ≤ 2 * Real.pi * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) := by
    calc J = ‖(J : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hInn]
      _ = ‖∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ := by rw [hIcast]
      _ ≤ ∑ m ∈ s, ‖∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖(a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ :=
          sum_le_sum fun m _ => norm_sum_le _ _
      _ = ∑ m ∈ s, ∑ n ∈ s, 2 * Real.pi * (‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m)) := by
          apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by
              have := tri_nonneg' Q (Real.log n - Real.log m) hQ
              positivity)]
          ring
      _ = 2 * Real.pi * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl; intro m _
          rw [Finset.mul_sum]
  have hrow : ∀ m ∈ s, ∑ n ∈ s, tri Q (Real.log n - Real.log m) ≤ 32 * N + 3 * Q :=
    fun m hm => row_sum_le N Q hN hQ s m (fun n hn => hs n hn) (hs m hm)
  have hcol : ∀ n ∈ s, ∑ m ∈ s, tri Q (Real.log n - Real.log m) ≤ 32 * N + 3 * Q := by
    intro n hn
    have e : ∀ m, tri Q (Real.log n - Real.log m) = tri Q (Real.log m - Real.log n) := fun m => by
      rw [← tri_neg_arg Q (Real.log m - Real.log n)]
      congr 1
      ring
    simp only [e]
    exact row_sum_le N Q hN hQ s n (fun m hm => hs m hm) (hs n hn)
  have hschur : ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) ≤
      (32 * N + 3 * Q) * ∑ m ∈ s, ‖a m‖ ^ 2 :=
    schur_bound s (fun m => ‖a m‖) (fun m n => tri Q (Real.log n - Real.log m))
      (fun m n => tri_nonneg' Q _ hQ) (32 * N + 3 * Q) hrow hcol
  -- Step 4: assemble
  have hS : 0 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hJbound : J ≤ 2 * Real.pi * ((32 * N + 3 * Q) * ∑ m ∈ s, ‖a m‖ ^ 2) :=
    hJle.trans (mul_le_mul_of_nonneg_left hschur (by positivity))
  show ∫ t in (-T)..T, ‖P t‖ ^ 2 ≤ 128 * Real.pi * (T + N) * ∑ n ∈ s, ‖a n‖ ^ 2
  have hQT : Q = 2 * T := hQdef
  have hmain : 4 * Real.pi * (32 * N + 6 * T) * ∑ m ∈ s, ‖a m‖ ^ 2 ≤
      128 * Real.pi * (T + N) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have : 0 ≤ Real.pi * T * ∑ m ∈ s, ‖a m‖ ^ 2 := by positivity
    nlinarith
  have hfin : 2 * J ≤ 4 * Real.pi * (32 * N + 6 * T) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    rw [hQT] at hJbound
    nlinarith
  linarith [hstep1, hstep1b]

end E424