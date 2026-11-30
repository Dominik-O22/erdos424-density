module

public import E424.Tools.T5Aux

@[expose] public section

/-!
# Erdős 424: tool T5. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset MeasureTheory Set

namespace E424

/-- **T5**, discrete mean value at 1-separated points. -/
theorem T5_discrete_mean_value : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
    ∀ (s : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N) →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ T) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∑ t ∈ τ, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤
      C * (T + N) * Real.log (2 * N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨C4, hC4pos, hC4⟩ := T4_mean_value
  refine ⟨20 * C4, by positivity, fun N T hN hT s a hs τ hτT hτsep => ?_⟩
  set S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  set T' : ℝ := T + 1 / 2 with hT'
  set L : ℝ := Real.log (16 * N) with hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2N : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1 ≤ L := by
    have : Real.log 2 ≤ Real.log (16 * N) := Real.log_le_log (by norm_num) (by linarith)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have : Real.log 16 ≤ Real.log (16 * N) := Real.log_le_log (by norm_num) (by nlinarith)
    linarith
  have hL0 : 0 < L := by linarith
  have hL4 : L ≤ 4 * Real.log (2 * N) := by
    have : L = Real.log (2 * N) + 3 * Real.log 2 := by
      rw [hL, show 16 * N = 2 * N * 2 ^ 3 by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]; push_cast; ring
    linarith
  set D : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hD
  set b : ℕ → ℂ := fun n => a n * (-(Real.log n : ℂ) * Complex.I) with hb
  set D' : ℝ → ℂ := fun t => ∑ n ∈ s, b n * nit n t with hD'
  have hder : ∀ x, HasDerivAt D (D' x) x := fun x => hasDerivAt_nit_sum s a x
  have hcont : ∀ (c : ℕ → ℂ), Continuous fun t : ℝ => ∑ n ∈ s, c n * nit n t := fun c => by
    apply continuous_finsetSum; intro n _; unfold nit; fun_prop
  have hD'c : Continuous D' := hcont b
  have hDc : Continuous D := hcont a
  -- T4 for D and D'
  have hbs : ∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N := hs
  have hT'0 : 0 ≤ T' := by linarith
  have h4D : ∫ t in (-T')..T', ‖D t‖ ^ 2 ≤ C4 * (T' + N) * S := hC4 N T' hN hT'0 s a hs
  have hbsum : ∑ n ∈ s, ‖b n‖ ^ 2 ≤ L ^ 2 * S := by
    rw [hS, mul_sum]
    apply sum_le_sum
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := hN.trans (hs n hn).1
    have hlogn : Real.log n ≤ L := Real.log_le_log (by linarith) (by linarith [(hs n hn).2])
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have : ‖b n‖ = ‖a n‖ * Real.log n := by
      simp only [hb, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hlogn0]
    rw [this, mul_pow]
    have : Real.log n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogn0 hlogn 2
    nlinarith [sq_nonneg ‖a n‖]
  have h4D' : ∫ t in (-T')..T', ‖D' t‖ ^ 2 ≤ C4 * (T' + N) * (L ^ 2 * S) :=
    (hC4 N T' hN hT'0 s b hs).trans (by gcongr)
  -- pointwise
  set F2 : ℝ → ℝ := fun u => (1 + L) * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L with hF2
  have hF2c : Continuous F2 := by simp only [hF2]; fun_prop
  have hF2nn : ∀ u, 0 ≤ F2 u := fun u => by simp only [hF2]; positivity
  have hpt : ∀ t ∈ τ, ‖D t‖ ^ 2 ≤ ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u := by
    intro t _
    rw [← integral_Icc_eq_integral_Ioo]
    refine (pointwise_le_window D D' hder hD'c t).trans ?_
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) hF2c.integrableOn_Icc
      measurableSet_Icc fun u _ => ?_
    simp only [hF2]
    have : 2 * ‖D u‖ * ‖D' u‖ ≤ L * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L := by
      rw [← sub_nonneg]
      have : L * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L - 2 * ‖D u‖ * ‖D' u‖ = (L * ‖D u‖ - ‖D' u‖) ^ 2 / L := by
        field_simp; ring
      rw [this]; positivity
    linarith
  have hsum1 : ∑ t ∈ τ, ‖D t‖ ^ 2 ≤ ∑ t ∈ τ, ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u :=
    sum_le_sum hpt
  have hdisj : Set.Pairwise (↑τ) (Function.onFun Disjoint fun t : ℝ => Ioo (t - 1 / 2) (t + 1 / 2)) := by
    intro t ht t' ht' hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx hx'
    have := hτsep t ht t' ht' hne
    simp only [Set.mem_Ioo] at hx hx'
    have h1 : 1 ≤ |t - t'| := this
    rcases abs_cases (t - t') with h | h <;> linarith [h.1, h.2]
  have hbi : ∑ t ∈ τ, ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u =
      ∫ u in ⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2), F2 u :=
    (integral_biUnion_finset τ (fun _ _ => measurableSet_Ioo) hdisj
      (fun _ _ => hF2c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).symm
  have hsub : (⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2)) ⊆ Icc (-T') T' := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioo] at hx
    obtain ⟨t, ht, h1, h2⟩ := hx
    have := abs_le.1 (hτT t ht)
    simp only [Set.mem_Icc, hT']
    constructor <;> linarith [this.1, this.2]
  have hmono : ∫ u in ⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2), F2 u ≤ ∫ u in Icc (-T') T', F2 u :=
    setIntegral_mono_set hF2c.integrableOn_Icc (Filter.Eventually.of_forall hF2nn)
      (Filter.Eventually.of_forall hsub)
  have hIcc : ∫ u in Icc (-T') T', F2 u = ∫ u in (-T')..T', F2 u := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hsplit : ∫ u in (-T')..T', F2 u =
      (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) + (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L := by
    simp only [hF2]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
  have hTN : T' + N ≤ 2 * (T + N) := by linarith
  have hC4TN : 0 ≤ C4 * (T' + N) := by positivity
  have hfinal : (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) + (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L ≤
      (1 + 2 * L) * (C4 * (T' + N) * S) := by
    have e1 : (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) ≤ (1 + L) * (C4 * (T' + N) * S) :=
      mul_le_mul_of_nonneg_left h4D (by linarith)
    have e2 : (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L ≤ L * (C4 * (T' + N) * S) := by
      rw [div_le_iff₀ hL0]
      calc _ ≤ C4 * (T' + N) * (L ^ 2 * S) := h4D'
        _ = _ := by ring
    nlinarith
  have hlogs : 1 + 2 * L ≤ 10 * Real.log (2 * N) := by linarith
  have hM : 0 ≤ C4 * (T' + N) * S := by positivity
  calc ∑ t ∈ τ, ‖D t‖ ^ 2 ≤ (1 + 2 * L) * (C4 * (T' + N) * S) := by
        refine hsum1.trans ?_
        rw [hbi]
        exact hmono.trans (hIcc.le.trans (hsplit.le.trans hfinal))
    _ ≤ (10 * Real.log (2 * N)) * (C4 * (2 * (T + N)) * S) := by
        apply mul_le_mul hlogs _ hM (by linarith)
        gcongr
    _ = _ := by ring


end E424
