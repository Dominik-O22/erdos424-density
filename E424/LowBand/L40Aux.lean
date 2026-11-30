module

public import E424.LowBand.Defs

@[expose] public section

/-!
# Section 9: helpers for Lemma 40

Generic real analysis: measurability of `F̄`, Fubini for interval integrals, and the average of a
function over a sliding window.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `F̄` is measurable: a countable family of continuous functions selected by `⌊e^{x+1}⌋`. -/
theorem measurable_Fb (Q : ℝ) : Measurable (Fb Q) := by
  have hΦ : Measurable fun p : ℝ × ℕ => ∑ n ∈ Icc 1 p.2, F n / n * tri Q (p.1 - Real.log n) := by
    refine measurable_from_prod_countable_left fun N => ?_
    show Measurable fun x : ℝ => ∑ n ∈ Icc 1 N, F n / n * tri Q (x - Real.log n)
    refine Finset.measurable_sum _ fun n _ => ?_
    have : Continuous fun x : ℝ => F n / n * tri Q (x - Real.log n) :=
      continuous_const.mul ((Sm35.continuous_tri Q).comp (continuous_id.sub continuous_const))
    exact this.measurable
  have hp : Measurable fun x : ℝ => (x, ⌊Real.exp (x + 1)⌋₊) :=
    measurable_id.prodMk (Nat.measurable_floor.comp (Real.measurable_exp.comp (measurable_id.add_const 1)))
  have h2 := hΦ.comp hp
  have h3 : Fb Q = (fun p : ℝ × ℕ => ∑ n ∈ Icc 1 p.2, F n / n * tri Q (p.1 - Real.log n)) ∘ fun x : ℝ => (x, ⌊Real.exp (x + 1)⌋₊) := by
    funext x; rfl
  rw [h3]; exact h2

/-- A measurable function bounded on `[a, b]` is interval integrable there. -/
theorem ii_of_bdd {ψ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hψ : Measurable ψ)
    (hM : ∀ x ∈ Set.Icc a b, |ψ x| ≤ M) : IntervalIntegrable ψ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hψ.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact hM x (Set.Ioc_subset_Icc_self hx)

/-- Fubini for iterated interval integrals of a measurable function bounded on the rectangle; the
two inner integrals are interval integrable. -/
theorem swap_ii {a b L M : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {G : ℝ → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G))
    (hM : ∀ z ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 L, |G z x| ≤ M) :
    (∫ z in a..b, ∫ x in (0 : ℝ)..L, G z x) = (∫ x in (0 : ℝ)..L, ∫ z in a..b, G z x) ∧
    IntervalIntegrable (fun z => ∫ x in (0 : ℝ)..L, G z x) volume a b ∧
    IntervalIntegrable (fun x => ∫ z in a..b, G z x) volume 0 L := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hL]
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 L))) := by
    have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 L))) :=
      inferInstance
    refine Integrable.of_bound (C := M) hG.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    rw [Real.norm_eq_abs]
    exact hM p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)
  refine ⟨integral_integral_swap hint, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    exact hint.integral_prod_right

/-- A nonnegative bounded measurable `ψ`, averaged over the window `[z, z + L]` and then integrated over
`z ∈ [a, b]`, is at most `L ∫_a^{b+L} ψ`. -/
theorem avg_le {ψ : ℝ → ℝ} (hψ : Measurable ψ) (h0 : ∀ x, 0 ≤ ψ x) {a b L M : ℝ} (hab : a ≤ b)
    (hL : 0 < L) (hM : ∀ x ∈ Set.Icc a (b + L), |ψ x| ≤ M) :
    ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ L * ∫ x in a..(b + L), ψ x := by
  obtain ⟨he, -, hi2⟩ := swap_ii (M := M) hab hL.le (G := fun z x => ψ (z + x))
    (hψ.comp measurable_add) fun z hz x hx => hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  rw [he]
  have hii : IntervalIntegrable ψ volume a (b + L) := ii_of_bdd (by linarith) hψ hM
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, ψ (z + x) ≤ ∫ z in a..(b + L), ψ z := by
    intro x hx
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
      (Filter.Eventually.of_forall h0) hii
  calc ∫ x in (0 : ℝ)..L, ∫ z in a..b, ψ (z + x) ≤ ∫ x in (0 : ℝ)..L, ∫ z in a..(b + L), ψ z :=
        intervalIntegral.integral_mono_on hL.le hi2 intervalIntegrable_const hpt
    _ = L * ∫ x in a..(b + L), ψ x := by simp

/-- Deviation from the window average, integrated: if `∫_a^b |h z - h (z + x)| dz ≤ R` for every
`x ∈ [0, L]`, then `∫_a^b |h z - L⁻¹ ∫_0^L h (z + x) dx| dz ≤ R`. -/
theorem avg_dev {h : ℝ → ℝ} (hh : Measurable h) {a b L M R : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hM : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ M)
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ R) :
    ∫ z in a..b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤ R := by
  obtain ⟨he, hi1, hi2⟩ := swap_ii (M := 2 * M) hab hL.le (G := fun z x => |h z - h (z + x)|)
    ((hh.comp measurable_fst).sub (hh.comp measurable_add)).abs fun z hz x hx => by
      have h1 := hM z ⟨hz.1, by linarith [hz.2]⟩
      have h2 := hM (z + x) ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
      rw [abs_abs]
      calc |h z - h (z + x)| ≤ |h z| + |h (z + x)| := abs_sub _ _
        _ ≤ 2 * M := by linarith
  have hpt : ∀ z ∈ Set.Icc a b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤
      L⁻¹ * ∫ x in (0 : ℝ)..L, |h z - h (z + x)| := by
    intro z hz
    have hiz : IntervalIntegrable (fun x => h (z + x)) volume 0 L :=
      ii_of_bdd (M := M) hL.le (hh.comp (measurable_const.add measurable_id)) fun x hx =>
        hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
    have e1 : h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) =
        L⁻¹ * ∫ x in (0 : ℝ)..L, (h z - h (z + x)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hiz]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hL)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hL.le) (inv_nonneg.2 hL.le)
  have hS : ∫ z in a..b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤
      ∫ z in a..b, L⁻¹ * ∫ x in (0 : ℝ)..L, |h z - h (z + x)| := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hi1.const_mul L⁻¹)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun z hz => hpt z (Set.Ioc_subset_Icc_self hz)
  refine hS.trans ?_
  rw [intervalIntegral.integral_const_mul, he]
  have : ∫ x in (0 : ℝ)..L, ∫ z in a..b, |h z - h (z + x)| ≤ ∫ x in (0 : ℝ)..L, R :=
    intervalIntegral.integral_mono_on hL.le hi2 intervalIntegrable_const hR
  calc L⁻¹ * ∫ x in (0 : ℝ)..L, ∫ z in a..b, |h z - h (z + x)| ≤ L⁻¹ * ∫ x in (0 : ℝ)..L, R :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hL.le)
    _ = R := by simp; field_simp

end E424
