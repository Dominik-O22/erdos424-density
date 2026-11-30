module

public import E424.LowBand.Chain
public import E424.LowBand.L39Aux

@[expose] public section

/-!
# Section 9 of the outline: L39

On `[0, L]`, `ρ(0, ·)` is at most `C √v`. `chain_core` gives the bound from a packing of translates
of `U`, and `rhoq_le_dq` gives the step bound `ρ ≤ 4√v + 164 (L + 1) / |X|` between translates.
`N0` depends on `τ` and `v`; `L ≥ 2` makes `U ⊆ [a, a + 2L]` hold for `a = ell - 1`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 800000 in
/-- **Lemma 39.** The edge `L/|X| ≤ C τ/η` is controlled by the explicit hypothesis `τ ≤ η √v`. -/
theorem L39 (c1 : ℝ) (hc : 0 < c1) : ∃ C > 0, ∀ η τ v : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < τ →
    τ ≤ η / 4 → 0 < v → v ≤ 1 / 4 → τ ≤ η * Real.sqrt v → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    IsCompact (Uset W τ v) → c1 * Lt W τ ≤ (volume (Uset W τ v)).toReal →
      ∀ x ∈ Set.Icc 0 (Lt W τ), rhoq W τ 0 x ≤ C * Real.sqrt v := by
  refine ⟨140 * (12 / c1 + 4), by positivity, fun η τ v hη hη1 hτ hτη hv hv1 hτv => ?_⟩
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  refine ⟨Real.exp (300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v)), fun W hW hU hvol x hx => ?_⟩
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hlo0 : 0 < W.lo := by linarith
  have hhi : W.lo < W.hi := hW.lo_lt
  -- `T = log lo` is large: every constant the proof needs is absorbed here
  have hT : 300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v) ≤ Real.log W.lo := by
    have := Real.log_le_log (Real.exp_pos _) hW.le_lo
    rwa [Real.log_exp] at this
  have h5 : 0 ≤ 20 / η := by positivity
  have h6 : 0 ≤ 328 / (η * Real.sqrt v) := by positivity
  have h7 : 0 ≤ 5 / τ := by positivity
  have hT0 : 0 ≤ Real.log W.lo := by linarith
  have hτT : 5 ≤ Real.log W.lo * τ := (div_le_iff₀ hτ).1 (by linarith)
  have hηT : 20 ≤ Real.log W.lo * η := (div_le_iff₀ hη).1 (by linarith)
  have hAT : 328 ≤ Real.log W.lo * (η * Real.sqrt v) := (div_le_iff₀ (mul_pos hη hsv)).1 (by linarith)
  have hηsmall : η * Real.log W.lo ≤ Real.log W.lo / 1000 := by
    have := mul_le_mul_of_nonneg_right hη1 hT0; linarith
  -- `L = τ ell`, `ell = 0.4 log lo`
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  have hL : Lt W τ = 0.4 * (τ * Real.log W.lo) := by unfold Lt; rw [hell]; ring
  have hL2 : 2 ≤ Lt W τ := by rw [hL]; nlinarith
  have hL0 : 0 ≤ Lt W τ := by linarith
  have hLpos : 0 < Lt W τ := by linarith
  have hLsmall : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by
    have := mul_le_mul_of_nonneg_right hτη hT0
    rw [hL]; nlinarith
  have hXl : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hXlb : 0.5 * (η * Real.log W.lo) ≤ Xlen W τ := by
    have := hW.le_len
    rw [hXl]; linarith
  have hXpos : 0 < Xlen W τ := by nlinarith
  -- domains of `F̄` at the two scales
  have hQ : 100 ≤ Qs W.lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    nlinarith
  have hlogWy : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    show Real.log (W.lo / Y5 W) = _
    unfold Y5
    rw [Real.log_div hlo0.ne' (Real.rpow_pos_of_pos hlo0 _).ne', Real.log_rpow hlo0]
    ring
  have hWypos : 0 < (Wy W).lo := by
    show 0 < W.lo / Y5 W
    exact div_pos hlo0 (Real.rpow_pos_of_pos hlo0 _)
  have hQ' : 100 ≤ Qs (Wy W).lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    rw [hlogWy]; nlinarith
  have hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    have h40 : 40 * Real.exp (Real.log W.lo * 0.59) = Real.exp (Real.log 40 + Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith
  have hH : 40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos, hlogWy]
    have h40 : 40 * Real.exp (0.6 * Real.log W.lo * 0.59)
        = Real.exp (Real.log 40 + 0.6 * Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40, hell]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith
  -- the estimate of the edge term
  have hE : 164 * (Lt W τ + 1) / Xlen W τ ≤ 133 * Real.sqrt v := by
    rw [div_le_iff₀ hXpos]
    have hm1 : Lt W τ ≤ 0.4 * (η * Real.sqrt v * Real.log W.lo) := by
      have := mul_le_mul_of_nonneg_right hτv hT0
      rw [hL]; nlinarith
    have hm2 : Real.sqrt v * (0.5 * (η * Real.log W.lo)) ≤ Real.sqrt v * Xlen W τ :=
      mul_le_mul_of_nonneg_left hXlb hsv.le
    nlinarith
  have hD : ∀ a ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ b ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ u ∈ Uset W τ v,
      ∀ u' ∈ Uset W τ v, a - b = u - u' →
        rhoq W τ a b ≤ 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ := by
    intro a ha b hb u hu u' hu' hab
    have := rhoq_le_dq W τ a b u u' hlo3 hhi hL0 hQ hQ' hG hH hXpos ha.1 hb.1 hb.2 hab
      ⟨hu.1.1, hu.1.2⟩ ⟨hu'.1.1, hu'.1.2⟩
    linarith [hu.2, hu'.2]
  have hUa : Uset W τ v ⊆ Set.Icc (ell W - 1) (ell W - 1 + 2 * Lt W τ) :=
    fun u hu => ⟨hu.1.1, by linarith [hu.1.2]⟩
  have chain := chain_core (Lt W τ) c1 (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ)
    (ell W - 1) hLpos hc (Uset W τ v) hU hUa hvol (rhoq W τ)
    (fun a _ b _ => rhoq_symm W τ a b)
    (fun a ha b hb c hc' => rhoq_tri W τ a b c hlo3 hhi hL0 hQ hXpos ha.1 hb.1 hc'.1 hG) hD
  have hD' : 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ ≤ 137 * Real.sqrt v := by linarith
  have hpos : 0 < 12 / c1 + 4 := by positivity
  calc rhoq W τ 0 x ≤ (12 / c1 + 4) * (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ) := chain x hx
    _ ≤ (12 / c1 + 4) * (137 * Real.sqrt v) := mul_le_mul_of_nonneg_left hD' hpos.le
    _ ≤ 140 * (12 / c1 + 4) * Real.sqrt v := by nlinarith

end E424
