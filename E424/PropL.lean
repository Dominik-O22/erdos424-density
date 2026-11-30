module

public import E424.LowBand

@[expose] public section

/-!
# Proposition L, proved from Proposition G and Lemmas 10, 26, 27, 36, 38, 39, 40
-/

set_option linter.style.header false
open Finset MeasureTheory Filter

namespace E424

set_option maxHeartbeats 1600000 in
/-- `β*_η = 0`. -/
theorem beta_eq_zero (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (β : ℝ)
    (hup : ∀ ε > 0, ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ β + ε)
    (hlow : ∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) : β ≤ 0 := by
  obtain ⟨cS, hcS, h10⟩ := L10
  obtain ⟨CG, hCG, hG⟩ := PropG η hη hη1
  obtain ⟨C36, hC36, h36⟩ := L36 η cS hη hη1 hcS
  obtain ⟨c1, hc1, h38⟩ := L38 cS hcS
  obtain ⟨C39, hC39, h39⟩ := L39 c1 hc1
  obtain ⟨C40, hC40, h40⟩ := L40 η hη hη1
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  rw [zero_add]
  -- `v`
  set w := min (1 / 2) (γ / (5 * C40 * C39)) with hw
  have hw0 : 0 < w := by positivity
  set v := w ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hsv : Real.sqrt v = w := Real.sqrt_sq hw0.le
  have hv4 : v ≤ 1 / 4 := by
    have : w ≤ 1 / 2 := min_le_left _ _
    rw [hv]; nlinarith
  have hvγ : C40 * (C39 * Real.sqrt v) ≤ γ / 5 := by
    rw [hsv]
    have : w ≤ γ / (5 * C40 * C39) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- `τ`
  set σy := (v / (4 * C36)) ^ 2 with hσy
  have hσy0 : 0 < σy := by positivity
  set τ := min (min (1 / 100) (η / 4)) (min (min (η * w) (γ * η / (5 * C40))) (σy * η / (4 * CG))) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ η * Real.sqrt v := by
    rw [hsv]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ4 : C40 * (τ / η) ≤ γ / 5 := by
    have : τ ≤ γ * η / (5 * C40) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [mul_div_assoc', div_le_iff₀ hη]; linarith
  have hτ5 : CG * (2 * τ / η) ≤ σy / 2 := by
    have : τ ≤ σy * η / (4 * CG) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [mul_div_assoc', div_le_iff₀ hη]; linarith
  -- `δ`
  set σn := min ((v * τ / (4 * C36)) ^ 2) ((γ / (5 * C40)) ^ 2) with hσn
  have hσn0 : 0 < σn := by positivity
  set δ := min (min (γ / 5) (v / (12 * C36))) (min (σn / (2 * CG + 1)) (σy / (2 * (3 * CG + 1)))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ γ / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : C36 * (3 * δ) ≤ v / 4 := by
    have : δ ≤ v / (12 * C36) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ3 : CG * (δ + δ) + δ ≤ σn := by
    have : δ ≤ σn / (2 * CG + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ4 : (3 * CG + 1) * δ ≤ σy / 2 := by
    have : δ ≤ σy / (2 * (3 * CG + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- thresholds
  obtain ⟨Nε, hext⟩ := hup δ hδ0
  obtain ⟨Y0, h10⟩ := h10 τ hτ0 (by linarith)
  obtain ⟨NG, hG⟩ := hG δ hδ0
  obtain ⟨N27, h27⟩ := L27 η cS τ δ hη hη1 hcS hτ0 hτ1 hδ0
  obtain ⟨N36, h36⟩ := h36 τ (v / 4) hτ0 hτ1 hτ2 (by positivity)
  obtain ⟨N38, h38⟩ := h38 η τ v hη hη1 hτ0 hτ1 hτ2 hv0 hv4
  obtain ⟨N39, h39⟩ := h39 η τ v hη hη1 hτ0 hτ2 hv0 hv4 hτ3
  obtain ⟨N40, h40⟩ := h40 τ (γ / 5) hτ0 hτ2 (by positivity)
  have ev : ∀ᶠ lo : ℝ in atTop, Y0 ≤ lo ^ (0.4 : ℝ) ∧ max 3 NG ≤ lo ^ (0.6 : ℝ) ∧ Nε ≤ lo ^ (0.3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Y0).and
      (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Nε))
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp ev
  obtain ⟨W, hW, hlen, hWE⟩ := L26 η hη hη1 β hlow δ hδ0
    (max Nv (max NG (max N27 (max N36 (max N38 (max N39 N40))))))
  obtain ⟨hY, hlo6, hlo3⟩ := hNv W.lo ((le_max_left _ _).trans hW.le_lo)
  have hlo := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hl0 : 0 < Real.log W.lo := by linarith [hW.one_lt_log]
  have hηl : 0 < η * Real.log W.lo := by positivity
  have hL := hW.len_pos hη
  have hWG : W.Adm η NG := hW.mono (by simp)
  -- the family
  obtain ⟨S, hS⟩ := h10 (Y5 W) hY 53 (Or.inl rfl)
  -- the lower window
  have hY5 : 0 < Y5 W := Real.rpow_pos_of_pos hlo _
  have hdiv : W.lo / Y5 W = W.lo ^ (0.6 : ℝ) := by
    unfold Y5
    rw [div_eq_iff (Real.rpow_pos_of_pos hlo _).ne', ← Real.rpow_add hlo]
    norm_num
  have hlogdiv : Real.log (W.lo / Y5 W) = 0.6 * Real.log W.lo := by
    rw [hdiv, Real.log_rpow hlo]
  have hWy : (Wy W).Adm η NG := by
    refine Win.Adm.div hη.le hWG hlen (Real.one_le_rpow hlo1 (by norm_num)) ?_ ?_ ?_
    · rw [hdiv]; exact (le_max_left _ _).trans hlo6
    · rw [hdiv]; exact (le_max_right _ _).trans hlo6
    · rw [hlogdiv]; nlinarith
  have hWylen : (Wy W).len = W.len := Win.len_div hY5.ne'
  -- L27 at level `Y5`
  have hκ : Nε ≤ W.lo ^ (1 - 0.4 * (1 + τ)) :=
    hlo3.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith))
  obtain ⟨hq, hWyE⟩ := h27 β δ δ Nε hδ0.le hδ0.le hext W (hW.mono (by simp)) (by linarith) hWE 0.4
    (by norm_num) (by norm_num) hκ 53 S (Or.inl rfl) hS
  -- Proposition G for both windows
  have hGn := hG β δ δ Nε hδ0.le hδ0.le hext W hWG (by linarith) hWE
    (hlo3.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)))
  have hGy := hG β δ (δ + δ + 2 * τ / η) Nε hδ0.le (by positivity) hext (Wy W) hWy
    (by
      rw [hWylen]
      change W.len ≤ 4 * η * Real.log (W.lo / Y5 W)
      rw [hlogdiv]; linarith)
    (by change _ ≤ (W.div (Y5 W)).E F; unfold Y5; linarith)
    (by
      change Nε ≤ (W.lo / Y5 W) ^ (1 / 2 : ℝ)
      rw [hdiv, ← Real.rpow_mul hlo.le]
      norm_num
      norm_num at hlo3
      exact hlo3)
  rw [hWylen] at hGy
  set ςn := CG * (δ + δ) + δ with hςn
  set ςy := CG * (δ + (δ + δ + 2 * τ / η)) + δ with hςy
  have hςn0 : 0 ≤ ςn := by positivity
  have hςy0 : 0 ≤ ςy := by positivity
  have hςyσ : ςy ≤ σy := by
    have : ςy = (3 * CG + 1) * δ + CG * (2 * τ / η) := by rw [hςy]; ring
    linarith
  have hsn : Real.sqrt ςn ≤ v * τ / (4 * C36) :=
    (Real.sqrt_le_sqrt (hδ3.trans (min_le_left _ _))).trans (Real.sqrt_sq (by positivity)).le
  have hsn' : Real.sqrt ςn ≤ γ / (5 * C40) :=
    (Real.sqrt_le_sqrt (hδ3.trans (min_le_right _ _))).trans (Real.sqrt_sq (by positivity)).le
  have hsy : Real.sqrt ςy ≤ v / (4 * C36) :=
    (Real.sqrt_le_sqrt hςyσ).trans (Real.sqrt_sq (by positivity)).le
  have hd := h36 W (hW.mono (by simp)) hlen 53 S (Or.inl rfl) hS ςn ςy (δ + δ + δ) hςn0 hςy0 hGn hGy hq
  have hdv : (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤ v := by
    refine hd.trans ?_
    have e1 : Real.sqrt ςn / τ ≤ v / (4 * C36) := by
      rw [div_le_iff₀ hτ0]; refine hsn.trans (le_of_eq ?_); ring
    have e2 : C36 * (v / (4 * C36)) = v / 4 := by field_simp
    have e3 : C36 * (Real.sqrt ςn / τ) ≤ v / 4 := by rw [← e2]; gcongr
    have e4 : C36 * Real.sqrt ςy ≤ v / 4 := by rw [← e2]; gcongr
    have e6 : C36 * (δ + δ + δ + Real.sqrt ςn / τ + Real.sqrt ςy) + v / 4 =
      C36 * (3 * δ) + C36 * (Real.sqrt ςn / τ) + C36 * Real.sqrt ςy + v / 4 := by ring
    rw [e6]; linarith
  obtain ⟨hUc, hUv⟩ := h38 W (hW.mono (by simp)) 53 S (Or.inl rfl) hS hdv
  have hρ := h39 W (hW.mono (by simp)) hUc hUv
  have hfin := h40 W (hW.mono (by simp)) hlen ςn (C39 * Real.sqrt v) hςn0 (by positivity) hGn hρ
  have e5 : C40 * Real.sqrt ςn ≤ γ / 5 := by
    calc C40 * Real.sqrt ςn ≤ C40 * (γ / (5 * C40)) := by gcongr
      _ = γ / 5 := by field_simp
  have e6 : C40 * (C39 * Real.sqrt v + Real.sqrt ςn + τ / η) + γ / 5 =
    C40 * (C39 * Real.sqrt v) + C40 * Real.sqrt ςn + C40 * (τ / η) + γ / 5 := by ring
  rw [e6] at hfin
  linarith

/-- **Proposition L** for `F`. -/
theorem PropL_F (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ ε := by
  obtain ⟨β, hβ0, hup, hlow⟩ := exists_beta η hη
  have hβ := beta_eq_zero η hη hη1 β hup hlow
  obtain ⟨N, hN⟩ := hup ε hε
  exact ⟨N, fun W hW => (hN W hW).trans (by linarith)⟩

theorem f_le_F_add (n : ℕ) : f n ≤ F n + ind (n ∈ G1) := by
  by_cases hU : n ∈ U
  · by_cases h : F n = f n
    · rw [h]; linarith [ind_nonneg (n ∈ G1)]
    · rw [ind_true (show n ∈ G1 from ⟨hU, h⟩)]; linarith [f_le_one n, F_nonneg n]
  · rw [f_eq_zero_of_not_U hU]; linarith [F_nonneg n, ind_nonneg (n ∈ G1)]

/-- **Proposition L.** -/
theorem PropL (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℝ, ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi →
    N ≤ W.lo → η * Real.log W.lo ≤ W.len → W.sum f ≤ ε * W.len := by
  set η' := min η (1 / 1000) with hη'
  have hη0 : 0 < η' := by positivity
  obtain ⟨N1, h1⟩ := PropL_F η' hη0 (min_le_right _ _) (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := PropD η' hη0 0 (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun W h3 hlt hN hl => ?_⟩
  have hl0 : 0 < Real.log W.lo := Real.log_pos (by linarith)
  refine cut_windows (N := max N1 N2) hη0 (min_le_right _ _) (show (21 / 10 : ℝ) ≤ 8 by norm_num) f
    (fun W' h3' hlt' hN' hl' hu' => ?_) W h3 hlt hN (le_trans ?_ hl)
  · have hA : W'.Adm η' (max N1 N2) := ⟨h3', hlt', hN', hl', hu'⟩
    have hL := hA.len_pos hη0
    rw [Win.sum_eq_E_mul hL]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    have e1 : W'.E f ≤ W'.E F + W'.mu G1 := by
      unfold Win.mu
      rw [← Win.E_add]
      exact Win.E_mono hL.le fun n _ => f_le_F_add n
    have e2 := h1 W' (hA.mono (le_max_left _ _))
    have e3 := (h2 W' (hA.mono (le_max_right _ _))).1.2.2.2.1
    linarith
  · gcongr; exact min_le_left _ _

end E424
