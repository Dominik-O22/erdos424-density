module

public import E424.HighBand.L33Aux

@[expose] public section

/-!
# Section 8 of the outline: L33

Split `b = (b - b̃) + b̃` with `b̃` the `H`-average. Duality (`T12_duality`) bounds the centred part by
the row sums of the Gram matrix of `vR` (`ww Y 1`), and the averaged part by those of `ww Y H`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- The `H`-average `b̃(y) = H⁻¹ ∑_{j<H} b(y+j)` of L33. -/
noncomputable def avgB (b : ℕ → ℝ) (H y : ℕ) : ℝ := (∑ j ∈ range H, b (y + j)) / H

/-- The centred part `b(y) - b̃(y)` of L33. -/
noncomputable def cen (b : ℕ → ℝ) (H y : ℕ) : ℝ := b y - avgB b H y

lemma summand_eq (Y t : ℝ) (b : ℕ → ℝ) (y : ℕ) :
    ((gw ((y : ℝ) / Y) * b y / y : ℝ) : ℂ) * nit y t = (b y : ℂ) * vR Y t y := by
  unfold nit vR
  push_cast
  ring

lemma norm_ofReal_sq' (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma norm_add_sq_le' (A B : ℂ) : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have := norm_add_le A B
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg (A + B), sq_nonneg (‖A‖ - ‖B‖)]

/-- The averaged part, summed against `vR`, is the average of `ww`. -/
lemma avg_part_eq {Y : ℝ} (hY : 0 < Y) {H : ℕ} (hH : ∀ j ∈ range H, (j : ℝ) ≤ Y)
    (b : ℕ → ℝ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := by
  have h1 : ∀ y : ℕ, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      (H : ℂ)⁻¹ * ∑ j ∈ range H, (b (y + j) : ℂ) * vR Y t y := by
    intro y
    simp only [avgB, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [div_eq_inv_mul, mul_assoc, sum_mul]
  have h2 : ∀ n : ℕ, (b n : ℂ) * ww Y H t n =
      (H : ℂ)⁻¹ * ∑ j ∈ range H, (b n : ℂ) * vR Y t ((n : ℝ) - j) := by
    intro n
    unfold ww
    rw [mul_left_comm, mul_sum]
  rw [sum_congr rfl fun y _ => h1 y, sum_congr rfl fun n _ => h2 n, ← mul_sum, ← mul_sum]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j hj => shift_sum hY (hH j hj) (fun n => (b n : ℂ)) t

/-- **Lemma 33** (few frequencies at level `Y`). -/
theorem L33 : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ,
    (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
    (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
    ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ Real.log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
    ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2 ≤
      C / H + C * Y ^ (-(0.003 : ℝ)) +
      C / Y * ∑ y ∈ Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ range H, b (y + j)) / H) ^ 2 := by
  obtain ⟨Cw, hCw, Y0, hw⟩ := ww_row_bound
  refine ⟨16 * Cw, by positivity, max (max Y0 1) (Real.exp 1),
    fun Y hY τ hτ hsep hcard H hH hHlog b hb => ?_⟩
  have hYY0 : Y0 ≤ Y := le_trans (le_trans (le_max_left Y0 1) (le_max_left _ _)) hY
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_trans (le_max_right Y0 1) (le_max_left _ _)) hY
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    exact hYe
  have hHY : ∀ j ∈ range H, (j : ℝ) ≤ Y := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    have h2 := Real.log_le_sub_one_of_pos hY0
    linarith
  have hΔ0 : ∀ K : ℕ, (0 : ℝ) ≤ Cw / ((K : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y := fun K =>
    add_nonneg (div_nonneg hCw.le (mul_nonneg (Nat.cast_nonneg _) hY0.le))
      (div_nonneg (mul_nonneg hCw.le (Real.rpow_nonneg hY0.le _)) hY0.le)
  have hΔ1 := hw Y hYY0 1 le_rfl (by exact_mod_cast hlog1) τ hτ hsep hcard
  have hΔ2 := hw Y hYY0 H hH hHlog τ hτ hsep hcard
  set D1 := Cw / (((1 : ℕ) : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y with hD1
  set D2 := Cw / ((H : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y with hD2
  have hD1nn : 0 ≤ D1 := hΔ0 1
  have hD2nn : 0 ≤ D2 := hΔ0 H
  -- the two duality bounds
  have hTA : ∑ r ∈ τ, ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 r n‖ ^ 2 ≤
      D1 * ∑ n ∈ sS Y, ‖((cen b H n : ℝ) : ℂ)‖ ^ 2 :=
    T12_duality ℝ (sS Y) τ (ww Y 1) (fun n => ((cen b H n : ℝ) : ℂ)) D1 hD1nn hΔ1
  have hTB : ∑ r ∈ τ, ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H r n‖ ^ 2 ≤
      D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 :=
    T12_duality ℝ (sS Y) τ (ww Y H) (fun n => (b n : ℂ)) D2 hD2nn hΔ2
  simp only [norm_ofReal_sq'] at hTA
  -- the split of the summand
  have hdiff : ∀ y : ℕ, ((b y : ℝ) : ℂ) = ((cen b H y : ℝ) : ℂ) + ((avgB b H y : ℝ) : ℂ) :=
    fun y => by simp only [cen]; push_cast; ring
  have hA_part : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((cen b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n := fun t =>
    (icc_sum_eq_sS hY0 _ t).trans (sum_congr rfl fun n _ => by rw [ww_one])
  have hB_part : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := fun t => avg_part_eq hY0 hHY b t
  have hsplit : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t =
      (∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n) +
        ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := by
    intro t
    rw [← hA_part t, ← hB_part t, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [summand_eq, hdiff y]
    ring
  -- `b̃` and `b - b̃` have their norms bounded
  have hNb : ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 ≤ 8 * Y := by
    have hcard : (sS Y).card ≤ ⌊8 * Y⌋₊ := by
      rw [sS, Nat.card_Ioc]
      exact Nat.sub_le _ _
    have hle : ((sS Y).card : ℝ) ≤ 8 * Y :=
      (Nat.cast_le.2 hcard).trans (Nat.floor_le (by linarith))
    calc ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 ≤ ∑ n ∈ sS Y, (1 : ℝ) := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_ofReal_sq' (b n)]
          exact pow_le_one₀ (hb n).1 (hb n).2
      _ = ((sS Y).card : ℝ) := by simp
      _ ≤ 8 * Y := hle
  have hD1le : D1 ≤ 2 * Cw / Y := by
    have hE : Y ^ (-(0.003 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
    have h1 : Cw * Y ^ (-(0.003 : ℝ)) / Y ≤ Cw / Y :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hCw.le hE) hY0.le
    have h2 : Cw / (((1 : ℕ) : ℝ) * Y) = Cw / Y := by simp
    rw [hD1, h2]
    have h3 : 2 * Cw / Y = Cw / Y + Cw / Y := by ring
    linarith
  have hQn0 : 0 ≤ ∑ n ∈ sS Y, (cen b H n) ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  have hfinal1 : 2 * (D1 * ∑ n ∈ sS Y, (cen b H n) ^ 2) ≤
      16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hD1le hQn0
    have h2 : 0 ≤ Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 :=
      mul_nonneg (div_nonneg hCw.le hY0.le) hQn0
    have h5 : 16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 = 16 * (Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2) := by
      ring
    have h6 : 2 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 = 2 * (Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2) := by
      ring
    rw [h5]
    linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 by norm_num)]
  have hfinal2 : 2 * (D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2) ≤
      16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) := by
    have hHne : (H : ℝ) ≠ 0 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hNb hD2nn
    have h2 : 2 * (D2 * (8 * Y)) = 16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) := by
      rw [hD2]
      field_simp
      ring
    nlinarith
  calc ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2
      = ∑ t ∈ τ, ‖(∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n) +
          ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2 :=
        sum_congr rfl fun t _ => by rw [hsplit t]
    _ ≤ ∑ t ∈ τ, (2 * ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n‖ ^ 2 +
          2 * ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2) :=
        sum_le_sum fun t _ => norm_add_sq_le' _ _
    _ = 2 * ∑ t ∈ τ, ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n‖ ^ 2 +
          2 * ∑ t ∈ τ, ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (D1 * ∑ n ∈ sS Y, (cen b H n) ^ 2) + 2 * (D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hTA (by norm_num))
          (mul_le_mul_of_nonneg_left hTB (by norm_num))
    _ ≤ 16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 + (16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ))) :=
        add_le_add hfinal1 hfinal2
    _ = 16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) +
          16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 := by ring

end E424
