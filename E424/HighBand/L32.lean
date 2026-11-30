module

public import E424.HighBand.L32Aux2

@[expose] public section

/-!
# Section 8 of the outline: L32
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `g((y-j)/Y) g((y-j')/Y) (y-j)^{-1-it} (y-j')^{-1+it'}` summed over `y`, times `Y`. -/
noncomputable def gram (Y : ℝ) (j j' : ℕ) (t t' : ℝ) : ℂ :=
  (Y : ℂ) * ∑ y ∈ Icc 1 ⌊5 * Y⌋₊,
    ((gw (((y : ℝ) - j) / Y) * gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j) * ((y : ℝ) - j')) : ℝ) : ℂ) *
      Complex.exp (((t' * Real.log ((y : ℝ) - j') - t * Real.log ((y : ℝ) - j) : ℝ) : ℂ) * Complex.I)

/-- The Gram sum is a Riemann sum of `HH`, up to a unimodular constant. -/
theorem gram_eq {Y : ℝ} (hY : 0 < Y) (j j' : ℕ) (t t' : ℝ) :
    gram Y j j' t t' = Complex.exp ((((t' - t) * Real.log Y : ℝ) : ℂ) * Complex.I) *
      ((Y : ℂ)⁻¹ * ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH (((j : ℝ) - j') / Y) t t' (((y : ℝ) - j') / Y)) := by
  rw [gram, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hv : ((y : ℝ) - j') / Y - ((j : ℝ) - j') / Y = ((y : ℝ) - j) / Y := by ring
  rw [HH, hv]
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  by_cases h1 : ((y : ℝ) - j) / Y ≤ 1
  · simp [gw_eq_zero (Or.inl h1), qw_eq_zero (Or.inl h1)]
  by_cases h2 : ((y : ℝ) - j') / Y ≤ 1
  · simp [gw_eq_zero (Or.inl h2), qw_eq_zero (Or.inl h2)]
  rw [not_le, lt_div_iff₀ hY] at h1 h2
  have p1 : 0 < (y : ℝ) - j := by linarith
  have p2 : 0 < (y : ℝ) - j' := by linarith
  rw [Real.log_div p1.ne' hY.ne', Real.log_div p2.ne' hY.ne', qw, qw]
  have e1 : (gw (((y : ℝ) - j) / Y) * gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j) * ((y : ℝ) - j')) : ℝ) =
      Y⁻¹ * Y⁻¹ * (gw (((y : ℝ) - j) / Y) / (((y : ℝ) - j) / Y) *
        (gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j') / Y))) := by
    field_simp
  have e2 : (((t' * Real.log ((y : ℝ) - j') - t * Real.log ((y : ℝ) - j) : ℝ) : ℂ) * Complex.I) =
      (((t' - t) * Real.log Y : ℝ) : ℂ) * Complex.I +
      ((t' * (Real.log ((y : ℝ) - j') - Real.log Y) - t * (Real.log ((y : ℝ) - j) - Real.log Y) : ℝ) : ℂ)
        * Complex.I := by
    push_cast; ring
  rw [e1, e2, Complex.exp_add]
  generalize gw (((y : ℝ) - j) / Y) / (((y : ℝ) - j) / Y) *
        (gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j') / Y)) = g
  push_cast
  field_simp

theorem gram_norm {Y : ℝ} (hY : 0 < Y) (j j' : ℕ) (t t' : ℝ) :
    ‖gram Y j j' t t'‖ = ‖(Y : ℂ)⁻¹ *
      ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH (((j : ℝ) - j') / Y) t t' (((y : ℝ) - j') / Y)‖ := by
  rw [gram_eq hY, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem gram_symm (Y : ℝ) (j j' : ℕ) (t t' : ℝ) :
    ‖gram Y j j' t t'‖ = ‖gram Y j' j t' t‖ := by
  rw [← Complex.norm_conj, gram, gram, map_mul, map_sum, Complex.conj_ofReal]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

theorem gram_tsum {Y : ℝ} (hY : 0 < Y) {j' : ℕ} (hj : (j' : ℝ) ≤ Y) (κ t t' : ℝ) :
    ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) =
      ∑' n : ℤ, HH κ t t' (((n : ℝ) - j') / Y) := by
  rw [tsum_eq_sum (s := (Icc 1 ⌊5 * Y⌋₊).map Nat.castEmbedding), sum_map]
  · simp
  · intro n hn
    by_contra hc
    have h1 : 1 < ((n : ℝ) - j') / Y := by
      by_contra h; exact hc (HH_eq_zero (Or.inl (not_lt.1 h)))
    have h2 : ((n : ℝ) - j') / Y < 4 := by
      by_contra h; exact hc (HH_eq_zero (Or.inr (not_lt.1 h)))
    rw [lt_div_iff₀ hY] at h1
    rw [div_lt_iff₀ hY] at h2
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    refine hn (mem_map.2 ⟨m, mem_Icc.2 ⟨by omega, Nat.le_floor ?_⟩, rfl⟩)
    simp only [Int.cast_natCast] at h2
    linarith

theorem gram_Ioc {Y : ℝ} (hY : 0 < Y) (j' : ℕ) (κ t t' : ℝ) :
    ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) =
      ∑ y ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) := by
  symm
  refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
  · rw [mem_Ioc] at hy; rw [mem_Icc]; omega
  · rw [mem_Icc] at hy
    rw [mem_Ioc, not_and_or] at hy'
    have h : y ≤ ⌊Y⌋₊ := by omega
    have h := (Nat.le_floor_iff hY.le).1 h
    refine HH_eq_zero (Or.inl ?_)
    rw [div_le_one hY]
    linarith [(Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]

theorem L32_large_Y : ∃ Y0 : ℝ, ∀ Y ≥ Y0, 2 ≤ Y ∧ 2 ≤ Y ^ (0.14 : ℝ) ∧
    800 * Real.log Y ≤ Y ^ (0.04 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.04 by norm_num)).bound
    (show (0 : ℝ) < 1 / 800 by norm_num)
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.14 by norm_num)).eventually_ge_atTop 2
  obtain ⟨Y0, h⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨Y0, fun Y hY => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := h Y hY
  refine ⟨c, b, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (by positivity)] at a
  linarith

/-- The facts about the parameters used in all cases. -/
theorem L32_kappa_bounds {Y : ℝ} (hY2 : 2 ≤ Y) (hlog : 800 * Real.log Y ≤ Y ^ (0.04 : ℝ))
    {j j' : ℕ} {t : ℝ} (hj : (j : ℝ) ≤ Real.log Y) (hj' : (j' : ℝ) ≤ Real.log Y)
    (ht : |t| ≤ Y ^ (1.86 : ℝ)) :
    |((j : ℝ) - j') / Y| ≤ 1 / 4 ∧ 800 * |t * (((j : ℝ) - j') / Y)| ≤ Y ^ (0.9 : ℝ) ∧
      (j' : ℝ) ≤ Y / 4 := by
  have hY0 : 0 < Y := by linarith
  have hY4 : Y ^ (0.04 : ℝ) ≤ Y := by
    conv_rhs => rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hl0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hd : |(j : ℝ) - j'| ≤ Real.log Y := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]
  refine ⟨?_, ?_, by linarith⟩
  · rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0]; linarith
  · rw [abs_mul, abs_div, abs_of_pos hY0]
    calc 800 * (|t| * (|(j : ℝ) - j'| / Y)) ≤ 800 * (Y ^ (1.86 : ℝ) * (Real.log Y / Y)) := by gcongr
      _ = Y ^ (1.86 : ℝ) / Y * (800 * Real.log Y) := by ring
      _ ≤ Y ^ (1.86 : ℝ) / Y * Y ^ (0.04 : ℝ) := by gcongr
      _ = Y ^ (0.9 : ℝ) := by
        rw [← Real.rpow_sub_one hY0.ne', ← Real.rpow_add hY0]; norm_num

/-- Small difference: the sum is the integral. -/
theorem L32_small_diff : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y → |t| ≤ Y ^ (1.86 : ℝ) →
    |t' - t| ≤ Y ^ (0.9 : ℝ) →
    ‖gram Y j j' t t'‖ ≤ ‖∫ v, HH (((j : ℝ) - j') / Y) t t' v‖ + C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := HH_riemann
  refine ⟨9 * C, by positivity, fun Y hY2 hlog j j' t t' hj hj' ht hu => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hb := h _ t t' Y j' k1 hY0
  rw [gram_norm hY0, gram_tsum hY0 (by linarith)]
  set κ := ((j : ℝ) - j') / Y
  set P := Y ^ (0.9 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by norm_num)
  have e : (Y ^ 2)⁻¹ * P ^ 2 = Y ^ (-(0.2 : ℝ)) := by
    rw [hP, ← Real.rpow_natCast Y 2, ← Real.rpow_neg hY0.le, ← Real.rpow_natCast (Y ^ (0.9 : ℝ)) 2,
      ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    norm_num
  have e2 : Y ^ (-(0.2 : ℝ)) ≤ Y ^ (-(0.015 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hb2 : C * (Y ^ 2)⁻¹ * (1 + |t' - t| + |t * κ|) ^ 2 ≤ 9 * C * Y ^ (-(0.015 : ℝ)) := by
    calc _ ≤ C * (Y ^ 2)⁻¹ * (P + P + P) ^ 2 := by
          gcongr
          linarith [abs_nonneg (t * κ)]
      _ = 9 * C * ((Y ^ 2)⁻¹ * P ^ 2) := by ring
      _ ≤ _ := by rw [e]; gcongr
  linarith [norm_le_norm_add_norm_sub' ((Y : ℂ)⁻¹ * ∑' n : ℤ, HH κ t t' (((n : ℝ) - j') / Y))
    (∫ v, HH κ t t' v)]

/-- Off-diagonal, small difference, after choosing the sign. -/
theorem L32_off_diag : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    Y ^ (1.03 : ℝ) ≤ |t| → |t| ≤ Y ^ (1.86 : ℝ) → |t' - t| ≤ Y ^ (0.9 : ℝ) →
    0 < t * ((j : ℝ) - j') → ‖gram Y j j' t t'‖ ≤ C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := L32_small_diff
  obtain ⟨C2, hC2, h2⟩ := L32_caseB
  refine ⟨C1 + C2, by positivity, fun Y hY2 hlog j j' t t' hj hj' ht0 ht hu hpos => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hp : t * (((j : ℝ) - j') / Y) = t * ((j : ℝ) - j') / Y := by ring
  have hpos' : 0 < t * (((j : ℝ) - j') / Y) := by rw [hp]; positivity
  have hb := h2 _ t t' k1 hpos'
  have hk : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
    have hne : (j : ℤ) - j' ≠ 0 := by
      intro h0
      have : (j : ℝ) - j' = 0 := by exact_mod_cast h0
      rw [this, mul_zero] at hpos; exact lt_irrefl _ hpos
    have := Int.one_le_abs hne
    exact_mod_cast this
  have hge : Y ^ (0.015 : ℝ) ≤ Real.sqrt (t * (((j : ℝ) - j') / Y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, hp, ← abs_of_pos hpos, abs_mul, le_div_iff₀ hY0,
      ← Real.rpow_add_one hY0.ne']
    calc _ = Y ^ (1.03 : ℝ) := by norm_num
      _ ≤ |t| * 1 := by rw [mul_one]; exact ht0
      _ ≤ _ := by gcongr
  have hb2 : C2 / Real.sqrt (t * (((j : ℝ) - j') / Y)) ≤ C2 * Y ^ (-(0.015 : ℝ)) := by
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv]
    gcongr
  linarith [h1 Y hY2 hlog j j' t t' hj hj' ht hu]

/-- Large difference, after choosing the sign. -/
theorem L32_large_diff : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 2 ≤ Y ^ (0.14 : ℝ) →
    800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    |t| ≤ Y ^ (1.86 : ℝ) → |t'| ≤ Y ^ (1.86 : ℝ) → Y ^ (0.9 : ℝ) < t - t' →
    ‖gram Y j j' t t'‖ ≤ C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := L32_caseC
  refine ⟨3 * C, by positivity, fun Y hY2 h14 hlog j j' t t' hj hj' ht ht' hu => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hP0 : 0 < Y ^ (0.9 : ℝ) := by positivity
  have hle : t - t' ≤ 2 * Y ^ (1.86 : ℝ) := by linarith [(abs_le.1 ht).2, (abs_le.1 ht').1]
  have h2 : 2 * Y ^ (1.86 : ℝ) ≤ Y ^ 2 := by
    calc 2 * Y ^ (1.86 : ℝ) ≤ Y ^ (0.14 : ℝ) * Y ^ (1.86 : ℝ) := by gcongr
      _ = Y ^ 2 := by rw [← Real.rpow_add hY0, ← Real.rpow_natCast]; norm_num
  have hb := h _ t t' Y j' k1 hY1 (Nat.cast_nonneg _) k3 (by linarith) (by linarith) (by linarith)
  rw [gram_norm hY0, gram_Ioc hY0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hY0]
  have s1 : Real.sqrt (t - t') ≤ 2 * Y ^ (0.93 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast (Y ^ (0.93 : ℝ)),
      ← Real.rpow_mul hY0.le]
    norm_num at hle ⊢
    linarith [Real.rpow_nonneg hY0.le (93 / 50 : ℝ)]
  have s2 : Y ^ (0.45 : ℝ) ≤ Real.sqrt (t - t') := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num at hu ⊢
    linarith
  have m1 : Y⁻¹ * Y ^ (0.93 : ℝ) ≤ Y ^ (-(0.015 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have m2 : Y⁻¹ * (Y / Y ^ (0.45 : ℝ)) ≤ Y ^ (-(0.015 : ℝ)) := by
    rw [← mul_div_assoc, inv_mul_cancel₀ hY0.ne', one_div, ← Real.rpow_neg hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  calc _ ≤ Y⁻¹ * (C * (2 * Y ^ (0.93 : ℝ) + Y / Y ^ (0.45 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        gcongr
    _ = C * (2 * (Y⁻¹ * Y ^ (0.93 : ℝ)) + Y⁻¹ * (Y / Y ^ (0.45 : ℝ))) := by ring
    _ ≤ C * (2 * Y ^ (-(0.015 : ℝ)) + Y ^ (-(0.015 : ℝ))) := by gcongr
    _ = _ := by ring

/-- **Lemma 32** (Gram bound), the three cases of the outline merged. -/
theorem L32 : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ (j j' : ℕ) (t t' : ℝ),
    (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    Y ^ (1.03 : ℝ) ≤ |t| → |t| ≤ Y ^ (1.86 : ℝ) → Y ^ (1.03 : ℝ) ≤ |t'| → |t'| ≤ Y ^ (1.86 : ℝ) →
    ‖gram Y j j' t t'‖ ≤ (if j = j' then C / (1 + |t' - t|) ^ 2 else 0) + C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨Y0, hY0⟩ := L32_large_Y
  obtain ⟨C1, hC1, h1⟩ := L32_small_diff
  obtain ⟨CA, hCA, hA⟩ := L32_caseA
  obtain ⟨CB, hCB, hB⟩ := L32_off_diag
  obtain ⟨CC, hCC, hC⟩ := L32_large_diff
  refine ⟨C1 + CA + CB + CC, by positivity, Y0, fun Y hY j j' t t' hj hj' ht0 ht ht0' ht' => ?_⟩
  obtain ⟨hY2, h14, hlog⟩ := hY0 Y hY
  have hYpos : 0 < Y := by linarith
  set ε := Y ^ (-(0.015 : ℝ))
  have hε : 0 < ε := by positivity
  have hcard : ∀ D, D ≤ C1 + CA + CB + CC → ‖gram Y j j' t t'‖ ≤ D * ε →
      ‖gram Y j j' t t'‖ ≤ (if j = j' then (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 else 0) +
        (C1 + CA + CB + CC) * ε := fun D hD h => by
    have : (0 : ℝ) ≤ if j = j' then (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 else 0 := by
      split_ifs <;> positivity
    nlinarith
  rcases le_or_gt |t' - t| (Y ^ (0.9 : ℝ)) with hu | hu
  · by_cases hjj : j = j'
    · subst hjj
      have a := h1 Y hY2 hlog j j t t' hj hj ht hu
      rw [sub_self, zero_div] at a
      rw [if_pos rfl]
      have b : CA / (1 + |t' - t|) ^ 2 ≤ (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 := by
        gcongr; linarith
      have c : C1 * ε ≤ (C1 + CA + CB + CC) * ε := by gcongr; linarith
      exact (a.trans (add_le_add ((hA t t').trans b) c))
    · refine hcard CB (by linarith) ?_
      have hlt : Y ^ (0.9 : ℝ) < Y ^ (1.03 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      have hsq : (t' - t) ^ 2 < t ^ 2 := sq_lt_sq.2 (by linarith)
      have htt : 0 < t * t' := by nlinarith [sq_nonneg t']
      have ht00 : t ≠ 0 := fun h => by simp [h] at htt
      have hjne : (j : ℝ) - j' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjj)
      rcases lt_or_gt_of_ne (mul_ne_zero ht00 hjne) with hneg | hpos
      · rw [gram_symm]
        refine hB Y hY2 hlog j' j t' t hj' hj ht0' ht' (by rwa [abs_sub_comm]) ?_
        by_contra hcon
        have hcon := not_lt.1 hcon
        have e : (t * t') * ((j : ℝ) - j') ^ 2 = (t * ((j : ℝ) - j')) * (t' * ((j : ℝ) - j')) := by
          ring
        have p : 0 < (t * t') * ((j : ℝ) - j') ^ 2 := by positivity
        nlinarith
      · exact hB Y hY2 hlog j j' t t' hj hj' ht0 ht hu hpos
  · refine hcard CC (by linarith) ?_
    rcases lt_abs.1 hu with h | h
    · rw [gram_symm]
      exact hC Y hY2 h14 hlog j' j t' t hj' hj ht' ht h
    · exact hC Y hY2 h14 hlog j j' t t' hj hj' ht ht' (by linarith)

end E424
