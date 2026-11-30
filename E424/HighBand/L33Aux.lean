module

public import E424.HighBand.L32
public import E424.Tools.T12

@[expose] public section

/-!
# Lemma 33, auxiliary: Gram row sums of the frequency vectors

`vR Y t x = g(x/Y) x^{-1-it}` on real `x`; `ww Y H t n` is its average over the shifts `j < H`.
`sS Y` is the summation range of L33. Everything here is about one level `Y`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `g(x/Y) x^{-1-it}` for real `x`, the summand of L33 without the coefficient `b`.
Zero unless `Y < x < 4Y`. -/
noncomputable def vR (Y t x : ℝ) : ℂ :=
  ((gw (x / Y) / x : ℝ) : ℂ) * Complex.exp (-(t * Real.log x : ℝ) * Complex.I)

/-- The average of `vR` over the shifts `j < H`, evaluated at `n`. -/
noncomputable def ww (Y : ℝ) (H : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  (H : ℂ)⁻¹ * ∑ j ∈ range H, vR Y t ((n : ℝ) - j)

/-- The summation range of L33: `(Y/2, 8Y]`. -/
noncomputable def sS (Y : ℝ) : Finset ℕ := Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊

lemma vR_eq_zero_of_le {Y t x : ℝ} (hY : 0 < Y) (h : x ≤ Y) : vR Y t x = 0 := by
  have : gw (x / Y) = 0 := gw_eq_zero (Or.inl ((div_le_one hY).2 h))
  simp [vR, this]

lemma vR_eq_zero_of_ge {Y t x : ℝ} (hY : 0 < Y) (h : 4 * Y ≤ x) : vR Y t x = 0 := by
  have : gw (x / Y) = 0 := gw_eq_zero (Or.inr ((le_div_iff₀ hY).2 (by linarith)))
  simp [vR, this]

/-- Points at distance at least `1` have distinct floors, so the weights `(1 + |t' - t|)^{-2}`
of such a set add up to a constant. -/
lemma sep_sum_le : ∃ C > 0, ∀ τ : Finset ℝ, (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∀ t ∈ τ, ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹ ≤ C := by
  have hsum : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have hnn : ∀ m : ℤ, 0 ≤ 1 / (m : ℝ) ^ 2 := fun m => by positivity
  refine ⟨1 + ∑' m : ℤ, 1 / (m : ℝ) ^ 2, by linarith [tsum_nonneg (L := SummationFilter.unconditional ℤ) hnn], fun τ hsep t ht => ?_⟩
  rw [← add_sum_erase τ _ ht]
  have hself : ((1 + |t - t|) ^ 2)⁻¹ = 1 := by simp
  rw [hself]
  have hmem : ∀ t' ∈ τ.erase t, t' ≠ t ∧ t' ∈ τ := fun t' h => ⟨ne_of_mem_erase h, mem_of_mem_erase h⟩
  -- the shifted floor `⌊t'⌋ - ⌊t⌋`
  set f : ℝ → ℤ := fun t' => ⌊t'⌋ - ⌊t⌋ with hf
  have hfinj : Set.InjOn f (τ.erase t : Set ℝ) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hmem a ha
    obtain ⟨hb1, hb2⟩ := hmem b hb
    have hfl : ⌊a⌋ = ⌊b⌋ := by simp only [hf] at hab; omega
    by_contra hne
    have := hsep a ha2 b hb2 hne
    have := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    linarith
  have hbound : ∀ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹ ≤ 1 / ((f t' : ℝ)) ^ 2 := by
    intro t' ht'
    obtain ⟨hne, hmem'⟩ := hmem t' ht'
    have hne0 : (f t' : ℝ) ≠ 0 := by
      intro h0
      have h0' : ⌊t'⌋ = ⌊t⌋ := by
        have : f t' = 0 := by exact_mod_cast h0
        simp only [hf] at this; omega
      have := hsep t' hmem' t ht hne
      have := Int.abs_sub_lt_one_of_floor_eq_floor h0'
      linarith
    have hle : |(f t' : ℝ)| ≤ 1 + |t' - t| := by
      have h1 := Int.floor_le t'
      have h2 := Int.lt_floor_add_one t'
      have h3 := Int.floor_le t
      have h4 := Int.lt_floor_add_one t
      have hfe : (f t' : ℝ) = (⌊t'⌋ : ℝ) - ⌊t⌋ := by simp [hf]
      rw [hfe, abs_le]
      have := le_abs_self (t' - t)
      have := neg_abs_le (t' - t)
      constructor <;> linarith [abs_nonneg (t' - t)]
    have hpos : 0 < (f t' : ℝ) ^ 2 := by positivity
    have hsq : (f t' : ℝ) ^ 2 ≤ (1 + |t' - t|) ^ 2 := by
      have := sq_abs (f t' : ℝ)
      nlinarith [abs_nonneg (f t' : ℝ)]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hsq
  have hrest : ∑ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹ ≤ ∑' m : ℤ, 1 / (m : ℝ) ^ 2 :=
    calc ∑ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹
        ≤ ∑ t' ∈ τ.erase t, 1 / (f t' : ℝ) ^ 2 := sum_le_sum hbound
      _ = ∑ m ∈ (τ.erase t).image f, 1 / (m : ℝ) ^ 2 := by rw [sum_image hfinj]
      _ ≤ ∑' m : ℤ, 1 / (m : ℝ) ^ 2 := Summable.sum_le_tsum _ (fun m _ => hnn m) hsum
  linarith

/-- Product of a `vR` with the conjugate of another, as one exponential. -/
lemma vR_mul_conj (Y t t' x x' : ℝ) :
    vR Y t x * starRingEnd ℂ (vR Y t' x') =
      ((gw (x / Y) * gw (x' / Y) / (x * x') : ℝ) : ℂ) *
        Complex.exp (((t' * Real.log x' - t * Real.log x : ℝ) : ℂ) * Complex.I) := by
  have hc : ∀ y : ℝ, starRingEnd ℂ (Complex.exp (-(y : ℂ) * Complex.I)) =
      Complex.exp ((y : ℂ) * Complex.I) := by
    intro y
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hE : Complex.exp (-((t * Real.log x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((t' * Real.log x' : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t' * Real.log x' - t * Real.log x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [vR, map_mul, Complex.conj_ofReal, hc]
  rw [← hE]
  push_cast
  ring

/-- The Gram sum of the shifted vectors over `sS Y` is `Y⁻¹` times the Gram function of L32. -/
lemma vR_gram_sum {Y : ℝ} (hY : 0 < Y) {j j' : ℕ} (hj : (j : ℝ) ≤ Y)
    (t t' : ℝ) :
    ∑ n ∈ sS Y, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      (Y : ℂ)⁻¹ * gram Y j j' t t' := by
  have hterm : ∀ n : ℕ, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      ((gw (((n : ℝ) - j) / Y) * gw (((n : ℝ) - j') / Y) / (((n : ℝ) - j) * ((n : ℝ) - j')) : ℝ) : ℂ) *
        Complex.exp (((t' * Real.log ((n : ℝ) - j') - t * Real.log ((n : ℝ) - j) : ℝ) : ℂ) *
          Complex.I) := fun n => vR_mul_conj Y t t' _ _
  have hset : ∑ n ∈ sS Y, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      ∑ n ∈ Icc 1 ⌊5 * Y⌋₊, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) := by
    have h58 : ⌊5 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
    refine (sum_subset subset_union_left ?_).trans (sum_subset subset_union_right ?_).symm
    · intro n hn hns
      have hn' : n ∈ Icc 1 ⌊5 * Y⌋₊ := (mem_union.1 hn).resolve_left hns
      rw [mem_Icc] at hn'
      have hn'' : n ≤ ⌊Y / 2⌋₊ := by
        by_contra h
        exact hns (mem_Ioc.2 ⟨by omega, by omega⟩)
      have hx : ((n : ℝ) - j) ≤ Y := by
        have : (n : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hn'').trans (Nat.floor_le (by positivity))
        linarith
      simp [vR_eq_zero_of_le hY hx]
    · intro n hn hnI
      have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
      rw [sS, mem_Ioc] at hn'
      have hgt : 5 * Y < n := by
        have h1 := Nat.lt_floor_add_one (5 * Y)
        have h2 : ⌊5 * Y⌋₊ + 1 ≤ n := by
          by_contra h
          exact hnI (mem_Icc.2 ⟨by omega, by omega⟩)
        have h3 : ((⌊5 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h2
        push_cast at h3
        linarith
      simp [vR_eq_zero_of_ge hY (by linarith : 4 * Y ≤ (n : ℝ) - j)]
  rw [hset, gram, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hY.ne' : (Y : ℂ) ≠ 0), one_mul]
  exact sum_congr rfl fun n _ => hterm n

/-- The Gram sum of the averaged vectors, expanded over the shifts. -/
lemma ww_gram_eq {Y : ℝ} (hY : 0 < Y) {H : ℕ} (hH : ∀ j ∈ range H, (j : ℝ) ≤ Y) (t t' : ℝ) :
    ∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n) =
      ((H : ℂ)⁻¹ * (H : ℂ)⁻¹) * ∑ j ∈ range H, ∑ j' ∈ range H,
        (Y : ℂ)⁻¹ * gram Y j j' t t' := by
  have hpt : ∀ n : ℕ, ww Y H t n * starRingEnd ℂ (ww Y H t' n) =
      ((H : ℂ)⁻¹ * (H : ℂ)⁻¹) * ∑ j ∈ range H, ∑ j' ∈ range H,
        vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) := by
    intro n
    unfold ww
    rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast, mul_mul_mul_comm, sum_mul_sum]
  rw [sum_congr rfl fun n _ => hpt n, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j' hj' => ?_
  exact vR_gram_sum hY (hH j hj) t t'

/-- Summing `(if j = j' then A else 0) + E` over `j, j' < H`. -/
lemma diag_sum (H : ℕ) (A E : ℝ) :
    ∑ j ∈ range H, ∑ j' ∈ range H, ((if j = j' then A else 0) + E) = H * A + H * H * E := by
  have hin : ∀ j ∈ range H, ∑ j' ∈ range H, ((if j = j' then A else 0) + E) = A + H * E := by
    intro j hj
    rw [sum_add_distrib, sum_ite_eq, if_pos hj, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Row sums of the Gram matrix of the averaged vectors `ww Y H` over a `1`-separated set of
frequencies in the L33 range: `C/(H Y)` from the diagonal shifts, `C Y^{-0.003}/Y` from the rest. -/
theorem ww_row_bound : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ Real.log Y →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
    (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
    ∀ t ∈ τ, ∑ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖ ≤
      C / (H * Y) + C * Y ^ (-(0.003 : ℝ)) / Y := by
  obtain ⟨Cs, hCs, hsep⟩ := sep_sum_le
  obtain ⟨C0, hC0, Y0, hL⟩ := L32
  refine ⟨C0 * Cs + C0, by positivity, max Y0 1, fun Y hY H hH hHlog τ hτ hsep' hcard t ht => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_right _ _) hY
  have hYY0 : Y0 ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := by linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hjlog : ∀ j ∈ range H, (j : ℝ) ≤ Real.log Y := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    linarith
  have hjY : ∀ j ∈ range H, (j : ℝ) ≤ Y := fun j hj =>
    (hjlog j hj).trans ((Real.log_le_sub_one_of_pos hY0).trans (by linarith))
  have hYn : ‖(Y : ℂ)⁻¹‖ = Y⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have hHn : ‖(H : ℂ)⁻¹‖ = (H : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hrow : ∀ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖ ≤
      ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
        H * H * (C0 * Y ^ (-(0.015 : ℝ))))) := by
    intro t' ht'
    rw [ww_gram_eq hY0 hjY t t', norm_mul, norm_mul, hHn]
    have hgb : ∀ j ∈ range H, ∀ j' ∈ range H, ‖gram Y j j' t t'‖ ≤
        (if j = j' then C0 / (1 + |t' - t|) ^ 2 else 0) + C0 * Y ^ (-(0.015 : ℝ)) :=
      fun j hj j' hj' => hL Y hYY0 j j' t t' (hjlog j hj) (hjlog j' hj')
        (hτ t ht).1 (hτ t ht).2 (hτ t' ht').1 (hτ t' ht').2
    have hsum : ‖∑ j ∈ range H, ∑ j' ∈ range H, (Y : ℂ)⁻¹ * gram Y j j' t t'‖ ≤
        Y⁻¹ * ∑ j ∈ range H, ∑ j' ∈ range H,
          ((if j = j' then C0 / (1 + |t' - t|) ^ 2 else 0) + C0 * Y ^ (-(0.015 : ℝ))) := by
      simp only [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => (norm_sum_le _ _).trans
        (sum_le_sum fun j' hj' => ?_))
      rw [norm_mul, hYn]
      exact mul_le_mul_of_nonneg_left (hgb j hj j' hj') (by positivity)
    rw [diag_sum] at hsum
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcalc : ∑ t' ∈ τ, ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
        H * H * (C0 * Y ^ (-(0.015 : ℝ))))) =
      ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 * ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹) +
        H * H * ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))))) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    ring
  have hpow : Y ^ (0.012 : ℝ) * Y ^ (-(0.015 : ℝ)) = Y ^ (-(0.003 : ℝ)) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hR : (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) ≤ C0 * Y ^ (-(0.003 : ℝ)) := by
    have hE0 : 0 ≤ Y ^ (-(0.015 : ℝ)) := by positivity
    calc (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) = C0 * ((τ.card : ℝ) * Y ^ (-(0.015 : ℝ))) := by
          ring
      _ ≤ C0 * (Y ^ (0.012 : ℝ) * Y ^ (-(0.015 : ℝ))) := by gcongr
      _ = C0 * Y ^ (-(0.003 : ℝ)) := by rw [hpow]
  have hSv := hsep τ hsep' t ht
  set Sv := ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹ with hSv_def
  have hkey : ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 * Sv) +
        H * H * ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))))) =
      C0 * Sv / (H * Y) + ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))) / Y := by
    field_simp
  have hC1 : C0 * Sv ≤ C0 * Cs + C0 := by
    nlinarith [mul_le_mul_of_nonneg_left hSv hC0.le]
  have hC2 : (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) ≤ (C0 * Cs + C0) * Y ^ (-(0.003 : ℝ)) := by
    have : 0 ≤ Y ^ (-(0.003 : ℝ)) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hC0.le hCs.le) this, mul_nonneg hC0.le this]
  calc ∑ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖
      ≤ ∑ t' ∈ τ, ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
          H * H * (C0 * Y ^ (-(0.015 : ℝ))))) := sum_le_sum hrow
    _ = _ := hcalc
    _ = C0 * Sv / (H * Y) + ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))) / Y := hkey
    _ ≤ (C0 * Cs + C0) / (H * Y) + (C0 * Cs + C0) * Y ^ (-(0.003 : ℝ)) / Y := by
      gcongr

/-- With `k = 1` the average is `vR` itself. -/
lemma ww_one (Y t : ℝ) (n : ℕ) : ww Y 1 t n = vR Y t n := by
  simp [ww]

/-- Summing a function against `vR` over `[1, 4Y]` is the same as over `sS Y`. -/
lemma icc_sum_eq_sS {Y : ℝ} (hY : 0 < Y) (g : ℕ → ℂ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, g y * vR Y t y = ∑ n ∈ sS Y, g n * vR Y t n := by
  refine (sum_subset subset_union_right ?_).trans (sum_subset subset_union_left ?_).symm
  · -- `n ∈ sS Y` outside `Icc 1 ⌊4Y⌋`: `n > 4Y`
    intro n hn hnI
    have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
    rw [sS, mem_Ioc] at hn'
    have hgt : 4 * Y < n := by
      have h1 := Nat.lt_floor_add_one (4 * Y)
      have h2 : ⌊4 * Y⌋₊ + 1 ≤ n := by
        by_contra h
        exact hnI (mem_Icc.2 ⟨by omega, by omega⟩)
      have h3 : ((⌊4 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h2
      push_cast at h3
      linarith
    simp [vR_eq_zero_of_ge hY hgt.le]
  · -- `n ∈ Icc 1 ⌊4Y⌋` outside `sS Y`: `n ≤ Y/2`
    intro n hn hns
    have hn' : n ∈ Icc 1 ⌊4 * Y⌋₊ := (mem_union.1 hn).resolve_left hns
    rw [mem_Icc] at hn'
    have h48 : ⌊4 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
    have hn'' : n ≤ ⌊Y / 2⌋₊ := by
      by_contra h
      exact hns (mem_Ioc.2 ⟨by omega, by omega⟩)
    have hx : (n : ℝ) ≤ Y := by
      have : (n : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hn'').trans (Nat.floor_le (by positivity))
      linarith
    simp [vR_eq_zero_of_le hY hx]

/-- The shifted sum: `∑_{y ∈ [1, 4Y]} b(y+j) vR(y) = ∑_{n ∈ sS Y} b(n) vR(n-j)`. -/
lemma shift_sum {Y : ℝ} (hY : 0 < Y) {j : ℕ} (hj : (j : ℝ) ≤ Y) (b : ℕ → ℂ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, b (y + j) * vR Y t y =
      ∑ n ∈ sS Y, b n * vR Y t ((n : ℝ) - j) := by
  have hinj : ∀ a ∈ Icc 1 ⌊4 * Y⌋₊, ∀ c ∈ Icc 1 ⌊4 * Y⌋₊, a + j = c + j → a = c :=
    fun a _ c _ h => by omega
  have hLHS : ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, b (y + j) * vR Y t y =
      ∑ n ∈ (Icc 1 ⌊4 * Y⌋₊).image (· + j), b n * vR Y t ((n : ℝ) - j) := by
    rw [sum_image (fun a ha c hc h => hinj a ha c hc h)]
    refine sum_congr rfl fun y _ => ?_
    congr 2
    push_cast
    ring
  have h48 : ⌊4 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hmemb : ∀ y ∈ Icc 1 ⌊4 * Y⌋₊, y + j ≤ ⌊8 * Y⌋₊ := fun y hy => by
    rw [mem_Icc] at hy
    have h1 : (y : ℝ) ≤ 4 * Y := (Nat.le_floor_iff (by linarith)).1 hy.2
    have h2 : ((y + j : ℕ) : ℝ) ≤ 8 * Y := by push_cast; linarith
    exact Nat.le_floor h2
  rw [hLHS]
  refine (sum_subset subset_union_right ?_).trans (sum_subset subset_union_left ?_).symm
  · -- `n ∈ sS Y` outside the image: `n - j` lies outside `(Y, 4Y)`
    intro n hn hnI
    have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
    by_cases hx : (n : ℝ) - j ≤ Y
    · simp [vR_eq_zero_of_le hY hx]
    by_cases hx4 : 4 * Y ≤ (n : ℝ) - j
    · simp [vR_eq_zero_of_ge hY hx4]
    exfalso
    replace hx := not_le.1 hx
    replace hx4 := not_le.1 hx4
    have hjn : j < n := by
      have : (j : ℝ) < n := by linarith
      exact_mod_cast this
    have hy1 : 1 ≤ n - j := by
      have : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjn.le]; linarith
      exact_mod_cast this
    have hy4 : n - j ≤ ⌊4 * Y⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hjn.le]; linarith)
    apply hnI
    refine mem_image.2 ⟨n - j, mem_Icc.2 ⟨hy1, hy4⟩, ?_⟩
    omega
  · -- `n` in the image outside `sS Y`: the shifted point is `≤ Y/2`
    intro n hn hns
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ((mem_union.1 hn).resolve_left hns)
    have hy' := hmemb y hy
    have hle : y + j ≤ ⌊Y / 2⌋₊ := by
      by_contra h
      exact hns (mem_Ioc.2 ⟨by omega, hy'⟩)
    have hy2 : (y : ℝ) ≤ Y / 2 := by
      have h1 : ((y + j : ℕ) : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hle).trans (Nat.floor_le (by positivity))
      have h2 : ((y + j : ℕ) : ℝ) = (y : ℝ) + j := by push_cast; ring
      linarith
    simp [vR_eq_zero_of_le hY (hy2.trans (by linarith))]

end E424
