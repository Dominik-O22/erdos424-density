module

public import E424.DirichletError.L29AuxD
public import E424.DivisorMoments.Moments
public import E424.Tools.T4

@[expose] public section

/-!
# Lemma 30 helpers (owner: h17)

Cells `S2_v` of the block `S`, the Lipschitz replacement error `Cell`, and its Dirichlet expansion.
Decomposition used by `L30`: `Fp N = m⁻¹ ∑_{v < M} Pv v · Fp (scaleV N v) + Cell + Err`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- Cell index of `s`: the `v` with `s ∈ S2_v` (the same index as `Pv`). -/
noncomputable def cellOf (lo : ℝ) (s : ℕ) : ℕ := ⌊xi lo * Real.log s⌋₊

/-- Scale of cell `v`: `N_v = N e^{-v/ξ}`. -/
noncomputable def scaleV (lo N : ℝ) (v : ℕ) : ℝ := N * Real.exp (-(v : ℝ) / xi lo)

/-- Number of cells: `cellOf lo s < cellCount lo` for every `s ≤ K2^200`. -/
noncomputable def cellCount (lo : ℝ) : ℕ := ⌊xi lo * (200 * Real.log (K2 lo))⌋₊ + 1

/-- The Lipschitz replacement error: `m_S⁻¹ ∑_{s ∈ S} s^{-1-it} (F_{N/s} - F_{N_{v(s)}})`. -/
noncomputable def Cell (lo : ℝ) (S : Finset ℕ) (N t : ℝ) : ℂ :=
  (((ms S)⁻¹ : ℝ) : ℂ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t *
    (Fp (N / s) t - Fp (scaleV lo N (cellOf lo s)) t)

/-- Real coefficient of `m^{-it}` in `Cell`: `m_S⁻¹ m⁻¹ ∑_{s ∈ S, s ∣ m} (g(m/N) - g(m/(s N_{v(s)}))) F(m/s)`. -/
noncomputable def cellCoeff (lo : ℝ) (S : Finset ℕ) (N : ℝ) (m : ℕ) : ℝ :=
  (ms S)⁻¹ * (1 / (m : ℝ)) * ∑ s ∈ S with s ∣ m,
    (gw ((m : ℝ) / N) - gw ((m : ℝ) / (s * scaleV lo N (cellOf lo s)))) * F (m / s)

/-- Cauchy-Schwarz over cells: with `|P_v| ≤ thr` for all `v`, the cell sum is controlled by its
number of terms. -/
theorem cell_cs (P a : ℕ → ℂ) (M : ℕ) (thr : ℝ) (hP : ∀ v, ‖P v‖ ≤ thr) :
    ‖∑ v ∈ range M, P v * a v‖ ^ 2 ≤ M * thr ^ 2 * ∑ v ∈ range M, ‖a v‖ ^ 2 := by
  have h1 : ‖∑ v ∈ range M, P v * a v‖ ≤ ∑ v ∈ range M, ‖P v‖ * ‖a v‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 : (∑ v ∈ range M, ‖P v‖ * ‖a v‖) ^ 2 ≤
      (∑ v ∈ range M, ‖P v‖ ^ 2) * (∑ v ∈ range M, ‖a v‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ v ∈ range M, ‖P v‖ ^ 2 ≤ M * thr ^ 2 := by
    calc ∑ v ∈ range M, ‖P v‖ ^ 2 ≤ ∑ _v ∈ range M, thr ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hP v) 2
      _ = M * thr ^ 2 := by simp
  have h4 : ‖∑ v ∈ range M, P v * a v‖ ^ 2 ≤ (∑ v ∈ range M, ‖P v‖ * ‖a v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hS : 0 ≤ ∑ v ∈ range M, ‖a v‖ ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  calc _ ≤ _ := h4
    _ ≤ _ := h2
    _ ≤ (M * thr ^ 2) * ∑ v ∈ range M, ‖a v‖ ^ 2 := mul_le_mul_of_nonneg_right h3 hS

/-- Continuity in `t` of the building blocks (finite sums of `nit` with constant coefficients). -/
theorem nit_continuous (n : ℕ) : Continuous fun t : ℝ => nit n t := by
  unfold nit; fun_prop

theorem Fp_continuous (N : ℝ) : Continuous fun t : ℝ => Fp N t := by
  unfold Fp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (nit_continuous n)

theorem Pv_continuous (lo : ℝ) (S : Finset ℕ) (v : ℕ) : Continuous fun t : ℝ => Pv lo S v t := by
  unfold Pv
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (nit_continuous s)

theorem Err_continuous (S : Finset ℕ) (N : ℝ) : Continuous fun t : ℝ => Err S N t := by
  unfold Err
  refine (Fp_continuous N).sub (continuous_const.mul (continuous_finsetSum _ fun s _ => ?_))
  exact ((continuous_const.mul (nit_continuous s)).mul (Fp_continuous _))

theorem Cell_continuous (lo : ℝ) (S : Finset ℕ) (N : ℝ) : Continuous fun t : ℝ => Cell lo S N t := by
  unfold Cell
  refine continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  exact (continuous_const.mul (nit_continuous s)).mul ((Fp_continuous _).sub (Fp_continuous _))

/-- Exact decomposition of `Fp N` over the cells of `S` (`S ⊂ [1, K2^200]`). -/
theorem Fp_decomp (lo N : ℝ) (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s)
    (hSz : ∀ s ∈ S, (s : ℝ) ≤ K2 lo ^ 200) (t : ℝ) :
    Fp N t = (((ms S)⁻¹ : ℝ) : ℂ) * ∑ v ∈ range (cellCount lo), Pv lo S v t * Fp (scaleV lo N v) t
      + Cell lo S N t + Err S N t := by
  have hmaps : ∀ s ∈ S, cellOf lo s ∈ range (cellCount lo) := fun s hs => by
    rw [mem_range]
    have h0 : (0 : ℝ) < s := by exact_mod_cast hS s hs
    have hxi : 0 ≤ xi lo := Even.pow_nonneg (by decide) _
    have hlog : Real.log s ≤ 200 * Real.log (K2 lo) := by
      have := Real.log_le_log h0 (hSz s hs)
      rwa [Real.log_pow] at this
    unfold cellOf cellCount
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hlog hxi))
  have hfib : ∑ v ∈ range (cellCount lo), Pv lo S v t * Fp (scaleV lo N v) t =
      ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (scaleV lo N (cellOf lo s)) t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun v _ => ?_
    unfold Pv
    rw [sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have : cellOf lo s = v := (mem_filter.1 hs).2
    rw [this]
  unfold Cell Err
  rw [hfib]
  simp only [mul_sub, sum_sub_distrib, Finset.mul_sum]
  ring

/-- Sum over the multiples of `s` in `[1, M]`, reindexed by the quotient. -/
theorem sum_dvd_Icc (s M : ℕ) (hs : 0 < s) (φ : ℕ → ℂ) :
    ∑ m ∈ (Icc 1 M).filter (fun m => s ∣ m), φ m = ∑ n ∈ Icc 1 (M / s), φ (s * n) := by
  have : (Icc 1 M).filter (fun m => s ∣ m) = (Icc 1 (M / s)).image (fun n => s * n) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h1
        · exact hk
      · exact (Nat.le_div_iff_mul_le hs).2 (by linarith)
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hs h1
      · exact (Nat.le_div_iff_mul_le hs).1 h2 |>.trans_eq' (mul_comm _ _) |> fun h => by linarith
  rw [this, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hs h

/-- `s⁻¹ s^{-it} F_X(t)` as a Dirichlet polynomial in the multiples of `s` up to `⌊R⌋`, if `4 s X ≤ R`. -/
theorem shift_Fp (s : ℕ) (hs : 0 < s) (X R : ℝ) (hX : 0 < X) (hR : 4 * s * X ≤ R) (t : ℝ) :
    ((1 / s : ℝ) : ℂ) * nit s t * Fp X t =
      ∑ m ∈ (Icc 1 ⌊R⌋₊).filter (fun m => s ∣ m),
        ((gw (m / (s * X)) * F (m / s) / m : ℝ) : ℂ) * nit m t := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [sum_dvd_Icc s _ hs (fun m => ((gw (m / (s * X)) * F (m / s) / m : ℝ) : ℂ) * nit m t)]
  have hsub : Icc 1 ⌊4 * X⌋₊ ⊆ Icc 1 (⌊R⌋₊ / s) := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    refine ⟨hn.1, (Nat.le_div_iff_mul_le hs).2 ?_⟩
    rw [Nat.le_floor_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] 
    have := Nat.floor_le (a := 4 * X) (by linarith)
    have h2 : (n : ℝ) ≤ 4 * X := (Nat.cast_le.2 hn.2).trans this
    push_cast
    nlinarith
  unfold Fp
  rw [mul_sum]
  symm
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [nit_mul s n hs hn1, Nat.mul_div_cancel_left _ hs]
    have : ((s * n : ℕ) : ℝ) / (s * X) = n / X := by
      push_cast; field_simp
    rw [this]
    push_cast
    field_simp
  · intro n hn hn'
    rw [mem_Icc] at hn
    rw [mem_Icc, not_and, not_le] at hn'
    have h1 : 4 * X < n := by
      have := Nat.lt_floor_add_one (4 * X)
      have h2 : ⌊4 * X⌋₊ + 1 ≤ n := hn' hn.1
      have : (⌊4 * X⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h2
      linarith
    have : gw (((s * n : ℕ) : ℝ) / (s * X)) = 0 := by
      refine gw_eq_zero (Or.inr ?_)
      rw [le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    rw [this]; simp

/-- The cell scale: `s N_{v(s)} = N e^x` with `0 ≤ x < 1/ξ`. -/
theorem scale_cell_exp (lo N : ℝ) (s : ℕ) (hs : 0 < s) (hξ : 1 ≤ xi lo) (hN : 0 < N) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 / xi lo ∧ (s : ℝ) * scaleV lo N (cellOf lo s) = N * Real.exp x := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hxi : 0 < xi lo := by linarith
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs1
  set v := cellOf lo s with hv
  have h1 : (v : ℝ) ≤ xi lo * Real.log s := Nat.floor_le (mul_nonneg hxi.le hlog)
  have h2 : xi lo * Real.log s < v + 1 := Nat.lt_floor_add_one _
  have e1 : (v : ℝ) / xi lo ≤ Real.log s := by rw [div_le_iff₀ hxi]; linarith
  have e2 : Real.log s - v / xi lo < 1 / xi lo := by
    have : Real.log s < (v + 1) / xi lo := by rw [lt_div_iff₀ hxi]; linarith
    have : (v + 1) / xi lo = v / xi lo + 1 / xi lo := by ring
    linarith
  refine ⟨Real.log s - v / xi lo, by linarith, e2, ?_⟩
  unfold scaleV
  rw [Real.exp_sub, Real.exp_log hs0, neg_div, Real.exp_neg]
  field_simp

/-- The cell scale is within a factor `2` of `N / s`: `N ≤ s N_{v(s)} < 2 N`. -/
theorem scale_cell (lo N : ℝ) (s : ℕ) (hs : 0 < s) (hξ : 2 ≤ xi lo) (hN : 0 < N) :
    N ≤ s * scaleV lo N (cellOf lo s) ∧ s * scaleV lo N (cellOf lo s) < 2 * N := by
  obtain ⟨x, hx0, hx1, hid⟩ := scale_cell_exp lo N s hs (by linarith) hN
  have h3 : 1 / xi lo ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hξ
  rw [hid]
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hexp2 : Real.exp x < 2 := by
    calc _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  constructor <;> nlinarith

/-- `Cell` expands as a Dirichlet polynomial with coefficients `cellCoeff`, supported on `(N, 8N)`. -/
theorem Cell_eq (lo N : ℝ) (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) (hξ : 2 ≤ xi lo) (hN : 0 < N)
    (t : ℝ) :
    Cell lo S N t = ∑ m ∈ Icc 1 ⌊8 * N⌋₊, (cellCoeff lo S N m : ℂ) * nit m t := by
  have hA : ∀ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * (Fp (N / s) t - Fp (scaleV lo N (cellOf lo s)) t) =
      ∑ m ∈ (Icc 1 ⌊8 * N⌋₊).filter (fun m => s ∣ m),
        (((gw (m / N) - gw (m / (s * scaleV lo N (cellOf lo s)))) * F (m / s) / m : ℝ) : ℂ) * nit m t := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hS s hs
    obtain ⟨hv1, hv2⟩ := scale_cell lo N s (hS s hs) hξ hN
    have hv0 : 0 < scaleV lo N (cellOf lo s) := by unfold scaleV; positivity
    rw [mul_sub, shift_Fp s (hS s hs) (N / s) (8 * N) (by positivity) (by
        rw [show 4 * (s : ℝ) * (N / s) = 4 * N by field_simp]; linarith) t,
      shift_Fp s (hS s hs) _ (8 * N) hv0 (by nlinarith) t, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_div_cancel₀ _ hs0.ne', ← sub_mul]
    push_cast
    ring
  unfold Cell
  rw [sum_congr rfl hA, Finset.sum_comm' (t' := Icc 1 ⌊8 * N⌋₊) (s' := fun m => S.filter (· ∣ m))
    (fun s m => by simp only [mem_filter]; tauto), mul_sum]
  refine sum_congr rfl fun m hm => ?_
  unfold cellCoeff
  have hm0 : (0 : ℝ) < m := by
    have := (mem_Icc.1 hm).1
    exact_mod_cast this
  push_cast
  rw [← sum_mul, ← sum_div]
  ring

/-- Size of the cell coefficients: `|cellCoeff m| ≤ C m_S⁻¹ ξ⁻¹ r_S(m)/m` on `(N, 8N)`, `0` elsewhere. -/
theorem cellCoeff_bound : ∃ C > 0, ∀ (lo N : ℝ) (S : Finset ℕ), (∀ s ∈ S, 0 < s) → 2 ≤ xi lo →
    0 < N → ∀ m : ℕ,
    |cellCoeff lo S N m| ≤ C * (ms S)⁻¹ * (xi lo)⁻¹ * (rc S m / m) *
      (if N < m ∧ (m : ℝ) < 8 * N then 1 else 0) := by
  obtain ⟨K, hK, hLip⟩ := gw_lipschitz
  refine ⟨8 * K, by positivity, fun lo N S hS hξ hN m => ?_⟩
  have hxi : 0 < xi lo := by linarith
  have hA : 0 ≤ (ms S)⁻¹ := inv_nonneg.2 (ms_nonneg S)
  by_cases hm : N < m ∧ (m : ℝ) < 8 * N
  · rw [if_pos hm, mul_one]
    obtain ⟨hm1, hm2⟩ := hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hterm : ∀ s ∈ S.filter (· ∣ m),
        |(gw ((m : ℝ) / N) - gw ((m : ℝ) / (s * scaleV lo N (cellOf lo s)))) * F (m / s)| ≤
          8 * K * (xi lo)⁻¹ := by
      intro s hs
      have hsS := (mem_filter.1 hs).1
      obtain ⟨x, hx0, hx1, hid⟩ := scale_cell_exp lo N s (hS s hsS) (by linarith) hN
      rw [hid, abs_mul]
      have hF : |F (m / s)| ≤ 1 := by
        rw [abs_of_nonneg (F_nonneg _)]; exact F_le_one _
      have hd : |gw ((m : ℝ) / N) - gw ((m : ℝ) / (N * Real.exp x))| ≤ 8 * K * (xi lo)⁻¹ := by
        refine (hLip _ _).trans ?_
        have e1 : (m : ℝ) / (N * Real.exp x) = (m / N) * Real.exp (-x) := by
          rw [Real.exp_neg]; field_simp
        have e2 : (m : ℝ) / N - (m / N) * Real.exp (-x) = (m / N) * (1 - Real.exp (-x)) := by ring
        have h3 := Real.add_one_le_exp (-x)
        have h4 : 0 < Real.exp (-x) := Real.exp_pos _
        have h5 : (m : ℝ) / N < 8 := by rw [div_lt_iff₀ hN]; linarith
        have h6 : 0 ≤ (m : ℝ) / N := by positivity
        rw [e1, e2, abs_of_nonneg (mul_nonneg h6 (by linarith [Real.exp_le_one_iff.2 (show -x ≤ 0 by linarith)]))]
        have h7 : 1 - Real.exp (-x) ≤ (xi lo)⁻¹ := by
          have : x < (xi lo)⁻¹ := by simpa using hx1
          linarith
        have h8 : 0 ≤ 1 - Real.exp (-x) := by linarith [Real.exp_le_one_iff.2 (show -x ≤ 0 by linarith)]
        calc K * ((m / N) * (1 - Real.exp (-x))) ≤ K * (8 * (xi lo)⁻¹) := by gcongr
          _ = 8 * K * (xi lo)⁻¹ := by ring
      calc _ ≤ 8 * K * (xi lo)⁻¹ * 1 := mul_le_mul hd hF (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have hsum : |∑ s ∈ S.filter (· ∣ m),
        (gw ((m : ℝ) / N) - gw ((m : ℝ) / (s * scaleV lo N (cellOf lo s)))) * F (m / s)| ≤
        rc S m * (8 * K * (xi lo)⁻¹) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _s ∈ S.filter (· ∣ m), 8 * K * (xi lo)⁻¹ := sum_le_sum hterm
        _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
    unfold cellCoeff
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ))]
    calc (ms S)⁻¹ * (1 / (m : ℝ)) * |∑ s ∈ S.filter (· ∣ m), _|
        ≤ (ms S)⁻¹ * (1 / (m : ℝ)) * (rc S m * (8 * K * (xi lo)⁻¹)) := by gcongr
      _ = _ := by ring
  · rw [if_neg hm, mul_zero]
    have hz : cellCoeff lo S N m = 0 := by
      unfold cellCoeff
      rw [Finset.sum_eq_zero, mul_zero]
      intro s hs
      have hsS := (mem_filter.1 hs).1
      obtain ⟨hv1, hv2⟩ := scale_cell lo N s (hS s hsS) hξ hN
      have hsv : 0 < (s : ℝ) * scaleV lo N (cellOf lo s) := by linarith
      rcases not_and_or.1 hm with h | h
      · have h' : (m : ℝ) ≤ N := not_lt.1 h
        rw [gw_eq_zero (Or.inl ((div_le_one hN).2 h')),
          gw_eq_zero (Or.inl ((div_le_one hsv).2 (h'.trans hv1)))]
        simp
      · have h' : 8 * N ≤ (m : ℝ) := not_lt.1 h
        rw [gw_eq_zero (Or.inr (by rw [le_div_iff₀ hN]; linarith)),
          gw_eq_zero (Or.inr (by rw [le_div_iff₀ hsv]; linarith))]
        simp
    rw [hz]; simp

/-- Mean value over `[-T, T] ⊂ [-N, N]` as a set integral, from T4. -/
theorem dir_L2 : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 0 ≤ T → T ≤ N → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N) →
    ∫ t in Set.Icc (-T) T, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤ C * N * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h4⟩ := T4_mean_value
  refine ⟨2 * C, by positivity, fun N T hN hT hTN s a hs => ?_⟩
  have h := h4 N T hN hT s a hs
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hnn : 0 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc _ ≤ _ := h
    _ ≤ 2 * C * N * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      have : C * (T + N) ≤ 2 * C * N := by nlinarith
      exact (mul_le_mul_of_nonneg_right this hnn)

/-- Mean square of a single Dirichlet polynomial `F_N` over `|t| ≤ T ≤ N`, uniformly in `N`. -/
theorem Fp_L2 : ∃ C > 0, ∀ N T : ℝ, 1 ≤ N → 0 ≤ T → T ≤ N →
    ∫ t in Set.Icc (-T) T, ‖Fp N t‖ ^ 2 ≤ C := by
  obtain ⟨C, hC, hD⟩ := dir_L2
  refine ⟨4 * C, by positivity, fun N T hN hT hTN => ?_⟩
  have hN0 : 0 < N := by linarith
  set s : Finset ℕ := (Icc 1 ⌊4 * N⌋₊).filter (fun n : ℕ => N < n) with hs
  set a : ℕ → ℂ := fun n => ((gw (n / N) * F n / n : ℝ) : ℂ) with ha
  have hFp : ∀ t, Fp N t = ∑ n ∈ s, a n * nit n t := fun t => by
    unfold Fp
    rw [hs, Finset.sum_filter_of_ne]
    intro n _ hne
    by_contra hn
    refine hne ?_
    have : gw (n / N) = 0 := gw_eq_zero (Or.inl ((div_le_one hN0).2 (not_lt.1 hn)))
    simp [ha, this]
  have hmem : ∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N := fun n hn => by
    rw [hs, mem_filter, mem_Icc, Nat.le_floor_iff (by linarith)] at hn
    exact ⟨hn.2.le, by linarith [hn.1.2]⟩
  have hsum : ∑ n ∈ s, ‖a n‖ ^ 2 ≤ 4 / N := by
    have hterm : ∀ n ∈ s, ‖a n‖ ^ 2 ≤ 1 / N ^ 2 := fun n hn => by
      obtain ⟨hn1, -⟩ := hmem n hn
      have hn0 : 0 < (n : ℝ) := by linarith
      have h1 : ‖a n‖ ≤ 1 / n := by
        simp only [ha, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by have := gw_nonneg (n / N); have := F_nonneg n; positivity)]
        calc gw (n / N) * F n / n ≤ 1 * 1 / n := by
              have := gw_nonneg (n / N); have := F_nonneg n
              have := gw_le_one (n / N); have := F_le_one n
              gcongr
          _ = 1 / n := by ring
      calc ‖a n‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (1 / N) ^ 2 := by gcongr
        _ = 1 / N ^ 2 := by rw [one_div_pow]
    have hcard : (s.card : ℝ) ≤ 4 * N := by
      have : s.card ≤ ⌊4 * N⌋₊ := by
        refine (card_le_card (filter_subset _ _)).trans ?_
        simp
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
    calc ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ∑ _n ∈ s, 1 / N ^ 2 := sum_le_sum hterm
      _ = s.card * (1 / N ^ 2) := by simp
      _ ≤ 4 * N * (1 / N ^ 2) := by gcongr
      _ = 4 / N := by field_simp
  have h := hD N T hN hT hTN s a hmem
  simp only [hFp]
  calc _ ≤ C * N * ∑ n ∈ s, ‖a n‖ ^ 2 := h
    _ ≤ C * N * (4 / N) := by gcongr
    _ = 4 * C := by field_simp

/-- Second moment of the cell term over `Low`: `∫ |Cell|² ≲ m_S⁻² ξ⁻² N ∑_{N<m<8N} r_S(m)²/m²`. -/
theorem Cell_L2 : ∃ C > 0, ∀ (lo N : ℝ) (S : Finset ℕ), (∀ s ∈ S, 0 < s) → 2 ≤ xi lo →
    2 ≤ K2 lo → 1 ≤ N → 0 < (ms S)⁻¹ →
    ∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2 ≤
      C * ((ms S)⁻¹ * (xi lo)⁻¹) ^ 2 * N *
        ∑ m ∈ (Icc 1 ⌊8 * N⌋₊).filter (fun m : ℕ => N < (m : ℝ)), rc S m ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨C1, hC1, hD⟩ := dir_L2
  obtain ⟨C2, hC2, hB⟩ := cellCoeff_bound
  refine ⟨C1 * C2 ^ 2, by positivity, fun lo N S hS hξ hK hN hA => ?_⟩
  have hN0 : 0 < N := by linarith
  have hxi : 0 < xi lo := by linarith
  have hH1 : 1 ≤ H1 lo := one_le_pow₀ (by linarith : (1 : ℝ) ≤ K2 lo)
  have hT0 : 0 ≤ N / H1 lo := div_nonneg hN0.le (by linarith)
  have hTN : N / H1 lo ≤ N := div_le_self hN0.le hH1
  set s : Finset ℕ := (Icc 1 ⌊8 * N⌋₊).filter (fun m : ℕ => N < (m : ℝ)) with hs
  set a : ℕ → ℂ := fun m => (cellCoeff lo S N m : ℂ) with ha
  have hcell : ∀ t, Cell lo S N t = ∑ m ∈ s, a m * nit m t := fun t => by
    rw [Cell_eq lo N S hS hξ hN0 t, hs, Finset.sum_filter_of_ne]
    intro m _ hne
    by_contra hm
    refine hne ?_
    have h := hB lo N S hS hξ hN0 m
    have : cellCoeff lo S N m = 0 := by
      rw [if_neg (fun h => hm h.1), mul_zero] at h
      exact abs_nonpos_iff.1 h
    simp [ha, this]
  have hmem : ∀ m ∈ s, N ≤ m ∧ (m : ℝ) ≤ 16 * N := fun m hm => by
    rw [hs, mem_filter, mem_Icc, Nat.le_floor_iff (by linarith)] at hm
    exact ⟨hm.2.le, by linarith [hm.1.2]⟩
  have h := hD N (N / H1 lo) hN hT0 hTN s a hmem
  have hcoef : ∀ m ∈ s, ‖a m‖ ^ 2 ≤ (C2 * ((ms S)⁻¹ * (xi lo)⁻¹)) ^ 2 * (rc S m ^ 2 / (m : ℝ) ^ 2) := by
    intro m hm
    have hm' := (mem_filter.1 hm).2
    have hm8 : (m : ℝ) < 8 * N ∨ (m : ℝ) = 8 * N := by
      have := (mem_Icc.1 (mem_filter.1 hm).1).2
      have := Nat.floor_le (a := 8 * N) (by linarith)
      have h2 : (m : ℝ) ≤ 8 * N := (Nat.cast_le.2 (mem_Icc.1 (mem_filter.1 hm).1).2).trans this
      exact h2.lt_or_eq
    have hm0 : (0 : ℝ) < m := by linarith
    have hb := hB lo N S hS hξ hN0 m
    simp only [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases hm8 with h8 | h8
    · rw [if_pos ⟨hm', h8⟩, mul_one] at hb
      calc cellCoeff lo S N m ^ 2 = |cellCoeff lo S N m| ^ 2 := (sq_abs _).symm
        _ ≤ (C2 * (ms S)⁻¹ * (xi lo)⁻¹ * (rc S m / m)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = _ := by ring
    · rw [if_neg (fun h => absurd h.2 (by rw [h8]; exact lt_irrefl _)), mul_zero] at hb
      have : cellCoeff lo S N m = 0 := abs_nonpos_iff.1 hb
      rw [this, zero_pow two_ne_zero]; positivity
  have hsum : ∑ m ∈ s, ‖a m‖ ^ 2 ≤
      (C2 * ((ms S)⁻¹ * (xi lo)⁻¹)) ^ 2 * ∑ m ∈ s, rc S m ^ 2 / (m : ℝ) ^ 2 := by
    rw [mul_sum]; exact sum_le_sum hcoef
  have hLow : ∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2 =
      ∫ t in Set.Icc (-(N / H1 lo)) (N / H1 lo), ‖∑ m ∈ s, a m * nit m t‖ ^ 2 := by
    simp only [Low, hcell]
  rw [hLow]
  calc _ ≤ C1 * N * ∑ m ∈ s, ‖a m‖ ^ 2 := h
    _ ≤ C1 * N * ((C2 * ((ms S)⁻¹ * (xi lo)⁻¹)) ^ 2 * ∑ m ∈ s, rc S m ^ 2 / (m : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-- Second moment of `r_S` over a window, from Lemma 14 (`W.sum (r_S²) ≲ len + 1`). -/
theorem rc_sq_sum : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ) (W : Win), 2 ≤ z → IsFam z S →
    1 ≤ W.lo → W.lo ≤ W.hi → (S.card : ℝ) ^ 4 ≤ W.lo →
    W.sum (fun n => rc S n ^ 2) ≤ C * (W.len + 1) := by
  obtain ⟨C, hC, h14⟩ := L14
  refine ⟨C + 1, by positivity, fun z S W hz hS hlo hhi hcard => ?_⟩
  have hlo0 : 0 < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have h4 := h14 z hz S hS W hlo hhi
  have hc1 : (S.card : ℝ) ^ 4 / W.lo ≤ 1 := (div_le_one hlo0).2 hcard
  have h1 := (abs_le.mp (sum_one_le W hlo0 hhi)).2
  have h1' : 1 / W.lo ≤ 1 := (div_le_one hlo0).2 hlo
  have hpt : W.sum (fun n => rc S n ^ 2) ≤ W.sum (fun n => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * rc S n ^ 4) :=
    Win.sum_mono fun n _ => by
      nlinarith [sq_nonneg (rc S n ^ 2 - 1)]
  rw [Win.sum_add, Win.sum_const_mul, Win.sum_const_mul] at hpt
  nlinarith

/-- Overlap of the windows `(2^k, 8 · 2^k)` over `k ∈ 𝒩(W)`: each `m` lies in at most three. -/
theorem cell_overlap (W : Win) (hlo : 0 < W.lo) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    ∑ k ∈ W.dy, ∑ m ∈ (Icc 1 ⌊8 * (2 : ℝ) ^ k⌋₊).filter (fun m : ℕ => (2 : ℝ) ^ k < m),
      G m / m ≤ 3 * W.sum G := by
  have hG' : ∀ p : ℕ, 0 ≤ G p / p := fun p => div_nonneg (hG p) (Nat.cast_nonneg p)
  have h1 : ∀ k ∈ W.dy, ∑ m ∈ (Icc 1 ⌊8 * (2 : ℝ) ^ k⌋₊).filter (fun m : ℕ => (2 : ℝ) ^ k < m),
      G m / m ≤ ∑ p ∈ W.pts, if 2 ^ k < p ∧ p ≤ 2 ^ (k + 3) then G p / p else 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := dy_spec hk
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hG' p
    rw [mem_filter, mem_Icc, Nat.le_floor_iff (by positivity)] at hp
    obtain ⟨⟨-, h3⟩, h2⟩ := hp
    have h8 : (p : ℝ) ≤ 2 ^ (k + 3) := by rw [pow_add]; linarith
    rw [mem_filter, Win.mem_pts hlo.le (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, by exact_mod_cast h2, by exact_mod_cast h8⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, Win.sum, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG' p)
  have hsub : (W.dy.filter fun k => 2 ^ k < p ∧ p ≤ 2 ^ (k + 3)) ⊆
      Icc (Nat.clog 2 p - 3) (Nat.clog 2 p - 1) := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := mem_filter.mp hk
    have h4 := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h2
    have h5 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h3
    rw [mem_Icc]; omega
  have := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : _ ≤ 3)
  exact_mod_cast this

/-- Size conditions on `lo` that hold for all large `lo`. -/
theorem eventually_small (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℝ, ∀ lo : ℝ, N0 ≤ lo →
    3 ≤ lo ∧ 2 ≤ K2 lo ∧ 2 ≤ xi lo ∧ K2 lo ^ 800 ≤ lo ∧
    (cellCount lo : ℝ) ^ 2 * ((Real.log lo ^ 200)⁻¹) ^ 2 ≤ ε ∧
    (xi lo)⁻¹ ^ 2 ≤ ε := by
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 160000000)).bound one_pos)
  set B : ℝ := max 2 (max (1 / ε) (6.4e15 / ε)) with hB
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB1 : 1 / ε ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : 6.4e15 / ε ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max (max N1 (Real.exp B)) 3, fun lo hlo => ?_⟩
  have hlo3 : 3 ≤ lo := (le_max_right _ _).trans hlo
  have hloN1 : N1 ≤ lo := ((le_max_left _ _).trans (le_max_left _ _)).trans hlo
  have hloE : Real.exp B ≤ lo := ((le_max_right _ _).trans (le_max_left _ _)).trans hlo
  have hlo0 : 0 < lo := by linarith
  set L : ℝ := Real.log lo with hL
  have hLB : B ≤ L := by
    rw [hL]; exact (Real.le_log_iff_exp_le hlo0).2 hloE
  have hL2 : 2 ≤ L := hB2.trans hLB
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hK2 : K2 lo = L ^ 200000 := by simp [K2, C2, hL]
  have hxi : xi lo = L ^ 100 := rfl
  have hxi2 : 2 ≤ xi lo := by
    rw [hxi]; nlinarith [one_le_pow₀ (n := 99) hL1, pow_succ L 99]
  have hK2' : 2 ≤ K2 lo := by
    rw [hK2]; nlinarith [one_le_pow₀ (n := 199999) hL1, pow_succ L 199999]
  have h800 : K2 lo ^ 800 ≤ lo := by
    rw [hK2, ← pow_mul]
    have := hN1 lo hloN1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    rwa [id, abs_of_pos hlo0] at this
  refine ⟨hlo3, hK2', hxi2, h800, ?_, ?_⟩
  · -- cell count
    have hlogL : Real.log (K2 lo) ≤ 200000 * L := by
      rw [hK2, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hL0
      push_cast; nlinarith
    have hcc : (cellCount lo : ℝ) ≤ 8e7 * L ^ 101 := by
      have h1 : xi lo * (200 * Real.log (K2 lo)) ≤ 4e7 * L ^ 101 := by
        rw [hxi]
        have : 0 ≤ L ^ 100 := by positivity
        calc L ^ 100 * (200 * Real.log (K2 lo)) ≤ L ^ 100 * (200 * (200000 * L)) := by gcongr
          _ = 4e7 * L ^ 101 := by ring
      have h2 := Nat.floor_le (a := xi lo * (200 * Real.log (K2 lo))) (by
        have : 0 ≤ Real.log (K2 lo) := Real.log_nonneg (by linarith)
        rw [hxi]; exact mul_nonneg (pow_nonneg hL0.le _) (by linarith))
      have h3 : (1 : ℝ) ≤ L ^ 101 := one_le_pow₀ hL1
      unfold cellCount
      push_cast
      linarith
    have hc0 : 0 ≤ (cellCount lo : ℝ) := Nat.cast_nonneg _
    have h4 : (cellCount lo : ℝ) ^ 2 ≤ 6.4e15 * L ^ 202 := by
      calc (cellCount lo : ℝ) ^ 2 ≤ (8e7 * L ^ 101) ^ 2 := pow_le_pow_left₀ hc0 hcc 2
        _ = 6.4e15 * L ^ 202 := by ring
    have h5 : ((L ^ 200)⁻¹) ^ 2 = (L ^ 400)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [h5]
    have hp : L ^ 400 = L ^ 202 * L ^ 198 := by ring
    have h6 : (1 : ℝ) ≤ L ^ 198 := one_le_pow₀ hL1
    have h7 : L ≤ L ^ 198 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 198 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (cellCount lo : ℝ) ^ 2 * (L ^ 400)⁻¹ ≤ 6.4e15 * L ^ 202 * (L ^ 400)⁻¹ := by gcongr
      _ = 6.4e15 / L ^ 198 := by rw [hp]; field_simp
      _ ≤ 6.4e15 / L := by gcongr
      _ ≤ ε := by
        rw [div_le_iff₀ hL0]
        have := (div_le_iff₀ hε).1 (hB3.trans hLB)
        linarith
  · have h1 : 1 / ε ≤ L := hB1.trans hLB
    have h3 : L⁻¹ ≤ ε := by
      rw [inv_le_comm₀ hL0 hε]; simpa using h1
    have h4 : (xi lo)⁻¹ ^ 2 ≤ L⁻¹ := by
      rw [hxi, inv_pow, ← pow_mul]
      exact inv_anti₀ hL0 (by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 100 * 2 by norm_num))
    exact h4.trans h3

end E424
