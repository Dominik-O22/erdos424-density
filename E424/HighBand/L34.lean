module

public import E424.HighBand.L33
public import E424.HighBand.L31
public import E424.DirichletError.L29ab
public import E424.PropD
public import E424.HighBand.L34Aux
public import E424.HighBand.L34Aux2
public import E424.HighBand.L34Asym

@[expose] public section

/-!
# Section 8 of the outline: L34

On `𝒰`, the high-band mass of `F_N` is controlled by the Err terms of the macroscopic family `S3`
(pointwise Cauchy-Schwarz over `S3`), and the rest is L33 on each unit cell `[k, k+1)` covering `𝒰`
(L31), integrated over the shift `σ ∈ [0, 1)`. The dyadic sum is `dy_sum_bound`, and the remaining
`1/y`-weighted sum is Proposition D(ii) on `W / s` (`sum_pts_le`).
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- The L33 bound at level `Y` with `b = F`. -/
noncomputable def hbR (C : ℝ) (H : ℕ) (Y : ℝ) : ℝ :=
  C / H + C * Y ^ (-(0.003 : ℝ)) + C / Y * ∑ y ∈ sS Y, (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2

/-- `1 ≤ H1 lo` once `log lo ≥ 1`. -/
lemma one_le_H1 {lo : ℝ} (hlog : 1 ≤ Real.log lo) : 1 ≤ H1 lo := by
  unfold H1 K2
  exact one_le_pow₀ (one_le_pow₀ hlog)

/-- A window whose logarithmic length is at most `4η log lo` has `hi ≤ lo^1.004`. -/
lemma hi_le_of_len {lo hi η : ℝ} (hlo : 1 ≤ lo) (hlt : lo < hi) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 1000)
    (hlen : Real.log (hi / lo) ≤ 4 * η * Real.log lo) : hi ≤ lo ^ (1.004 : ℝ) := by
  have hlo0 : 0 < lo := by linarith
  have hpos : 0 < hi / lo := div_pos (by linarith) hlo0
  have h1 : hi / lo ≤ lo ^ (4 * η) :=
    calc hi / lo = Real.exp (Real.log (hi / lo)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (4 * η * Real.log lo) := Real.exp_le_exp.2 hlen
      _ = lo ^ (4 * η) := by rw [Real.rpow_def_of_pos hlo0]; ring_nf
  have h2 : hi ≤ lo * lo ^ (4 * η) := by rwa [div_le_iff₀ hlo0, mul_comm] at h1
  have h3 : lo * lo ^ (4 * η) = lo ^ (1 + 4 * η) := by
    rw [Real.rpow_add hlo0, Real.rpow_one]
  have h4 : lo ^ (1 + 4 * η) ≤ lo ^ (1.004 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by linarith)
  linarith

/-- `lo / s ≥ lo^0.5455` when `s ≤ lo^0.4545`. -/
lemma lo_div_ge {lo s : ℝ} (hlo : 1 ≤ lo) (hs0 : 0 < s) (hs2 : s ≤ lo ^ (0.4545 : ℝ)) :
    lo ^ (0.5455 : ℝ) ≤ lo / s := by
  have hlo0 : 0 < lo := by linarith
  have split1 : lo ^ (0.4545 : ℝ) * lo ^ (0.5455 : ℝ) = lo := by
    rw [← Real.rpow_add hlo0]; norm_num
  rw [le_div_iff₀ hs0]
  calc lo ^ (0.5455 : ℝ) * s ≤ lo ^ (0.5455 : ℝ) * lo ^ (0.4545 : ℝ) :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = lo := by rw [mul_comm, split1]

/-- `log s ≤ a · log lo` for `s ≤ lo^a`. -/
lemma log_le_of_le_rpow {lo s a : ℝ} (hlo : 0 < lo) (hs0 : 0 < s) (hs : s ≤ lo ^ a) :
    Real.log s ≤ a * Real.log lo := by
  have := Real.log_le_log hs0 hs
  rwa [Real.log_rpow hlo] at this

set_option maxHeartbeats 1000000 in
/-- **Lemma 34** (on `𝒰`). -/
theorem L34 (η cS e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (he : 0 < e) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo →
    ∀ (ρ : ℕ) (S2 S3 : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S2 →
      MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S3 →
      ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
        e * W.len + 2 * errSum W S3 := by
  obtain ⟨C, hC, Y0, hL33⟩ := L33
  obtain ⟨N31, hL31⟩ := L31
  obtain ⟨ND, hPD⟩ := PropD η hη 1 (e / (160 * C)) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (asym_eventually C e Y0 ND N31)
  refine ⟨N0, fun W hW hlen ρ S2 S3 hρ hS2 hS3 => ?_⟩
  have hlo0 : 0 < W.lo := hW.lo_pos
  have hlo1 : (1 : ℝ) ≤ W.lo := by linarith [hW.three_le]
  have hlen_pos : 0 < W.len := hW.len_pos hη
  have hlt : W.lo < W.hi := hW.lo_lt
  obtain ⟨hN31W, -, hYnd, e2, e4, hxC, hHC⟩ := hN0 W.lo hW.le_lo
  have hYnd' := le_max_left (max Y0 ND) 3 |>.trans hYnd
  have hY0W : Y0 ≤ W.lo ^ (0.5455 : ℝ) := (le_max_left Y0 ND).trans (le_max_left _ 3 |>.trans hYnd)
  have hNDW : ND ≤ W.lo ^ (0.5455 : ℝ) := (le_max_right Y0 ND).trans (le_max_left _ 3 |>.trans hYnd)
  have hC0 : 0 < C := hC
  have hCe : 0 < C / e := div_pos hC0 he
  have hlog2 : 2 ≤ Real.log W.lo := by
    have : 0 ≤ 32 * C / e := by positivity
    linarith
  have hlog1 : 1 ≤ Real.log W.lo := by linarith
  -- the cell count, the dyadic-scale count, and the constants
  set H : ℕ := ⌊Real.log W.lo / 2⌋₊ with hHdef
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hHle : (H : ℝ) ≤ Real.log W.lo / 2 := Nat.floor_le (by linarith)
  have hHge : Real.log W.lo / 2 - 1 ≤ H := by
    have := Nat.lt_floor_add_one (Real.log W.lo / 2); linarith
  have hHC : 16 * C / e ≤ (H : ℝ) := by
    have h32 : 32 * C / e = 2 * (16 * C / e) := by ring
    linarith
  have hxpos : 0 < W.lo ^ (0.0015 : ℝ) := Real.rpow_pos_of_pos hlo0 _
  have hCH : C / H ≤ e / 16 := by
    have h16 : 16 * C ≤ H * e := by rwa [div_le_iff₀ he] at hHC
    rw [div_le_iff₀ hHpos]; linarith
  have hCx : C / W.lo ^ (0.0015 : ℝ) ≤ e / 16 := by
    have h16 : 16 * C ≤ W.lo ^ (0.0015 : ℝ) * e := by rwa [div_le_iff₀ he] at hxC
    rw [div_le_iff₀ hxpos]; linarith
  -- the macroscopic family
  have hms : 0 < ms S3 := by
    have := hS3.mass
    have : 0 < cS * (1 / 100) := by positivity
    linarith
  have hs_mem := hS3.mem
  have hs_lo : ∀ s ∈ S3, W.lo ^ (0.45 : ℝ) ≤ (s : ℝ) := fun s hs => (hs_mem s hs).2.2.1
  have hs_hi : ∀ s ∈ S3, (s : ℝ) ≤ W.lo ^ (0.4545 : ℝ) := fun s hs => by
    have h := (hs_mem s hs).2.2.2.1
    have e1 : (W.lo ^ (0.45 : ℝ)) ^ (1 + 1 / 100 : ℝ) = W.lo ^ (0.4545 : ℝ) := by
      rw [← Real.rpow_mul hlo0.le]; norm_num
    rwa [e1] at h
  have hs1r : ∀ s ∈ S3, (1 : ℝ) ≤ s := fun s hs =>
    (Real.one_le_rpow hlo1 (by norm_num : (0 : ℝ) ≤ 0.45)).trans (hs_lo s hs)
  have hs1 : ∀ s ∈ S3, 1 ≤ s := fun s hs => by exact_mod_cast hs1r s hs
  have hs0 : ∀ s ∈ S3, (0 : ℝ) < s := fun s hs => by linarith [hs1r s hs]
  -- the 0/1 values of F
  have hF01 : ∀ n, F n = 0 ∨ F n = 1 := fun n => f_eq_zero_or_one (3 * n)
  have hFb : ∀ n, 0 ≤ F n ∧ F n ≤ 1 := fun n => ⟨F_nonneg n, F_le_one n⟩
  -- the L33 level bound, for a level `Y ≥ Y0` with `log Y ≥ H`
  have hH1band : 1 ≤ H1 W.lo := one_le_H1 hlog1
  -- Proposition D on the window `W / s`
  have hDs : ∀ s ∈ S3, ∀ j, 1 ≤ j → j < H → (W.div (s : ℝ)).D j ≤ e / (160 * C) := by
    intro s hs j hj1 hjH
    have hsr := hs1r s hs
    have hslo : 0 < (s : ℝ) := by linarith
    have hloS : Real.log W.lo / 2 ≤ Real.log (W.lo / s) := by
      rw [Real.log_div hlo0.ne' hslo.ne']
      have := log_le_of_le_rpow hlo0 hslo (hs_hi s hs)
      linarith
    have hAdm : (W.div (s : ℝ)).Adm η ND :=
      hW.div hη.le hlen (c := (s : ℝ)) hsr (by
        have := lo_div_ge hlo1 hslo (hs_hi s hs)
        show 3 ≤ W.lo / s
        linarith [hYnd', hYnd, (le_max_right (max Y0 ND) 3)]) (by
        have := lo_div_ge hlo1 hslo (hs_hi s hs)
        show ND ≤ W.lo / s
        linarith) (by
        show 4 / 8 * Real.log W.lo ≤ Real.log (W.lo / s)
        linarith)
    refine (hPD (W.div (s : ℝ)) hAdm).2.1 j hj1 ?_
    rw [pow_one]
    have : (H : ℝ) ≤ Real.log (W.div (s : ℝ)).lo := by
      show (H : ℝ) ≤ Real.log (W.lo / s)
      linarith
    exact (show (j : ℝ) ≤ H by exact_mod_cast hjH.le).trans this
  -- the level facts for each pair (dyadic scale, family element)
  have hfacts : ∀ k ∈ W.dy, ∀ s ∈ S3,
      (W.lo ^ (0.5455 : ℝ) ≤ (2 : ℝ) ^ k / s ∧ (2 : ℝ) ^ k / s ≤ W.lo ^ (0.56 : ℝ)) ∧
      ((2 : ℝ) ^ k / s) ^ (-(0.003 : ℝ)) ≤ (W.lo ^ (0.0015 : ℝ))⁻¹ := by
    intro k hk s hs
    obtain ⟨hk4, hk16⟩ := dy_spec hk
    have hN2 : (2 : ℝ) ^ k ≤ W.lo ^ (1.01 : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ W.hi := by
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k; linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num : (1.004 : ℝ) ≤ 1.01)
      have h3 := hi_le_of_len hlo1 hlt hη.le hη1 hlen
      linarith
    obtain ⟨hY1, hY2⟩ := level_bounds hlo1 hk4 hN2 (hs_lo s hs) (hs_hi s hs)
    obtain ⟨-, -, -, hr4⟩ := range_facts hlo1 hk4 hN2 hY1 hY2 e2 e4
    exact ⟨⟨hY1, hY2⟩, hr4⟩
  -- the high-band bound for one pair (dyadic scale, family element)
  have hAsub : ∀ k ∈ W.dy, Ubad W.lo S2 ∩ Band W.lo (2 ^ k) ⊆
      Set.Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := by
    intro k _ t ht
    have hb2 : |t| ≤ (2 : ℝ) ^ k / H1 W.lo := ht.2.2
    have hdiv : (2 : ℝ) ^ k / H1 W.lo ≤ (2 : ℝ) ^ k :=
      div_le_self (by positivity) hH1band
    exact abs_le.1 (hb2.trans hdiv)
  have hband : ∀ k ∈ W.dy, ∀ s ∈ S3,
      ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤
        hbR C H ((2 : ℝ) ^ k / s) := by
    intro k hk s hs
    obtain ⟨hk4, hk16⟩ := dy_spec hk
    have hN2 : (2 : ℝ) ^ k ≤ W.lo ^ (1.01 : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ W.hi := by
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k; linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num : (1.004 : ℝ) ≤ 1.01)
      have h3 := hi_le_of_len hlo1 hlt hη.le hη1 hlen
      linarith
    have hN1 : W.lo ≤ (2 : ℝ) ^ k := by linarith
    obtain ⟨⟨hY1, hY2⟩, hr4⟩ := hfacts k hk s hs
    obtain ⟨hr1, hr2, hr3, -⟩ := range_facts hlo1 (by linarith) hN2 hY1 hY2 e2 e4
    obtain ⟨𝒦, hcardK, hcovK⟩ := hL31 W.lo hN31W cS ρ S2 hS2 ((2 : ℝ) ^ k) hN1 hN2
    have hYpos : 0 < (2 : ℝ) ^ k / s := by have := hs0 s hs; positivity
    have hYge : Y0 ≤ (2 : ℝ) ^ k / s := hY0W.trans hY1
    have hlogY : (H : ℝ) ≤ Real.log ((2 : ℝ) ^ k / s) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hlo0 _) hY1
      rw [Real.log_rpow hlo0] at this
      linarith
    have hL : ∀ τ : Finset ℝ,
        (∀ t ∈ τ, ((2 : ℝ) ^ k / s) ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ ((2 : ℝ) ^ k / s) ^ (1.86 : ℝ)) →
        (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
        (τ.card : ℝ) ≤ ((2 : ℝ) ^ k / s) ^ (0.012 : ℝ) →
        ∑ t ∈ τ, ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤ hbR C H ((2 : ℝ) ^ k / s) := by
      intro τ hτ hsep hτc
      have := hL33 _ hYge τ hτ hsep hτc H hH1 hlogY F hFb
      unfold hbR Fp sS
      exact this
    have hA := hAsub k hk
    refine highband_integral (hAsub k hk) (fun t ht => ?_) (hcardK.trans hr3) (fun t ht => ?_) hL
    · exact hcovK t ht.1 (abs_le.2 (hA ht))
    · have hb : |t| ≤ (2 : ℝ) ^ k := abs_le.2 (hA ht)
      have hbt : ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| := ht.2.1
      exact ⟨by linarith, by linarith⟩
  -- Cauchy-Schwarz over `S3` and the high-band bound, for each dyadic scale
  have hsplit : ∀ k ∈ W.dy,
      ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
        2 * (∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
        2 * ((ms S3)⁻¹ * ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)) := by
    intro k hk
    have key := Fp_sq_setIntegral_le S3 hms hs1 ((2 : ℝ) ^ k) (hAsub k hk)
    have hsum : ∑ s ∈ S3, (1 / (s : ℝ)) *
        ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤
        ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hband k hk s hs) (by have := hs0 s hs; positivity)
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hms.le)
    have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  -- the Err terms are at most the whole error sum
  have hA1 : ∀ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 ≤
      ∫ t in Low W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 := by
    intro k _
    refine setIntegral_mono_set ?_ (ae_of_all _ fun t => by positivity) (ae_of_all _ fun t ht => ?_)
    · unfold Low; exact (continuous_normsq_Err S3 _).integrableOn_Icc
    · have hb : |t| ≤ (2 : ℝ) ^ k / H1 W.lo := ht.2.2
      exact abs_le.1 hb
  have hK1 : ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 ≤
      errSum W S3 := sum_le_sum hA1
  -- the L33 bound summed over the dyadic scales, for each family element
  have hT : ∀ s ∈ S3, ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) ≤
      (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C))) := by
    intro s hs
    have hs1' : 1 ≤ s := hs1 s hs
    have hslo : (0 : ℝ) < s := hs0 s hs
    have hgnn : ∀ y : ℕ, 0 ≤ (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 := fun y => sq_nonneg _
    have hpt : ∀ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) ≤
        C / H + C / W.lo ^ (0.0015 : ℝ) + C * s *
          ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
            (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
      intro k hk
      obtain ⟨-, hr4⟩ := hfacts k hk s hs
      have h1 : C * ((2 : ℝ) ^ k / s) ^ (-(0.003 : ℝ)) ≤ C / W.lo ^ (0.0015 : ℝ) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr4 hC0.le
      have hY : C / ((2 : ℝ) ^ k / s) = C * s * (1 / (2 : ℝ) ^ k) := by
        field_simp
      have h2 : C / ((2 : ℝ) ^ k / s) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
          (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 =
          C * s * ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
            (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
        rw [hY]; ring
      unfold hbR
      linarith
    have hdy := dy_sum_bound W hlo0 s hs1' (fun y => (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) hgnn
    have hpts := sum_pts_le W hlen_pos s hs1' hH1 (by positivity) (hDs s hs)
      (fun y => (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2)
      (fun y => ⟨hgnn y, jensen_centred F hF01 hH1 y⟩)
    beta_reduce at hdy hpts
    calc ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s)
        ≤ ∑ k ∈ W.dy, (C / H + C / W.lo ^ (0.0015 : ℝ) + C * s *
            ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2)) := sum_le_sum hpt
      _ = (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            C * s * ∑ k ∈ W.dy, ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            C * s * ((40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts,
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 / y) := by
          gcongr
      _ = (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * ∑ y ∈ (W.div s).pts, (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 / y := by
          field_simp
      _ ≤ (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C))) := by
          gcongr
  -- sum over the family, using `∑ 1/s = ms S3`
  have hS2 : ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) ≤
      ms S3 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C)))) := by
    rw [sum_comm]
    calc ∑ s ∈ S3, ∑ k ∈ W.dy, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)
        = ∑ s ∈ S3, (1 / (s : ℝ)) * ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) :=
          sum_congr rfl fun s _ => by rw [mul_sum]
      _ ≤ ∑ s ∈ S3, (1 / (s : ℝ)) * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C)))) :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hT s hs)
            (by have := hs0 s hs; positivity)
      _ = ms S3 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C)))) := by
          rw [← sum_mul]; rfl
  -- the numeric closing step
  have hBd : 2 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
      40 * C * (W.len * (e / (160 * C)))) ≤ e * W.len := by
    have hQ : (W.dy.card : ℝ) ≤ 2 * W.len := dy_card W hlo0 hlen_pos.le
    have hnn : 0 ≤ C / H + C / W.lo ^ (0.0015 : ℝ) := by positivity
    have hq1 : (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) ≤
        2 * W.len * (e / 8) := by
      have : C / H + C / W.lo ^ (0.0015 : ℝ) ≤ e / 8 := by linarith
      exact mul_le_mul hQ this hnn (by positivity)
    have hE : 40 * C * (W.len * (e / (160 * C))) = W.len * e / 4 := by
      field_simp; ring
    linarith [hq1, hE]
  have hinv : (ms S3)⁻¹ * ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) ≤
      (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C))) := by
    have := mul_le_mul_of_nonneg_left hS2 (inv_nonneg.2 hms.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hms.ne', one_mul] at this
  -- assemble
  have hmain := sum_le_sum fun k hk => hsplit k hk
  have hexp : ∑ k ∈ W.dy, (2 * (∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
      2 * ((ms S3)⁻¹ * ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s))) =
      2 * (∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
      2 * ((ms S3)⁻¹ * ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith

end E424
