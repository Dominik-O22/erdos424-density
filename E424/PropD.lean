module

public import E424.Rigidity

@[expose] public section

/-!
# Proposition D, proved from the lemmas of section 5
-/

set_option linter.style.header false
open Finset Filter

namespace E424

theorem D_add {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (a b : ℕ) :
    W.D (a + b) ≤ W.D a + W.D b + 4 * a / (W.lo * W.len) := by
  have hL := h.len_pos hη
  have hlo := h.lo_pos
  have h1 : W.D (a + b) ≤ W.D a + W.E fun n => ind (F (n + a + b) ≠ F (n + a)) := by
    unfold Win.D
    rw [← Win.E_add]
    refine Win.E_mono hL.le fun n _ => ?_
    refine le_trans (ind_mono ?_) (ind_or_le _ _)
    intro hne
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hne (by rw [← add_assoc, hcon.2, hcon.1])
  have h2 := abs_le.mp (L17_shift W (by linarith [h.three_le]) h.lo_lt.le a
    (fun n => ind (F (n + b) ≠ F n)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)
  have h3 : (W.E fun n => ind (F (n + a + b) ≠ F (n + a))) ≤ W.D b + 4 * a / (W.lo * W.len) := by
    unfold Win.D Win.E
    rw [← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have := h2.2
    beta_reduce at this
    rw [mul_one] at this
    linarith
  linarith

theorem D_zero (W : Win) : W.D 0 = 0 := by
  simp [Win.D, Win.E, Win.sum, ind]

/-- **Lemma 24**, final form. -/
theorem L24 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) →
      W.D h ≤ C * (1 + Real.log h) * dp W J x := by
  obtain ⟨C1, hC1, N1, h1⟩ := L23 K η hη
  obtain ⟨C2, hC2, N2, h2⟩ := L24_double K η hη
  refine ⟨2 * (C1 + C2 + 1), by positivity, max (max N1 N2) (4 / η), fun W J T x hS => ?_⟩
  have hS1 := hS.mono ((le_max_left N1 N2).trans (le_max_left _ (4 / η)))
  have hS2 := hS.mono ((le_max_right N1 N2).trans (le_max_left _ (4 / η)))
  have hd := hS.dp_pos
  have hD1 := h1 W J T x hS1
  have hsm := (small_le_edge hη (hS.adm.mono (le_max_right _ _)) le_rfl).trans hS.edge_le_dp
  have key : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) →
      W.D h ≤ (C1 + C2 + 1) * (1 + Nat.log 2 h) * dp W J x := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro hh hle
      rcases Nat.lt_or_ge h 2 with hlt | hge
      · have : h = 1 := by omega
        subst this
        simp only [Nat.log_one_right, Nat.cast_zero, add_zero, mul_one]
        nlinarith
      · obtain ⟨m, hm⟩ : ∃ m, m = h / 2 := ⟨_, rfl⟩
        have hm1 : 1 ≤ m := by omega
        have hmh : m < h := by omega
        have hmle : (m : ℝ) ≤ W.lo ^ (0.01 : ℝ) := le_trans (by exact_mod_cast hmh.le) hle
        have hlog : Nat.log 2 h = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) hge, hm]
        have e1 := ih m hmh hm1 hmle
        have e2 := h2 W J T x hS2 m hm1 hmle
        have e3 : W.D h ≤ W.D (2 * m) + (C1 + 1) * dp W J x := by
          rcases Nat.even_or_odd' h with ⟨c, hc | hc⟩
          · have : 2 * m = h := by omega
            rw [this]; nlinarith
          · have : h = 1 + 2 * m := by omega
            rw [this]
            have := D_add hη hS.adm 1 (2 * m)
            rw [Nat.cast_one, mul_one] at this
            linarith
        rw [hlog]; push_cast
        nlinarith
  intro h hh hle
  refine (key h hh hle).trans ?_
  have hlog : (Nat.log 2 h : ℝ) ≤ 2 * Real.log h := by
    have e1 : (2 : ℝ) ^ Nat.log 2 h ≤ h := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have e2 := Real.log_le_log (by positivity) e1
    rw [Real.log_pow] at e2
    have := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ Nat.log 2 h := Nat.cast_nonneg _
    nlinarith
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  have : 1 + (Nat.log 2 h : ℝ) ≤ 2 * (1 + Real.log h) := by linarith
  calc (C1 + C2 + 1) * (1 + Nat.log 2 h) * dp W J x
      ≤ (C1 + C2 + 1) * (2 * (1 + Real.log h)) * dp W J x := by gcongr
    _ = _ := by ring

/-- `x ≤ A + B x^{3/4}` implies `x ≤ 2A + 16 B^4`. -/
theorem bootstrap {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : x ≤ a + b * x ^ (3 / 4 : ℝ)) : x ≤ 2 * a + 16 * b ^ 4 := by
  rcases le_or_gt (x / 2) a with h1 | h1
  · have : 0 ≤ 16 * b ^ 4 := by positivity
    linarith
  · have hx0 : 0 < x := by linarith
    have h2 : x / 2 ≤ b * x ^ (3 / 4 : ℝ) := by linarith
    set u := x ^ (1 / 4 : ℝ) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
    have hx4 : x = u ^ 4 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have hx3 : x ^ (3 / 4 : ℝ) = u ^ 3 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    rw [hx3, hx4] at h2
    have h3 : u ≤ 2 * b := by
      have : u ^ 3 * u ≤ u ^ 3 * (2 * b) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h4 : u ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ hu0.le h3 4
    rw [hx4]; nlinarith

/-- **Lemma 25**: `δ' ≤ C (J⁻² log³ J + edge)` for the least admissible `x`. -/
theorem L25 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ (W : Win) (J : ℕ) (T : ℕ → Finset ℕ),
    W.Adm η N0 → 3 ≤ J → (J : ℝ) ≤ K * Real.log (Real.log W.lo) →
    (54 * (J : ℝ) ^ 6 ≤ W.lo ^ (0.01 : ℝ)) →
    (∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ)) →
    ∃ x, Setup K η N0 W J T x ∧ dp W J x ≤ C * (Real.log J ^ 3 / (J : ℝ) ^ 2 + W.edge) := by
  obtain ⟨C1, hC1, N1, h21⟩ := L21 K η hη
  obtain ⟨C2, hC2, N2, h24⟩ := L24 K η hη
  obtain ⟨C3, hC3, N3, h25⟩ := L25_step K η hη
  set Cy := C1 + 12 * C2 with hCy
  have hCy0 : 0 < Cy := by positivity
  set Cb := C3 * Cy ^ (3 / 4 : ℝ) with hCb
  have hCb0 : 0 < Cb := by positivity
  refine ⟨4 * (C3 + 1) + 16 * Cb ^ 4, by positivity, max (max N1 N2) N3, ?_⟩
  intro W J T hW hJ3 hJK hJ6 hrig
  -- choose `x` as the maximum of the unknowns
  set I : Finset (ℕ × ℕ) := ({53, 23} : Finset ℕ) ×ˢ range 54 with hI
  have hIne : I.Nonempty := ⟨(53, 0), by simp [hI]⟩
  obtain ⟨p0, hp0, hmax⟩ := exists_max_image I (fun p => Dl W (T p.1) p.2) hIne
  set x := Dl W (T p0.1) p0.2 with hx
  have hρ0 : p0.1 = 53 ∨ p0.1 = 23 := by
    have := (mem_product.mp hp0).1; simpa using this
  have ha0 : p0.2 < 54 := mem_range.mp (mem_product.mp hp0).2
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (ms_nonneg _)
  have hS : Setup K η (max (max N1 N2) N3) W J T x := by
    refine ⟨hW, hJ3, hJK, hrig, hx0, fun ρ hρ a ha => hmax (ρ, a) ?_⟩
    simp only [hI, mem_product, mem_range]
    exact ⟨by simpa using hρ, ha⟩
  refine ⟨x, hS, ?_⟩
  have hS1 := hS.mono ((le_max_left N1 N2).trans (le_max_left _ N3))
  have hS2 := hS.mono ((le_max_right N1 N2).trans (le_max_left _ N3))
  have hS3 := hS.mono (le_max_right _ N3)
  have hd := hS.dp_pos
  have hedge := edge_pos hW
  have hJ0 : (0 : ℝ) < J := by positivity
  have hJ3' : (3 : ℝ) ≤ J := by exact_mod_cast hJ3
  have hlJ : 1 ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]; linarith [Real.exp_one_lt_d9]
  set d := dp W J x with hdd
  set y := Cy * Real.log J * d with hy
  have hyD : ∀ h ≤ 54 * J ^ 6, W.D h ≤ y := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [D_zero]; positivity
    · have hhR : (h : ℝ) ≤ 54 * (J : ℝ) ^ 6 := by exact_mod_cast hh
      refine (h24 W J T x hS2 h hpos (hhR.trans hJ6)).trans ?_
      have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
      have hl : Real.log h ≤ 10 * Real.log J := by
        have e1 : (h : ℝ) ≤ (J : ℝ) ^ 10 := by
          refine hhR.trans ?_
          have : (54 : ℝ) ≤ (J : ℝ) ^ 4 := by
            calc (54 : ℝ) ≤ 3 ^ 4 := by norm_num
              _ ≤ _ := by gcongr
          calc 54 * (J : ℝ) ^ 6 ≤ (J : ℝ) ^ 4 * (J : ℝ) ^ 6 := by gcongr
            _ = (J : ℝ) ^ 10 := by ring
        have e2 := Real.log_le_log hh0 e1
        rw [Real.log_pow] at e2
        exact_mod_cast e2
      have : C2 * (1 + Real.log h) ≤ Cy * Real.log J := by rw [hCy]; nlinarith
      rw [hy]
      exact mul_le_mul_of_nonneg_right this hd.le
  have hyG : W.mu G1 ≤ y := by
    refine (h21 W J T x hS1).1.trans ?_
    rw [hy]
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    rw [hCy]; nlinarith
  have hstep := h25 W J T x hS3 y hyD hyG p0.1 hρ0 p0.2 ha0
  rw [← hx] at hstep
  have hJ2 : (J : ℝ) ^ (-(2 : ℝ)) = 1 / (J : ℝ) ^ 2 := by
    rw [Real.rpow_neg hJ0.le, one_div]; norm_num
  rw [hJ2] at hstep
  have hypow : y ^ (3 / 4 : ℝ) = Cy ^ (3 / 4 : ℝ) * Real.log J ^ (3 / 4 : ℝ) * d ^ (3 / 4 : ℝ) := by
    rw [hy, Real.mul_rpow (by positivity) hd.le, Real.mul_rpow hCy0.le (by linarith)]
  set b := Cb * ((J : ℝ) ^ (-(1 / 2) : ℝ) * Real.log J ^ (3 / 4 : ℝ)) with hb
  have hb0 : 0 ≤ b := by
    have : 0 ≤ Real.log J := by linarith
    positivity
  have hineq : d ≤ (C3 + 1) * (1 / (J : ℝ) ^ 2 + W.edge) + b * d ^ (3 / 4 : ℝ) := by
    have e : C3 * ((J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ)) = b * d ^ (3 / 4 : ℝ) := by
      rw [hypow, hb, hCb]; ring
    have e2 : d = x + 1 / (J : ℝ) ^ 2 + W.edge := rfl
    nlinarith
  have hfin := bootstrap hd.le (by positivity) hineq
  have hb4 : b ^ 4 = Cb ^ 4 * (Real.log J ^ 3 / (J : ℝ) ^ 2) := by
    have e1 : ((J : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = 1 / (J : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le,
        show (-(1 / 2) : ℝ) * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJ0.le,
        Real.rpow_natCast, one_div]
    have e2 : (Real.log J ^ (3 / 4 : ℝ)) ^ 4 = Real.log J ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e3 : b ^ 4 = Cb ^ 4 * (((J : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 * (Real.log J ^ (3 / 4 : ℝ)) ^ 4) := by
      rw [hb]; ring
    rw [e3, e1, e2]; ring
  rw [hb4] at hfin
  have hlog3 : 1 / (J : ℝ) ^ 2 ≤ Real.log J ^ 3 / (J : ℝ) ^ 2 := by
    gcongr; exact one_le_pow₀ hlJ
  have hq0 : 0 ≤ Real.log J ^ 3 / (J : ℝ) ^ 2 := by positivity
  have hCb4 : 0 ≤ Cb ^ 4 := by positivity
  nlinarith

/-- The function controlling all of Proposition D, in `t = log log lo`, tends to 0. -/
theorem rate_tendsto (a b c : ℝ) : Tendsto
    (fun t : ℝ => a * (1 + b * t) * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun t : ℝ => Real.exp (-(1 / 3) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h4 : Tendsto (fun t : ℝ => t * Real.exp (-(1 / 3) * t)) atTop (nhds 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 3) (by norm_num)
    refine this.congr fun t => ?_
    rw [Real.rpow_one]
  have h5 : Tendsto (fun t : ℝ => a * c * t ^ (-(3 / 2) : ℝ) + a * b * c * t ^ (-(1 / 2) : ℝ) +
      a * Real.exp (-(1 / 3) * t) + a * b * (t * Real.exp (-(1 / 3) * t))) atTop (nhds 0) := by
    simpa using (((h1.const_mul (a * c)).add (h2.const_mul (a * b * c))).add (h3.const_mul a)).add
      (h4.const_mul (a * b))
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : t ^ (-(1 / 2) : ℝ) = t * t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
  rw [this]; ring

set_option maxHeartbeats 2000000 in
/-- **Proposition D.** -/
theorem PropD (η : ℝ) (hη : 0 < η) (C3 : ℕ) (e : ℝ) (he : 0 < e) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    (W.mu (Es 2) ≤ e ∧ W.mu (Es 3) ≤ e ∧ W.mu (Es 9) ≤ e ∧
      W.mu G1 ≤ e ∧ W.mu G2 ≤ e ∧ W.mu G3 ≤ e) ∧
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) ∧
    (∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) → W.E (badCount S) ≤ e) := by
  obtain ⟨K, hK1, hrig⟩ := exists_rig
  obtain ⟨N1, hrig⟩ := hrig η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨C24, hC24, N4, h24⟩ := L24 K η hη
  obtain ⟨C25, hC25, N5, h25⟩ := L25 K η hη
  obtain ⟨Cf, hCf, N6, hfam⟩ := famRigid η hη
  -- the target smallness `y`
  set y : ℝ := min (min 1 e) ((e / (2 * Cf)) ^ (4 / 3 : ℝ)) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hye : y ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hyf : Cf * y ^ (3 / 4 : ℝ) ≤ e / 2 := by
    have e1 : y ^ (3 / 4 : ℝ) ≤ ((e / (2 * Cf)) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hy0.le (min_le_right _ _) (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at e1
    norm_num at e1
    calc Cf * y ^ (3 / 4 : ℝ) ≤ Cf * (e / (2 * Cf)) := by gcongr
      _ = e / 2 := by field_simp
  set Cm : ℝ := (C20 + C21 + C24) * C25 with hCm
  have hCm0 : 0 < Cm := by positivity
  set c : ℝ := 216 * K ^ (3 / 2 : ℝ) with hc
  -- everything that has to hold for large `lo`
  have hll : Tendsto (fun lo : ℝ => Real.log (Real.log lo)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ev1 := hll.eventually ((rate_tendsto Cm (C3 + 2) c).eventually (gt_mem_nhds hy0))
  have ev2 : ∀ᶠ lo : ℝ in atTop, 54 * (K * Real.log (Real.log lo)) ^ 6 ≤ lo ^ (0.01 : ℝ) := by
    have h := isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    have h' := h.bound (show 0 < 1 / (54 * K ^ 6) by positivity)
    filter_upwards [h', eventually_ge_atTop (Real.exp 1), hll.eventually_ge_atTop 0] with lo h1 h2 h3
    have hlo : 0 < lo := (Real.exp_pos 1).trans_le h2
    have hl : 1 ≤ Real.log lo := by rwa [Real.le_log_iff_exp_le hlo]
    have hl2 : Real.log (Real.log lo) ≤ Real.log lo := Real.log_le_self (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    calc 54 * (K * Real.log (Real.log lo)) ^ 6 ≤ 54 * (K * Real.log lo) ^ 6 := by gcongr
      _ = 54 * K ^ 6 * Real.log lo ^ 6 := by ring
      _ ≤ 54 * K ^ 6 * (1 / (54 * K ^ 6) * lo ^ (0.01 : ℝ)) := by gcongr
      _ = lo ^ (0.01 : ℝ) := by field_simp
  have ev3 : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ C3 ≤ lo ^ (0.01 : ℝ) ∧ Real.log lo ^ 2 ≤ lo ^ (0.01 : ℝ) := by
    have h := isLittleO_log_rpow_rpow_atTop (C3 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    have g := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    filter_upwards [h.bound one_pos, g.bound one_pos, eventually_ge_atTop 1] with lo h1 h2 h3
    have hl : 0 ≤ Real.log lo := Real.log_nonneg h3
    have hlo : 0 ≤ lo := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      Real.rpow_natCast] at h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  have ev4 := Real.tendsto_log_atTop.eventually_ge_atTop (100 : ℝ)
  have ev5 := hll.eventually_ge_atTop (1 : ℝ)
  have ev6 := Real.tendsto_log_atTop.eventually
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually
      (gt_mem_nhds (show 0 < e / (2 * Cf) by positivity)))
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp
    (((ev1.and ev2).and (ev3.and ev4)).and (ev5.and ev6))
  refine ⟨max Nv (max N1 (max N2 (max N3 (max N4 (max N5 N6))))), fun W hW => ?_⟩
  have m0 : Nv ≤ W.lo := (le_max_left _ _).trans hW.le_lo
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a3'⟩, a4⟩, a5, a6⟩ := hNv W.lo m0
  have hW1 : W.Adm η N1 := hW.mono (by simp)
  have hW2 : W.Adm η N2 := hW.mono (by simp)
  have hW3 : W.Adm η N3 := hW.mono (by simp)
  have hW4 : W.Adm η N4 := hW.mono (by simp)
  have hW5 : W.Adm η N5 := hW.mono (by simp)
  have hW6 : W.Adm η N6 := hW.mono (by simp)
  obtain ⟨J, T, hJ3, hJK, hKJ, hR⟩ := hrig W hW1
  set t := Real.log (Real.log W.lo) with ht
  have ht0 : 0 < t := by linarith
  have hJ0 : (0 : ℝ) < J := by positivity
  obtain ⟨x, hS, hd⟩ := h25 W J T hW5 hJ3 hJK (le_trans (by gcongr) a2) hR
  have hdpos := hS.dp_pos
  set d := dp W J x with hdd
  -- bound for `d`
  have hedge : W.edge = Real.exp (-(1 / 3) * t) := by
    unfold Win.edge
    rw [Real.rpow_def_of_pos (by linarith), ← ht, mul_comm]
  have hdt : d ≤ C25 * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t)) := by
    refine hd.trans ?_
    rw [hedge]
    gcongr
    have hlJ : Real.log J ≤ 6 * (J : ℝ) ^ (1 / 6 : ℝ) := by
      have := Real.log_le_rpow_div hJ0.le (show (0 : ℝ) < 1 / 6 by norm_num)
      linarith [this]
    have hlJ0 : 0 ≤ Real.log J := Real.log_nonneg (by
      have : (3 : ℝ) ≤ J := by exact_mod_cast hJ3
      linarith)
    have e1 : Real.log J ^ 3 ≤ 216 * (J : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.log J ^ 3 ≤ (6 * (J : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlJ0 hlJ 3
        _ = 216 * ((J : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := by ring
        _ = 216 * (J : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    have e2 : Real.log J ^ 3 / (J : ℝ) ^ 2 ≤ 216 * (J : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast (J : ℝ) 2, ← Real.rpow_add hJ0]
      refine e1.trans (le_of_eq ?_)
      norm_num
    refine e2.trans ?_
    rw [hc, mul_assoc]
    gcongr
    have e3 : t / K ≤ J := by rw [div_le_iff₀ (by linarith)]; linarith
    calc (J : ℝ) ^ (-(3 / 2) : ℝ) ≤ (t / K) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) e3 (by norm_num)
      _ = K ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) := by
          rw [Real.div_rpow ht0.le (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ K)]
          field_simp
  have hC3 : (0 : ℝ) ≤ C3 := Nat.cast_nonneg _
  have hmain : (C20 + C21 + C24) * (1 + (C3 + 2) * t) * d ≤ y := by
    refine le_trans ?_ a1.le
    rw [hCm]
    calc (C20 + C21 + C24) * (1 + (C3 + 2) * t) * d
        ≤ (C20 + C21 + C24) * (1 + (C3 + 2) * t) *
          (C25 * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t))) := by gcongr
      _ = _ := by ring
  have hfac : ∀ c' : ℝ, 0 ≤ c' → c' ≤ C20 + C21 + C24 → c' * d ≤ y := fun c' h0 h1 => by
    refine le_trans ?_ hmain
    refine mul_le_mul_of_nonneg_right ?_ hdpos.le
    have : 1 ≤ 1 + (C3 + 2) * t := by
      have : 0 ≤ (C3 + 2) * t := by positivity
      linarith
    nlinarith
  have hS' : ∀ N', W.Adm η N' → Setup K η N' W J T x := fun N' h =>
    ⟨h, hS.three_le, hS.J_le, hS.rig, hS.x_nonneg, hS.bound⟩
  have hlo1 : 1 ≤ Real.log W.lo := hW.one_lt_log.le
  have hDm : ∀ m : ℕ, m ≤ C3 + 2 → Real.log W.lo ^ m ≤ W.lo ^ (0.01 : ℝ) → ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ≤ Real.log W.lo ^ m → W.D h ≤ y := by
    intro m hm hm' h hh hle
    refine (h24 W J T x (hS' N4 hW4) h hh (hle.trans hm')).trans ?_
    refine le_trans ?_ hmain
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
    have hl : Real.log h ≤ (C3 + 2) * t := by
      have e1 := Real.log_le_log hh0 hle
      rw [Real.log_pow, ← ht] at e1
      refine e1.trans ?_
      gcongr
      exact_mod_cast hm
    have hl0 : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
    refine mul_le_mul_of_nonneg_right ?_ hdpos.le
    have : C24 ≤ C20 + C21 + C24 := by linarith
    gcongr
  have h21' := h21 W J T x (hS' N3 hW3)
  have hE : ∀ s : ℕ, s = 2 ∨ s = 3 ∨ s = 9 → W.mu (Es s) ≤ y := fun s hs =>
    (h20 W J T x (hS' N2 hW2) s hs).trans (hfac C20 hC20.le (by linarith))
  have hG : ∀ S : Set ℕ, W.mu S ≤ C21 * dp W J x → W.mu S ≤ y := fun S h =>
    h.trans (hfac C21 hC21.le (by linarith))
  refine ⟨⟨(hE 2 (by simp)).trans hye, (hE 3 (by simp)).trans hye, (hE 9 (by simp)).trans hye,
    (hG _ h21'.1).trans hye, (hG _ h21'.2.1).trans hye, (hG _ h21'.2.2).trans hye⟩,
    fun h hh hle => (hDm C3 (by omega) a3 h hh hle).trans hye, fun z S hz hfamS hSA hzs => ?_⟩
  have h100 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y := fun h hh hle =>
    hDm 2 (by omega) a3' h hh (hle.trans (by nlinarith))
  have := hfam W hW6 y hy0.le hy1 (hE 3 (by simp)) (hE 9 (by simp)) (hG _ h21'.1) (hG _ h21'.2.2)
    h100 z S hz hfamS hSA hzs
  refine this.trans ?_
  have a6' : W.edge < e / (2 * Cf) := a6
  have : Cf * W.edge ≤ e / 2 := by
    calc Cf * W.edge ≤ Cf * (e / (2 * Cf)) := by gcongr
      _ = e / 2 := by field_simp
  linarith

end E424
