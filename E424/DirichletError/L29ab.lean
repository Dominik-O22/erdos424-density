module

public import E424.DirichletError.L29
public import E424.DirichletError.L29abAux
public import E424.MacroRigidity
public import E424.PropD

@[expose] public section

/-!
# Section 7 of the outline: L29ab
-/

set_option linter.style.header false
open Finset MeasureTheory Filter Topology

namespace E424

/-- `∑_{N ∈ 𝒩(W)} ∫_{|t| ≤ N/H1} |Err_N^S|²`. -/
noncomputable def errSum (W : Win) (S : Finset ℕ) : ℝ :=
  ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2

/-- **Lemma 29 (a)**: the block `S2` at `K2 = (log lo)^C2`. The last bracket `E(rc·bad)` is bounded by
AM-GM (`pt_rb_le`), the shifted fourth moments by `E_shift4_le`, and `D_W` by Proposition D. -/
theorem L29a (η cS e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (he : 0 < e) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S → errSum W S ≤ e * W.len := by
  obtain ⟨C29, hC29, N29, h29⟩ := L29
  obtain ⟨C14, hC14, hL14⟩ := L14
  -- constants (opaque, with their defining equations)
  obtain ⟨K5, hK5⟩ : ∃ x : ℝ, x = 2 * (2 * C14 + 1) := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ x : ℝ, x = C14 + 1 := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ x : ℝ, x = 3 / 2 + K4 / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = 16 + 8 * K5 / cS ^ 4 := ⟨_, rfl⟩
  have hK5p : 0 < K5 := by rw [hK5]; positivity
  have hK4p : 0 < K4 := by rw [hK4]; positivity
  have hKbp : 0 < Kb := by rw [hKb]; positivity
  have hQp : 0 < Q := by rw [hQ]; positivity
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = e * cS ^ 2 / (3 * C29 * Kb) := ⟨_, rfl⟩
  have hδp : 0 < δ := by rw [hδ]; positivity
  obtain ⟨E1, hE1⟩ : ∃ x : ℝ, x = e ^ 2 / (9 * C29 ^ 2 * Q) := ⟨_, rfl⟩
  have hE1p : 0 < E1 := by rw [hE1]; positivity
  obtain ⟨e1, he1⟩ : ∃ x : ℝ, x = min (δ ^ 2) E1 := ⟨_, rfl⟩
  have he1p : 0 < e1 := by rw [he1]; exact lt_min (by positivity) hE1p
  have he1δ : e1 ≤ δ ^ 2 := by rw [he1]; exact min_le_left _ _
  have he1E : e1 ≤ E1 := by rw [he1]; exact min_le_right _ _
  obtain ⟨ηR, hηR⟩ : ∃ x : ℝ, x = e * cS ^ 2 / (3 * C29) := ⟨_, rfl⟩
  have hηRp : 0 < ηR := by rw [hηR]; positivity
  obtain ⟨N2, hN2⟩ := PropD η hη (C2 * 200 + 3) e1 he1p
  -- eventual facts in `lo`
  have hQe : ∀ᶠ lo : ℝ in atTop, 1 / H1 lo < ηR / 2 := by
    have hT : Tendsto (fun lo : ℝ => 1 / H1 lo) atTop (𝓝 0) := by
      have h1 : Tendsto (fun lo : ℝ => Real.log lo ^ (C2 * 200)) atTop atTop :=
        (tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop
      have h2 : (fun lo : ℝ => 1 / H1 lo) = fun lo => (Real.log lo ^ (C2 * 200))⁻¹ := by
        funext lo; unfold H1 K2; rw [← pow_mul, one_div]
      rw [h2]
      exact tendsto_inv_atTop_zero.comp h1
    exact (tendsto_order.1 hT).2 _ (by positivity)
  have hRe : ∀ᶠ lo : ℝ in atTop, lo ^ (-(0.01 : ℝ)) < ηR / 2 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01))).2 _ (by positivity)
  have hH8e : ∀ᶠ lo : ℝ in atTop, 8 * H1 lo ≤ lo ^ (0.001 : ℝ) := by
    filter_upwards [eventually_log_pow_le (C2 * 200) (δ := 0.001) (by norm_num) (c := 8)
      (by norm_num)] with lo hlo
    unfold H1 K2
    rw [← pow_mul]
    exact hlo
  have hz3e : ∀ᶠ lo : ℝ in atTop, 3 ≤ K2 lo := by
    have h1 : Tendsto (fun lo : ℝ => K2 lo) atTop atTop := by
      unfold K2
      exact (tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop
    exact h1.eventually_ge_atTop 3
  have hcarde : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ (C2 * 200 * 4) ≤ lo := by
    filter_upwards [eventually_log_pow_le (C2 * 200 * 4) (δ := 1) (by norm_num) (c := 1)
      (by norm_num)] with lo hlo
    simpa using hlo
  have hsqe : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ (C2 * 200) ≤ Real.exp (Real.sqrt (Real.log lo)) :=
    eventually_pow_le_exp_sqrt _
  have hse : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ (C2 * 200) ≤ lo ^ (0.49 : ℝ) := by
    filter_upwards [eventually_log_pow_le (C2 * 200) (δ := 0.49) (by norm_num) (c := 1)
      (by norm_num)] with lo hlo
    simpa using hlo
  have hlog8e : ∀ᶠ lo : ℝ in atTop, 8 ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop 8
  have hηlog : ∀ᶠ lo : ℝ in atTop, 1 ≤ η * Real.log lo :=
    (Real.tendsto_log_atTop.const_mul_atTop hη).eventually_ge_atTop 1
  have hge3 : ∀ᶠ lo : ℝ in atTop, 3 ≤ lo := eventually_ge_atTop 3
  have hall := hQe.and (hRe.and (hH8e.and (hz3e.and (hcarde.and (hsqe.and (hse.and (hlog8e.and (hηlog.and hge3))))))))
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp hall
  refine ⟨max (max N29 N2) N4, ?_⟩
  intro W hW ρ S hρ hS
  have hWlo : max (max N29 N2) N4 ≤ W.lo := hW.le_lo
  have hN29 : N29 ≤ W.lo := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hWlo
  have hW2 : W.Adm η N2 := hW.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨hQW, hRW, hH8W, hz3W, hcarW, hsqW, hseW, hlog8W, hηlogW, hge3W⟩ :=
    hN4 W.lo (le_trans (le_max_right _ _) hWlo)
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hlo1 : 1 ≤ W.lo := by linarith
  have hlo0 : 0 < W.lo := by linarith
  have hhi : W.lo ≤ W.hi := hW.lo_lt.le
  have hlenpos : 0 < W.len := hW.len_pos hη
  have hlen1 : 1 ≤ W.len := le_trans hηlogW hW.le_len
  have hloge : Real.log 2 ≤ W.len := le_trans (by linarith [Real.log_two_lt_d9]) hlen1
  have hlog0 : 0 ≤ Real.log W.lo := by linarith
  -- the block parameter `H = H1 lo = (log lo)^(C2 * 200)`
  obtain ⟨H, hHdef⟩ : ∃ x : ℝ, x = H1 W.lo := ⟨_, rfl⟩
  have hH_eq : H = Real.log W.lo ^ (C2 * 200) := by
    rw [hHdef]; unfold H1 K2; rw [← pow_mul]
  have hHpos : 1 ≤ H := by rw [hH_eq]; exact one_le_pow₀ (by linarith)
  have hH8 : 8 * H ≤ W.lo ^ (0.001 : ℝ) := by rw [hHdef]; exact hH8W
  have hHle : H ≤ W.lo ^ (0.001 : ℝ) := by linarith
  have hHlo : 8 * H ≤ W.lo := hH8.trans (by
    calc W.lo ^ (0.001 : ℝ) ≤ W.lo ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      _ = W.lo := Real.rpow_one _)
  have hQW' : 1 / H < ηR / 2 := by rw [hHdef]; exact hQW
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = 1 / H + W.lo ^ (-(0.01 : ℝ)) := ⟨_, rfl⟩
  have hRle : R ≤ e * cS ^ 2 / (3 * C29) := by
    rw [← hηR, hR]; linarith
  have hR0 : 0 ≤ R := by
    rw [hR]; exact add_nonneg (div_nonneg zero_le_one (by linarith)) (Real.rpow_nonneg hlo0.le _)
  -- the family `S` at `z = K2 lo`
  obtain ⟨z, hz⟩ : ∃ x : ℝ, x = K2 W.lo := ⟨_, rfl⟩
  have hz200 : z ^ 200 = Real.log W.lo ^ (C2 * 200) := by
    rw [hz]; unfold K2; rw [← pow_mul]
  have hfam : IsFam z S := by rw [hz]; exact hS.fam
  have hz3 : 3 ≤ z := by rw [hz]; exact hz3W
  have hz2 : 2 ≤ z := by linarith
  have hsle : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.49 : ℝ) := fun s hs =>
    (hfam s hs).2.1.trans (by rw [hz200]; exact hseW)
  have hsub : S ⊆ Finset.Icc 1 ⌊z ^ 200⌋₊ := fun s hs => by
    have h1 : (s : ℝ) ≤ z ^ 200 := (hfam s hs).2.1
    have h2 : (1 : ℝ) ≤ s := by have := (hfam s hs).1; linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h2, Nat.le_floor h1⟩
  have hcardR : (S.card : ℝ) ≤ z ^ 200 := by
    have h1 : S.card ≤ ⌊z ^ 200⌋₊ := by
      have := Finset.card_le_card hsub
      simpa using this
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hcardW : (S.card : ℝ) ^ 4 ≤ W.lo := by
    have h1 : (S.card : ℝ) ^ 4 ≤ (z ^ 200) ^ 4 := pow_le_pow_left₀ (by positivity) hcardR 4
    rw [hz200, ← pow_mul] at h1
    exact h1.trans hcarW
  have hL14' : ∀ V : Win, 1 ≤ V.lo → V.lo ≤ V.hi →
      V.sum (fun n => rc S n ^ 4) ≤ C14 * V.len + (S.card : ℝ) ^ 4 / V.lo :=
    fun V h1 h2 => hL14 z hz2 S hfam V h1 h2
  -- unshifted fourth moment and the shifted ones
  have hE4 : W.E (fun n => rc S n ^ 4) ≤ K4 := by
    have h1 := hL14' W hlo1 hhi
    have h2 : (S.card : ℝ) ^ 4 / W.lo ≤ 1 := by rw [div_le_one hlo0]; exact hcardW
    have h3 : C14 * 1 ≤ C14 * W.len := mul_le_mul_of_nonneg_left hlen1 hC14.le
    unfold Win.E
    rw [div_le_iff₀ hlenpos, hK4]
    linarith
  have hshift4 : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.E (fun n => rc S (n + h) ^ 4) ≤ K5 := fun h hh => by
    rw [hK5]
    exact E_shift4_le W S hC14.le h hlo1 hhi hlen1 (by linarith) (by linarith) hcardW hL14'
  have hV : ∀ h : ℕ, (h : ℝ) ≤ 8 * H →
      W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ 16 * ms S ^ 4 + 8 * K5 := fun h hh =>
    E_fourth_le W (fun n => rc S (n + h)) (ms S) K5 hlo1 hhi hloge (hshift4 h hh)
  -- `D_W h ≤ e1` for `h ≤ 8H` (Proposition D, `C3 = 200 C2 + 3`)
  have hD : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ e1 := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have : W.D 0 = 0 := by simp [Win.D, Win.E, Win.sum, ind]
      linarith
    · refine (hN2 W hW2).2.1 h hpos ?_
      rw [hH_eq] at hh
      calc (h : ℝ) ≤ 8 * Real.log W.lo ^ (C2 * 200) := hh
        _ ≤ Real.log W.lo ^ (C2 * 200 + 3) := eight_mul_pow_le _ _ hlog8W
  -- the last bracket: `E(rc·bad) ≤ δ Kb`
  have hA : ∀ s ∈ S, s ∈ A ∧ s % 3 = 2 := fun s hs => by
    obtain ⟨hA', hmod, -⟩ := hS.mem s hs
    exact ⟨hA', by omega⟩
  have hbad : W.E (badCount S) ≤ e1 :=
    (hN2 W hW2).2.2 z S hz3 hfam hA (by rw [hz200]; exact hsqW)
  have hb : W.E (fun n => rc S n * badCount S n) ≤ δ * Kb := by
    have h1 := E_rb_le W S hδp hlo1 hhi hloge hE4
    have h2 : 1 / (2 * δ) * W.E (badCount S) ≤ δ / 2 := by
      calc 1 / (2 * δ) * W.E (badCount S) ≤ 1 / (2 * δ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_left (hbad.trans he1δ) (by positivity)
        _ = δ / 2 := by field_simp
    have h3 : δ * (1 + K4 / 2) + δ / 2 = δ * Kb := by rw [hKb]; ring
    linarith
  have hm : cS ≤ ms S := hS.mass
  have hm0 : 0 < ms S := by linarith
  have hL := h29 W hlo3 hN29 hlen1 z S hz3 hfam hsle hm0 H hHpos hHle e1
    (16 * ms S ^ 4 + 8 * K5) (δ * Kb) hD hV hb
  -- `√(e1 V) ≤ e m² / (3 C29)`
  have hs : Real.sqrt (e1 * (16 * ms S ^ 4 + 8 * K5)) ≤ e * ms S ^ 2 / (3 * C29) := by
    have hQm : 16 * ms S ^ 4 + 8 * K5 ≤ Q * ms S ^ 4 := by
      have h1 : 1 ≤ ms S ^ 4 / cS ^ 4 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hc.le hm 4
      have h2 : Q * ms S ^ 4 = 16 * ms S ^ 4 + 8 * K5 * (ms S ^ 4 / cS ^ 4) := by
        rw [hQ]; field_simp
      rw [h2]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * K5)]
    have hV' : e1 * (16 * ms S ^ 4 + 8 * K5) ≤ (e * ms S ^ 2 / (3 * C29)) ^ 2 := by
      calc e1 * (16 * ms S ^ 4 + 8 * K5) ≤ E1 * (Q * ms S ^ 4) :=
            mul_le_mul he1E hQm (by positivity) hE1p.le
        _ = (e * ms S ^ 2 / (3 * C29)) ^ 2 := by
            rw [hE1]; have := hQp.ne'; field_simp; ring
    calc Real.sqrt (e1 * (16 * ms S ^ 4 + 8 * K5))
        ≤ Real.sqrt ((e * ms S ^ 2 / (3 * C29)) ^ 2) := Real.sqrt_le_sqrt hV'
      _ = e * ms S ^ 2 / (3 * C29) := Real.sqrt_sq (by positivity)
  have hb' : δ * Kb ≤ e * cS ^ 2 / (3 * C29) :=
    le_of_eq (by rw [hδ]; field_simp)
  -- the statement's sum is the one of Lemma 29
  have hconv : errSum W S =
      ∑ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 := by
    unfold errSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have hN : 0 ≤ (2 : ℝ) ^ k / H := div_nonneg (by positivity) (by linarith)
    have hab : -((2 : ℝ) ^ k / H) ≤ (2 : ℝ) ^ k / H := by linarith
    unfold Low
    rw [← hHdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [hconv]
  refine hL.trans ?_
  rw [← hR]
  exact L29a_alg C29 cS e (ms S) R _ (δ * Kb) W.len hC29 hc he hm hm0 hlenpos.le hR0
    (mul_pos hδp hKbp).le hRle hb' hs

/-- **Lemma 29 (b)**: the macroscopic family `S3` at `lo^0.45`, `τ3 = 1/100`. Uses Lemma 27(i). -/
theorem L29b (η cS : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) : ∃ C > 0, ∀ e > 0,
    ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    Nε ≤ W.lo ^ (1 / 2 : ℝ) →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S →
      errSum W S ≤ (C * (ε + ε') + e) * W.len := by
  obtain ⟨C29, hC29, N29, h29⟩ := L29
  set B : ℝ := 2 ^ 224 with hB
  have hB0 : 0 < B := by positivity
  clear_value B
  refine ⟨C29 * (100 * B / cS), by positivity, fun e he => ?_⟩
  -- tolerances: `δ` for the `sqrt(yV)` term, `e1` for `y = D` bound, `e2` for L27, `ηQ` for `1/H + lo^{-0.01}`
  set G : ℝ := (1 + 100 * B / cS) ^ 2 with hG
  have hG0 : 0 < G := by rw [hG]; positivity
  clear_value G
  set δ : ℝ := e / (3 * C29 * G) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  clear_value δ
  set e1 : ℝ := δ ^ 2 / 2 with he1
  have he10 : 0 < e1 := by rw [he1]; positivity
  clear_value e1
  set e2 : ℝ := e * cS / (3 * C29 * (100 * B)) with he2
  have he20 : 0 < e2 := by rw [he2]; positivity
  clear_value e2
  set ηQ : ℝ := e * cS ^ 2 / (3 * C29 * 10 ^ 4) with hηQ
  have hηQ0 : 0 < ηQ := by rw [hηQ]; positivity
  clear_value ηQ
  obtain ⟨N2, hN2⟩ := PropD η hη (C2 * 200 + 3) e1 he10
  obtain ⟨N3, hN3⟩ := L27 η cS (1 / 100) e2 hη hη1 hc (by norm_num) (by norm_num) he20
  -- eventual facts in `lo`
  have hQ : ∀ᶠ lo : ℝ in atTop, 1 / H1 lo < ηQ / 2 := by
    have hT : Tendsto (fun lo : ℝ => 1 / H1 lo) atTop (𝓝 0) := by
      have h1 : Tendsto (fun lo : ℝ => Real.log lo ^ (C2 * 200)) atTop atTop :=
        (tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop
      have h2 : (fun lo : ℝ => 1 / H1 lo) = fun lo => (Real.log lo ^ (C2 * 200))⁻¹ := by
        funext lo; unfold H1 K2; rw [← pow_mul, one_div]
      rw [h2]
      exact tendsto_inv_atTop_zero.comp h1
    exact (tendsto_order.1 hT).2 _ (by positivity)
  have hR : ∀ᶠ lo : ℝ in atTop, lo ^ (-(0.01 : ℝ)) < ηQ / 2 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01))).2 _ (by positivity)
  have hH8 : ∀ᶠ lo : ℝ in atTop, 8 * H1 lo ≤ lo ^ (0.001 : ℝ) := by
    filter_upwards [eventually_log_pow_le (C2 * 200) (δ := 0.001) (by norm_num) (c := 8)
      (by norm_num)] with lo hlo
    unfold H1 K2
    rw [← pow_mul]
    exact hlo
  have hlo2 : ∀ᶠ lo : ℝ in atTop, 2 ≤ lo ^ (0.004 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.004)).eventually_ge_atTop 2
  have hz3 : ∀ᶠ lo : ℝ in atTop, 3 ≤ lo ^ (0.0045 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0045)).eventually_ge_atTop 3
  have hlog8 : ∀ᶠ lo : ℝ in atTop, 8 ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop 8
  have hηlog : ∀ᶠ lo : ℝ in atTop, 1 ≤ η * Real.log lo :=
    (Real.tendsto_log_atTop.const_mul_atTop hη).eventually_ge_atTop 1
  have hge3 : ∀ᶠ lo : ℝ in atTop, 3 ≤ lo := eventually_ge_atTop 3
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp
    (hQ.and (hR.and (hH8.and (hlo2.and (hz3.and (hlog8.and (hηlog.and hge3)))))))
  refine ⟨max (max N29 N2) (max N3 N4), ?_⟩
  intro β ε ε' Nε hε hε' hext W hW hlen hβ hNε ρ S hρ hS
  have hWlo : max (max N29 N2) (max N3 N4) ≤ W.lo := hW.le_lo
  obtain ⟨hQW, hRW, hH8W, hlo2W, hz3W, hlog8W, hηlogW, hge3W⟩ :=
    hN4 W.lo (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hWlo)
  have hN29 : N29 ≤ W.lo := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hWlo
  have hW2 : W.Adm η N2 := hW.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hW3 : W.Adm η N3 := hW.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hlo1 : 1 ≤ W.lo := by linarith
  have hlo0 : 0 < W.lo := by linarith
  have hlenpos : 0 < W.len := hW.len_pos hη
  have hlen1 : 1 ≤ W.len := le_trans hηlogW hW.le_len
  have hloge : Real.log 2 ≤ W.len := le_trans (by linarith [Real.log_two_lt_d9]) hlen1
  have hlog0 : 0 ≤ Real.log W.lo := by linarith
  -- the block parameter `H = H1 lo = (log lo)^(C2 * 200)`
  set H := H1 W.lo with hHdef
  clear_value H
  have hH_eq : H = Real.log W.lo ^ (C2 * 200) := by
    rw [hHdef]; unfold H1 K2; rw [← pow_mul]
  have hHpos : 1 ≤ H := by rw [hH_eq]; exact one_le_pow₀ (by linarith)
  have hHle : H ≤ W.lo ^ (0.001 : ℝ) := by linarith [hH8W]
  -- `hi ≤ lo^1.004`, from `len ≤ 4 η log lo`
  have hhi : W.hi ≤ W.lo ^ (1.004 : ℝ) := by
    have hexp : W.hi = W.lo * Real.exp W.len := by
      rw [Win.len, Real.exp_log (div_pos hW.hi_pos hlo0)]
      field_simp
    have h1 : Real.exp W.len ≤ W.lo ^ (4 * η) := by
      rw [Real.rpow_def_of_pos hlo0]
      calc Real.exp W.len ≤ Real.exp (4 * η * Real.log W.lo) := Real.exp_le_exp.mpr hlen
        _ = Real.exp (Real.log W.lo * (4 * η)) := by ring_nf
    have h2 : W.lo * W.lo ^ (4 * η) = W.lo ^ (1 + 4 * η) := by
      rw [Real.rpow_add hlo0, Real.rpow_one]
    have h3 : W.lo ^ (1 + 4 * η) ≤ W.lo ^ (1.004 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith)
    calc W.hi = W.lo * Real.exp W.len := hexp
      _ ≤ W.lo * W.lo ^ (4 * η) := mul_le_mul_of_nonneg_left h1 hlo0.le
      _ = W.lo ^ (1 + 4 * η) := h2
      _ ≤ W.lo ^ (1.004 : ℝ) := h3
  -- the family parameter `z = Y^(1/100)`, `Y = lo^0.45`
  set Y := W.lo ^ (0.45 : ℝ) with hY
  clear_value Y
  set z := Y ^ (1 / 100 : ℝ) with hz
  clear_value z
  have hY1 : 1 < Y := by rw [hY]; exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hz_eq : z = W.lo ^ (0.0045 : ℝ) := by
    rw [hz, hY, ← Real.rpow_mul hlo0.le]; norm_num
  have hz3' : 3 ≤ z := by rw [hz_eq]; exact hz3W
  have hz224 : z ^ 224 = W.lo ^ (1.008 : ℝ) := by
    rw [hz_eq, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]; norm_num
  have hWz : W.hi + 8 * H ≤ z ^ 224 := by
    rw [hz224]
    have h8 : 8 * H ≤ W.lo ^ (1.004 : ℝ) :=
      le_trans hH8W (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num))
    have h5 : W.lo ^ (1.008 : ℝ) = W.lo ^ (0.004 : ℝ) * W.lo ^ (1.004 : ℝ) := by
      rw [← Real.rpow_add hlo0]; norm_num
    rw [h5]
    nlinarith [Real.rpow_nonneg hlo0.le (1.004 : ℝ)]
  -- the macroscopic family
  have hS_rough : ∀ s ∈ S, Rough z s := fun s hs => by
    rw [hz]; exact (hS.mem s hs).2.2.2.2
  have hrcAll : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ W.hi + 8 * H → rc S m ≤ B := fun m hm hmH => by
    rw [hB]; exact L14_pointwise z (by linarith) S hS_rough 224 m hm (hmH.trans hWz)
  have hfam : IsFam z S := fun s hs => by
    obtain ⟨-, -, hYs, hsY, hR⟩ := hS.mem s hs
    have hzY : z < Y := by
      have := Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num : (1 / 100 : ℝ) < 1)
      rw [Real.rpow_one] at this
      rwa [hz]
    have hR' : Rough z s := by rw [hz]; exact hR
    have hz200 : z ^ 200 = Y ^ (2 : ℝ) := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    refine ⟨lt_of_lt_of_le hzY hYs, ?_, hR'⟩
    rw [hz200]
    exact hsY.trans (Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num))
  have hsle : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.49 : ℝ) := fun s hs => by
    obtain ⟨-, -, -, hsY, -⟩ := hS.mem s hs
    have hpow : Y ^ (1 + 1 / 100 : ℝ) = W.lo ^ (0.45 * (1 + 1 / 100) : ℝ) := by
      rw [hY, ← Real.rpow_mul hlo0.le]
    refine hsY.trans ?_
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
  have hmass : cS / 100 ≤ ms S := by have := hS.mass; linarith
  have hMpos : 0 < ms S := by linarith
  -- shifts stay below `hi + 8H`
  have hshift : ∀ n ∈ W.pts, ∀ h : ℕ, (h : ℝ) ≤ 8 * H →
      1 ≤ n + h ∧ ((n + h : ℕ) : ℝ) ≤ W.hi + 8 * H := by
    intro n hn h hh
    obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hW.hi_pos.le).mp hn
    have h1 : (1 : ℝ) ≤ n := by linarith
    have h1' : 1 ≤ n := by exact_mod_cast h1
    refine ⟨by omega, ?_⟩
    push_cast
    linarith
  have hrc_pt : ∀ n ∈ W.pts, rc S n ≤ B := fun n hn => by
    obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hW.hi_pos.le).mp hn
    have h1 : (1 : ℝ) ≤ n := by linarith
    have h1' : 1 ≤ n := by exact_mod_cast h1
    exact hrcAll n h1' (by linarith [show (0 : ℝ) ≤ 8 * H by linarith])
  -- fourth moments of the shifted divisor counts
  have hV : ∀ h : ℕ, (h : ℝ) ≤ 8 * H →
      W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ 2 * (ms S + B) ^ 4 := by
    intro h hh
    refine le_trans (W.E_mono hlenpos.le (fun n hn => ?_))
      (E_const_le W _ (by positivity) hlo1 hW.lo_lt.le hloge)
    obtain ⟨hn1, hnH⟩ := hshift n hn h hh
    have hr := hrcAll (n + h) hn1 hnH
    have hr0 := rc_nonneg S (n + h)
    have h1 : |ms S - rc S (n + h)| ≤ ms S + B :=
      abs_le.mpr ⟨by linarith [ms_nonneg S], by linarith [ms_nonneg S]⟩
    calc (ms S - rc S (n + h)) ^ 4 = |ms S - rc S (n + h)| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _).symm
      _ ≤ (ms S + B) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
  -- `D_W h ≤ e1` for `h ≤ 8H`, from Proposition D with `C3 = 200 C2 + 3`
  have hD : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ e1 := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have : W.D 0 = 0 := by simp [Win.D, Win.E, Win.sum, ind]
      linarith
    · refine (hN2 W hW2).2.1 h hpos ?_
      calc (h : ℝ) ≤ 8 * H := hh
        _ = 8 * Real.log W.lo ^ (C2 * 200) := by rw [hH_eq]
        _ ≤ Real.log W.lo ^ (C2 * 200 + 3) := eight_mul_pow_le _ _ hlog8W
  -- the last bracket: `rc ≤ B` on the window, then Lemma 27(i) for `E(badCount)`
  have hbad0 : ∀ n : ℕ, 0 ≤ badCount S n := fun n => Finset.sum_nonneg fun s _ => ind_nonneg _
  have hb : W.E (fun n => rc S n * badCount S n) ≤ B * (ms S * (ε + ε' + e2)) := by
    have hL27 := (hN3 β ε ε' Nε hε hε' hext W hW3 hlen hβ 0.45
      (by norm_num) (by norm_num) (hNε.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)))
      ρ S hρ (by rw [← hY]; exact hS)).1
    have hbad : W.E (badCount S) ≤ ms S * (ε + ε' + e2) := by
      have h := (div_le_iff₀ hMpos).mp hL27
      linarith
    calc W.E (fun n => rc S n * badCount S n) ≤ W.E (fun n => B * badCount S n) :=
          W.E_mono hlenpos.le (fun n hn => mul_le_mul_of_nonneg_right (hrc_pt n hn) (hbad0 n))
      _ = B * W.E (badCount S) := by rw [Win.E_const_mul]
      _ ≤ B * (ms S * (ε + ε' + e2)) := mul_le_mul_of_nonneg_left hbad hB0.le
  have hL := h29 W hlo3 hN29 hlen1 z S hz3' hfam hsle hMpos H hHpos hHle e1
    (2 * (ms S + B) ^ 4) (B * (ms S * (ε + ε' + e2))) hD hV hb
  -- the statement's sum is the one of Lemma 29
  have hconv : errSum W S =
      ∑ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 := by
    unfold errSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have hN : 0 ≤ (2 : ℝ) ^ k / H := div_nonneg (by positivity) (by linarith)
    have hab : -((2 : ℝ) ^ k / H) ≤ (2 : ℝ) ^ k / H := by linarith
    unfold Low
    rw [← hHdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hsq : Real.sqrt (e1 * (2 * (ms S + B) ^ 4)) = δ * (ms S + B) ^ 2 := by
    rw [show e1 * (2 * (ms S + B) ^ 4) = (δ * (ms S + B) ^ 2) ^ 2 by rw [he1]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hconv]
  refine hL.trans ?_
  rw [hsq]
  have hR0 : 0 ≤ 1 / H + W.lo ^ (-(0.01 : ℝ)) :=
    add_nonneg (div_nonneg zero_le_one (by linarith)) (Real.rpow_nonneg hlo0.le _)
  exact L29b_alg C29 B cS e δ G e2 ηQ (1 / H + W.lo ^ (-(0.01 : ℝ))) (ms S) ε ε' W.len hC29
    hB0 hc he hmass hMpos hε hε' he20 (by linarith [hQW, hRW]) hR0 hδ hG hηQ he2 hδ0 hlenpos.le

end E424
