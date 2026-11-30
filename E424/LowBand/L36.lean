module

public import E424.LowBand.Defs
public import E424.LowBand.L36Aux2

@[expose] public section

/-!
# Section 9 of the outline: L36
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 36**, `S`-average of `d`. The factor `1/τ` on `√ςn` is missing in v2. `C` must not depend
on `τ`. -/
theorem L36 (η cS : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) : ∃ C > 0, ∀ τ e : ℝ,
    0 < τ → τ ≤ 1 / 100 → τ ≤ η / 4 → 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    W.len ≤ 21 / 10 * η * Real.log W.lo →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (Y5 W) ρ S → ∀ ςn ςy q : ℝ,
    0 ≤ ςn → 0 ≤ ςy → L2err W ≤ ςn * W.len → L2err (Wy W) ≤ ςy * W.len →
    W.E (badCount S) / ms S ≤ q →
      (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤
        C * (q + Real.sqrt ςn / τ + Real.sqrt ςy) + e := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 ^ 252 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; positivity
  refine ⟨2 + 4 * R / cS, by positivity, fun τ e hτ hτ1 hτη he => ?_⟩
  -- everything needed for large `lo`
  set M := 6 + 4 * R / (cS * τ) with hM
  have hM0 : 0 < M := by positivity
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, max (20 / η) (5 / 2 / τ) ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, 4 * M / e ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev3 : ∀ᶠ lo : ℝ in Filter.atTop, 2 ≤ lo ^ (0.004 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ lo : ℝ in Filter.atTop, N1 ≤ lo ^ (0.6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max N1 N2, fun W hW _ ρ S _ hS ςn ςy q hςn hςy hVn hVy hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN2 W.lo ((le_max_right _ _).trans hW.le_lo)
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  set lo := W.lo with hlo
  set Lo := Real.log lo with hLo
  have hLη : 20 ≤ η * Lo := by
    have := (le_max_left _ _).trans h1
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hLτ : 5 / 2 ≤ τ * Lo := by
    have := (le_max_right _ _).trans h1
    rwa [div_le_iff₀ hτ, mul_comm] at this
  have hLo0 : 0 < Lo := by linarith [hW.one_lt_log]
  have hLo20 : 20000 ≤ Lo := by nlinarith
  have hlen1 := hW.le_len
  have hlen2 := hW.len_le
  have hlen : W.len = Real.log W.hi - Lo := Real.log_div hhi0.ne' hlo0.ne'
  set Λ := W.len with hΛ
  have hΛ20 : 20 ≤ Λ := by linarith
  have hell : ell W = 0.4 * Lo := rfl
  have hLt : Lt W τ = τ * (0.4 * Lo) := rfl
  have hLt1 : 1 ≤ Lt W τ := by rw [hLt]; linarith
  have hLt2 : Lt W τ ≤ 0.1 * Λ := by rw [hLt]; nlinarith
  have hX : Xlen W τ = Λ - 6 - 2 * Lt W τ := rfl
  have hX2 : Λ ≤ 2 * Xlen W τ := by rw [hX]; linarith
  have hY0 : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hYlog : Real.log (Y5 W) = ell W := Real.log_rpow hlo0 _
  have hY1 : 1 ≤ Y5 W := Real.one_le_rpow hlo1 (by norm_num)
  have hWlo : (Wy W).lo = lo ^ (0.6 : ℝ) := by
    change lo / lo ^ (0.4 : ℝ) = _
    rw [div_eq_iff (by positivity), ← Real.rpow_add hlo0]; norm_num
  have hWlog : Real.log (Wy W).lo = Lo - ell W := by
    rw [hWlo, Real.log_rpow hlo0, hell]; ring
  have hWhi : Real.log (Wy W).hi = Real.log W.hi - ell W := by
    rw [← hYlog]; exact Real.log_div hhi0.ne' hY0.ne'
  have hFn := hN1 lo ((le_max_left _ _).trans hW.le_lo)
  have hFy := hN1 (Wy W).lo (by rw [hWlo]; exact h4)
  have hWlo1 : 1 ≤ (Wy W).lo := by rw [hWlo]; exact Real.one_le_rpow hlo1 (by norm_num)
  have hup : ∀ l : ℝ, 1 ≤ l → l ^ (-(0.4 : ℝ)) ≤ 1 := fun l h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hm0 : 0 < ms S := lt_of_lt_of_le (by positivity) hS.mass
  have hQ0 : 0 ≤ Qs lo := Real.rpow_nonneg hlo0.le _
  set δ := 4 * lo ^ (-(0.01 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : Real.exp (-(Lo - ell W + 3)) ≤ lo ^ (-(0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hlo0]
    refine Real.exp_le_exp.mpr ?_
    rw [← hLo, hell]; linarith
  have hab : Lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 - 2 * Lt W τ := by linarith
  -- the core estimate
  have key := L36_core (S := S) (φn := Fb (Qs lo)) (φy := Fb (Qs (Wy W).lo)) (a := Lo - ell W + 3)
    (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ) (α := Lo + 3) (β := Real.log W.hi - 3) (ℓ := ell W)
    (t := Lt W τ) (δ := δ) (ςn := ςn) (ςy := ςy) (Λ := Λ) (Kn := 4 * Qs lo) (Ky := 4 * Qs (Wy W).lo)
    (R := R) (by rw [hell]; linarith) (by rw [hell]; positivity) (by ring) (by ring) (by linarith)
    (by linarith)
    (by
      intro s hs
      obtain ⟨-, -, hs1, hs2, -⟩ := hS.mem s hs
      have hs0 : (0 : ℝ) < s := by linarith
      refine ⟨by exact_mod_cast hY1.trans hs1, ?_, ?_⟩
      · rw [← hYlog]; exact Real.log_le_log hY0 hs1
      · have := Real.log_le_log hs0 hs2
        rw [Real.log_rpow hY0, hYlog] at this
        have : Lt W τ = τ * ell W := rfl
        linarith)
    (by
      set β := Real.log W.hi - 3
      have hβ : 1 ≤ β := by simp only [β]; linarith
      have e1 : Real.exp (β - Lt W τ) ≤ Real.exp (β - 1) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp β = Real.exp (β - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have e3 : 1 ≤ Real.exp (β - 1) := Real.one_le_exp (by linarith)
      have e4 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith)
    (by positivity)
    (fun x hx => ⟨(hFn x (by linarith)).1, by linarith [(hFn x (by linarith)).2.1, hup lo hlo1]⟩)
    (fun x x' hx hx' => (hFn x (by linarith)).2.2 x' (by linarith))
    (fun x hx => ⟨(hFy x (by linarith)).1, by
      linarith [(hFy x (by linarith)).2.1, hup _ hWlo1]⟩)
    (fun x x' hx hx' => (hFy x (by linarith)).2.2 x' (by linarith))
    (by
      calc 4 * Qs lo * Real.exp (-(Lo - ell W + 3)) ≤ 4 * Qs lo * lo ^ (-(0.6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 4 * (lo ^ (0.59 : ℝ) * lo ^ (-(0.6 : ℝ))) := by unfold Qs; ring
        _ = δ := by rw [← Real.rpow_add hlo0, hδ]; norm_num)
    (by
      have : lo ^ (-(0.6 : ℝ)) ≤ lo ^ (-(0.01 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      rw [hδ]; linarith [Real.rpow_nonneg hlo0.le (-(0.01 : ℝ))])
    hςn hςy (by linarith) (by linarith) hVn
    (by
      refine le_trans ?_ hVy
      unfold L2err
      rw [hWlog, hWhi]
      have hcd : Lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 := by linarith
      refine intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
        (Filter.Eventually.of_forall fun x => by positivity) (ii_F_sub hcd ?_).2
      exact continuousOn_of_lip (C := 4 * Qs (Wy W).lo) fun x hx y hy =>
        (hFy x (by linarith [hx.1])).2.2 y (by linarith [hy.1]))
    hR0.le
    (by
      intro n hn1 hn
      rw [hRdef]
      refine L14_pointwise (Y5 W ^ (1 / 100 : ℝ)) ?_ S (fun s hs => (hS.mem s hs).2.2.2.2) 252 n hn1 ?_
      · unfold Y5; rw [← Real.rpow_mul hlo0.le]; norm_num at h3 ⊢; exact h3
      · refine hn.trans ?_
        unfold Y5
        rw [← Real.rpow_mul hlo0.le, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le, Real.rpow_def_of_pos hlo0]
        refine Real.exp_le_exp.mpr ?_
        rw [← hLo]
        have : 8 * η * Lo ≤ 0.008 * Lo := mul_le_mul_of_nonneg_right (by linarith) hLo0.le
        push_cast
        linarith)
  -- the middle term
  have hΛ0 : 0 < Λ := by linarith
  have hbc0 : ∀ n, 0 ≤ badCount S n := fun n => sum_nonneg fun _ _ => ind_nonneg _
  have hBS : ∑ n ∈ Ico ⌈Real.exp (Lo + 3)⌉₊ ⌊Real.exp (Real.log W.hi - 3)⌋₊, badCount S n / n ≤
      q * ms S * Λ := by
    have hE : W.E (badCount S) ≤ q * ms S := (div_le_iff₀ hm0).mp hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hE hΛ0.le)
    rw [← Win.sum_eq_E_mul hΛ0]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => div_nonneg (hbc0 n) n.cast_nonneg
    obtain ⟨ha, hb⟩ := mem_Ico.mp hn
    rw [Win.mem_pts hlo0.le hhi0.le]
    constructor
    · refine lt_of_lt_of_le ?_ (Nat.ceil_le.mp ha)
      rw [← hlo, ← Real.log_lt_iff_lt_exp hlo0]; linarith
    · refine ((Nat.le_floor_iff (Real.exp_pos _).le).mp hb.le).trans ?_
      rw [← Real.le_log_iff_exp_le hhi0]; linarith
  have hq0 : 0 ≤ q := le_trans (div_nonneg (Win.E_nonneg hΛ0.le fun n _ => hbc0 n) hm0.le) hq
  -- conclusion
  have hdq : ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s) =
      (∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x|) / Xlen W τ := by
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    unfold dq
    rw [mul_div_assoc]
  rw [hdq]
  set T := ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x| with hT
  have hX0 : 0 < Xlen W τ := by linarith
  set u := Real.sqrt ςn with hu
  set v := Real.sqrt ςy with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hmass : 1 ≤ ms S / (cS * τ) := (one_le_div (by positivity)).mpr hS.mass
  have hT1 : T ≤ ms S * Λ * (v + 3 * δ + q + 2 * R * (u + δ) / (cS * τ)) := by
    have : R * (2 * (u * Λ + δ * Λ)) ≤ R * (2 * (u * Λ + δ * Λ)) * (ms S / (cS * τ)) :=
      le_mul_of_one_le_right (by positivity) hmass
    have e1 : R * (2 * (u * Λ + δ * Λ)) * (ms S / (cS * τ)) =
      ms S * Λ * (2 * R * (u + δ) / (cS * τ)) := by ring
    linarith [key.trans (add_le_add_right hBS _)]
  have hδe : M * δ ≤ e := by
    have : lo ^ (-(0.01 : ℝ)) = 1 / lo ^ (0.01 : ℝ) := by rw [Real.rpow_neg hlo0.le, one_div]
    rw [hδ, this]
    rw [div_le_iff₀ he] at h2
    have hp : 0 < lo ^ (0.01 : ℝ) := by positivity
    rw [show M * (4 * (1 / lo ^ (0.01 : ℝ))) = 4 * M / lo ^ (0.01 : ℝ) by ring, div_le_iff₀ hp]
    linarith
  set V := v + 3 * δ + q + 2 * R * (u + δ) / (cS * τ) with hV
  have hV0 : 0 ≤ V := by positivity
  have hfin : T / Xlen W τ / ms S ≤ 2 * V := by
    rw [div_div, div_le_iff₀ (by positivity)]
    refine hT1.trans ?_
    have : ms S * V * Λ ≤ ms S * V * (2 * Xlen W τ) := mul_le_mul_of_nonneg_left hX2 (by positivity)
    linarith
  refine hfin.trans ?_
  have e1 : 2 * V = 2 * v + 2 * q + 4 * R / cS * (u / τ) + M * δ := by
    rw [hV, hM]; field_simp; ring
  have hk : 0 ≤ 4 * R / cS := by positivity
  have hut : 0 ≤ u / τ := by positivity
  rw [e1]
  nlinarith [mul_nonneg hk hq0, mul_nonneg hk hv0]

end E424
