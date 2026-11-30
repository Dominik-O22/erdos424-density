module

public import E424.LowBand.L37
public import E424.LowBand.L38Aux
public import E424.RoughElements.L12

@[expose] public section

/-!
# Section 9 of the outline: L38

`U = Uset W τ v` is compact and has volume at least `c1 · Lt`.

Proof. Split `S` by `dq(log s) ≤ √v` (good) or not (bad). Markov gives `ms(good) ≥ ms/2`.
Let `λ = √v / (8 Q)` with `Q = Qs (Wy W).lo`. Cut the log-range `[ell, ell + Lt]` into cells
`[ell + kλ, ell + (k+1)λ)`. For good `s` in cell `k`, the cell lies in `U` (Lipschitz bound of L37).
Each cell carries `s`-mass `≤ 400 C λ / log Y` by `L12_short`, so `#cells · λ` is large.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 38**, `U` is compact and thick. `c1` depends on `cS` only. -/
theorem L38 (cS : ℝ) (hc : 0 < cS) : ∃ c1 > 0, ∀ η τ v : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < τ →
    τ ≤ 1 / 100 → τ ≤ η / 4 → 0 < v → v ≤ 1 / 4 → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (Y5 W) ρ S →
    (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤ v →
      IsCompact (Uset W τ v) ∧ c1 * Lt W τ ≤ (volume (Uset W τ v)).toReal := by
  obtain ⟨C, hC, hS12⟩ := L12_short
  refine ⟨cS / (800 * C), by positivity, fun η τ v hη hη1 hτ hτ1 hτη hv0 hv1 => ?_⟩
  obtain ⟨N1, hN1⟩ := L37 η τ hη hη1 hτ hτη
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hsv2 : Real.sqrt v ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  -- `Y = lo^(2/5)` is large: `Y ≥ 2^100` and `Y^0.105 ≥ 16/√v`
  have hev : ∀ᶠ Y in Filter.atTop, (2 : ℝ) ^ 100 ≤ Y ∧ 16 / Real.sqrt v ≤ Y ^ (0.105 : ℝ) :=
    (Filter.eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.105)).eventually_ge_atTop _)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually hev)
  refine ⟨max (max N1 N2) (Real.exp (8 / η)), fun W hW ρ S hρ hM hmean => ?_⟩
  have hle := hW.le_lo
  have h1 : N1 ≤ W.lo := le_trans ((le_max_left N1 N2).trans (le_max_left _ _)) hle
  have h2 : N2 ≤ W.lo := le_trans ((le_max_right N1 N2).trans (le_max_left _ _)) hle
  have h3 : Real.exp (8 / η) ≤ W.lo := le_trans (le_max_right _ _) hle
  have hlo0 : 0 < W.lo := by linarith [hW.three_le]
  have hhi0 : 0 < W.hi := by linarith [hW.lo_lt]
  have hlog : 8 / η ≤ Real.log W.lo := (Real.le_log_iff_exp_le hlo0).2 h3
  obtain ⟨hY1, hY2⟩ := hN2 W.lo h2
  -- `Y = Y5 W` and its basic facts
  set Y := Y5 W with hYdef
  replace hY1 : (2 : ℝ) ^ 100 ≤ Y := hY1
  replace hY2 : 16 / Real.sqrt v ≤ Y ^ (0.105 : ℝ) := hY2
  have hYpos : 0 < Y := by linarith [show (0 : ℝ) < 2 ^ 100 by norm_num]
  have hY1' : 1 < Y := by linarith [show (1 : ℝ) < 2 ^ 100 by norm_num]
  have hlogY : Real.log Y = ell W := by
    rw [hYdef]; unfold Y5 ell; exact Real.log_rpow hlo0 _
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY1'
  set Q := Qs (Wy W).lo with hQdef
  have hQ' : Q = Y ^ (0.885 : ℝ) := Qs_Wy hlo0
  have hQ1 : 1 ≤ Q := by
    rw [hQ']; exact Real.one_le_rpow hY1'.le (by norm_num)
  set lam := Real.sqrt v / (8 * Q) with hlamdef
  have hlam0 : 0 < lam := div_pos hsv (by linarith)
  have hlam16 : lam ≤ 1 / 16 := by
    rw [hlamdef, div_le_iff₀ (by linarith)]
    linarith
  -- `Y^(1/100) · 8Q ≤ Y √v`, which is `8 ≤ Y^0.105 √v`
  have hkey : Y ^ (1 / 100 : ℝ) * (8 * Q) ≤ Y * Real.sqrt v := by
    have e1 : Y ^ (1 / 100 : ℝ) * Y ^ (0.885 : ℝ) = Y ^ (0.895 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have e2 : Y = Y ^ (0.895 : ℝ) * Y ^ (0.105 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have hpos : 0 < Y ^ (0.895 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have h16 : 16 ≤ Y ^ (0.105 : ℝ) * Real.sqrt v := by
      rw [div_le_iff₀ hsv] at hY2
      linarith
    have hmul := mul_le_mul_of_nonneg_left h16 hpos.le
    have hexp : Y ^ (1 / 100 : ℝ) * (8 * Q) = 8 * (Y ^ (1 / 100 : ℝ) * Y ^ (0.885 : ℝ)) := by
      rw [hQ']; ring
    rw [hexp, e1]
    nth_rewrite 2 [e2]
    nlinarith
  have hzlam : Y ^ (1 / 100 : ℝ) ≤ Y * lam := by
    have : Y * lam = Y * Real.sqrt v / (8 * Q) := by rw [hlamdef]; ring
    rw [this, le_div_iff₀ (by linarith)]
    linarith
  have hz_lt : Y ^ (1 / 100 : ℝ) < Y := by
    have := mul_le_mul_of_nonneg_left hlam16 hYpos.le
    linarith
  have hz2 : 2 ≤ Y ^ (1 / 100 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Y ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hY1 (by norm_num)
  have hlogz : Real.log (Y ^ (1 / 100 : ℝ)) = 1 / 100 * Real.log Y :=
    Real.log_rpow hYpos _
  -- `S` is a family at `z = Y^(1/100)`
  have hfam : ∀ S : Finset ℕ, MacroFam cS τ Y ρ S → IsFam (Y ^ (1 / 100 : ℝ)) S := by
    intro S hS s hs
    obtain ⟨-, -, hYs, hsY, hR⟩ := hS.mem s hs
    refine ⟨lt_of_lt_of_le hz_lt hYs, ?_, hR⟩
    have hz200 : (Y ^ (1 / 100 : ℝ)) ^ (200 : ℕ) = Y ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
    rw [hz200]
    exact le_trans hsY (Real.rpow_le_rpow_of_exponent_le hY1'.le (by linarith))
  have hX := Xlen_nonneg hW hη hτη hlog
  have hdq0 := dq_nonneg hX hlo0 hhi0
  have hmpos : 0 < ms S := lt_of_lt_of_le (mul_pos hc hτ) hM.mass
  have hsum : ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) ≤ v * ms S :=
    (div_le_iff₀ hmpos).1 hmean
  have hYe : Y = Real.exp (ell W) := by rw [← hlogY, Real.exp_log hYpos]
  -- Markov: the good `s` carry at least half of the mass
  set G := S.filter (fun s : ℕ => dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v) with hG
  have hbad : Real.sqrt v * ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
      1 / (s : ℝ) ≤ v * ms S := by
    calc Real.sqrt v * ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ)
        = ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
            Real.sqrt v * (1 / (s : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
            1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have h := (Finset.mem_filter.1 hs).2
          push_neg at h
          have h1 : 0 ≤ 1 / (s : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h.le h1]
      _ ≤ ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun s _ _ => mul_nonneg (by positivity) (hdq0 _))
      _ ≤ v * ms S := hsum
  have hsplit : ms S = ms G +
      ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ) := by
    unfold ms
    rw [hG, Finset.sum_filter_add_sum_filter_not]
  have hvv : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv0.le).symm
  have hbad' : ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ)
      ≤ Real.sqrt v * ms S := by
    refine le_of_mul_le_mul_left ?_ hsv
    calc _ ≤ v * ms S := hbad
      _ = Real.sqrt v * (Real.sqrt v * ms S) := by linear_combination (ms S) * hvv
  have hGhalf : ms S / 2 ≤ ms G := by
    nlinarith [mul_nonneg (sub_nonneg.2 hsv2) hmpos.le]
  -- the cells
  have hu : ∀ s ∈ S, ell W ≤ Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ ell W + Lt W τ := by
    intro s hs
    obtain ⟨-, -, hYs, hsY, -⟩ := hM.mem s hs
    have hs0 : 0 < (s : ℝ) := lt_of_lt_of_le hYpos hYs
    refine ⟨?_, ?_⟩
    · rw [← hlogY]; exact Real.log_le_log hYpos hYs
    · have := Real.log_le_log hs0 hsY
      rw [Real.log_rpow hYpos, hlogY] at this
      unfold Lt
      exact this.trans_eq (by ring)
  have hκ : ∀ s ∈ S, ∀ k : ℕ, ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k →
      (k : ℝ) * lam ≤ Real.log (s : ℝ) - ell W ∧ Real.log (s : ℝ) - ell W < (k + 1) * lam := by
    intro s hs k hk
    have h0 : 0 ≤ (Real.log (s : ℝ) - ell W) / lam :=
      div_nonneg (by linarith [(hu s hs).1]) hlam0.le
    obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff h0).1 hk
    rw [le_div_iff₀ hlam0] at h1
    rw [div_lt_iff₀ hlam0] at h2
    exact ⟨h1, h2⟩
  have hcellmass : ∀ k : ℕ, ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ)
      ≤ 400 * C * lam / Real.log Y := by
    intro k
    obtain ⟨e1, e2, e3⟩ := exp_facts hlam0.le (by linarith)
    obtain ⟨l, hl⟩ : ∃ l, l = Real.exp (2 * lam) - 1 := ⟨_, rfl⟩
    rw [← hl] at e1 e2
    obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (ell W + k * lam - lam) := ⟨_, rfl⟩
    have hx0 : 0 < x := hx ▸ Real.exp_pos _
    have hxY : Y / 2 ≤ x := by
      have h1 : x = Y * Real.exp (k * lam - lam) := by
        rw [hx, hYe, ← Real.exp_add]; congr 1; ring
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (k * lam - lam) := by
        refine le_trans e3 (Real.exp_le_exp.2 ?_)
        have : 0 ≤ (k : ℝ) * lam := by positivity
        linarith
      rw [h1]; nlinarith
    have hzl : Y ^ (1 / 100 : ℝ) ≤ x * l := by
      have : Y / 2 * (2 * lam) ≤ x * l :=
        mul_le_mul hxY (by linarith) (by positivity) hx0.le
      nlinarith
    have hmain := hS12 (Y ^ (1 / 100 : ℝ)) hz2 S (hfam S hM) x l hx0 hzl
    have hsub : (G.filter fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k) ⊆
        S.filter fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l) := by
      intro s hs
      obtain ⟨hsG, hsk⟩ := Finset.mem_filter.1 hs
      have hsS := (Finset.mem_filter.1 hsG).1
      obtain ⟨h1, h2⟩ := hκ s hsS k hsk
      have hs0 : 0 < (s : ℝ) := by
        obtain ⟨-, -, hYs, -⟩ := hM.mem s hsS
        exact lt_of_lt_of_le hYpos hYs
      refine Finset.mem_filter.2 ⟨hsS, ?_, ?_⟩
      · rw [hx, ← Real.exp_log hs0]
        exact Real.exp_lt_exp.2 (by linarith)
      · have : x * (1 + l) = Real.exp (ell W + (k + 1) * lam) := by
          rw [hx, hl, add_sub_cancel, ← Real.exp_add]; congr 1; ring
        rw [this, ← Real.exp_log hs0]
        exact Real.exp_le_exp.2 (by linarith)
    calc ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ)
        ≤ ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
      _ ≤ C * l / Real.log (Y ^ (1 / 100 : ℝ)) := hmain
      _ ≤ 400 * C * lam / Real.log Y := by
          rw [hlogz, div_le_div_iff₀ (by positivity) hlogY0]
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC.le) hlogY0.le]
  -- Lipschitz bound on `U`'s ambient interval
  have hL37 : ∀ u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      ∀ u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      |dq W τ u - dq W τ u'| ≤ 8 * Q * |u - u'| := hN1 W (hW.mono ((le_max_left _ _).trans (le_max_left _ _)))
  have hUeq : Uset W τ v = Set.Icc (ell W - 1) (ell W + Lt W τ + 1) ∩
      dq W τ ⁻¹' Set.Iic (2 * Real.sqrt v) := rfl
  have hcont : ContinuousOn (dq W τ) (Set.Icc (ell W - 1) (ell W + Lt W τ + 1)) := by
    have hlip : LipschitzOnWith (8 * Q).toNNReal (dq W τ)
        (Set.Icc (ell W - 1) (ell W + Lt W τ + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu' u' hu'' => ?_
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
      exact hL37 u hu' u' hu''
    exact hlip.continuousOn
  have hclosed : IsClosed (Uset W τ v) := by
    rw [hUeq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact (Uset W τ v) :=
    isCompact_Icc.of_isClosed_subset hclosed (fun u hu => hu.1)
  refine ⟨hcompact, ?_⟩
  -- the occupied cells
  set H := G.image (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊) with hH
  have hsubU : ∀ k ∈ H, Set.Ico (ell W + k * lam) (ell W + (k + 1) * lam) ⊆ Uset W τ v := by
    intro k hk u' hu'
    obtain ⟨s, hsG, hsk⟩ := Finset.mem_image.1 hk
    have hsS := (Finset.mem_filter.1 hsG).1
    have hgood := (Finset.mem_filter.1 hsG).2
    obtain ⟨h1, h2⟩ := hκ s hsS k hsk
    obtain ⟨hu1, hu2⟩ := hu s hsS
    have hk0 : 0 ≤ (k : ℝ) * lam := by positivity
    have hmem : Real.log (s : ℝ) ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) :=
      ⟨by linarith, by linarith [hlam16]⟩
    have hmem' : u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) :=
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    refine ⟨hmem', ?_⟩
    have hdist : |Real.log (s : ℝ) - u'| ≤ lam := by
      rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
    have hlip := hL37 _ hmem' _ hmem
    have hQlam : 8 * Q * lam = Real.sqrt v := by rw [hlamdef]; field_simp
    have h8 : 8 * Q * |u' - Real.log (s : ℝ)| ≤ Real.sqrt v := by
      rw [abs_sub_comm, ← hQlam]
      exact mul_le_mul_of_nonneg_left hdist (by linarith)
    have := (abs_le.1 hlip).2
    show dq W τ u' ≤ 2 * Real.sqrt v
    linarith
  have hvol := card_mul_le_volume hcompact hlam0 hsubU
  -- counting
  have hfib : ∑ k ∈ H, ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ) = ms G := by
    unfold ms
    exact Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem _ hs) _
  have hGle : ms G ≤ H.card * (400 * C * lam / Real.log Y) := by
    rw [← hfib]
    calc _ ≤ ∑ k ∈ H, 400 * C * lam / Real.log Y := Finset.sum_le_sum fun k _ => hcellmass k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmass := hM.mass
  have hkey2 : cS * τ * Real.log Y ≤ 800 * C * (H.card * lam) := by
    have h := le_trans (by linarith : cS * τ / 2 ≤ ms G) hGle
    rw [mul_div_assoc', le_div_iff₀ hlogY0] at h
    nlinarith
  have hLt : Lt W τ = τ * Real.log Y := by rw [hlogY]; rfl
  calc cS / (800 * C) * Lt W τ ≤ H.card * lam := by
        rw [hLt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ _ := hvol

end E424
