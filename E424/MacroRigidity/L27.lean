module

public import E424.MacroRigidity.L27Aux
public import E424.MacroRigidity.L27Aux2
public import E424.MacroRigidity.L27Aux3

@[expose] public section

/-!
# Section 6: Lemma 27, macroscopic rigidity

Proof (section 6 of the outline). Helper statements live in
`MacroRigidity/L27Aux*.lean`.
-/

set_option linter.style.header false
open Finset Filter

namespace E424

set_option maxHeartbeats 2000000 in
/-- **Lemma 27**, macroscopic rigidity. `N0` depends on `η, cS, τ, e` only, not on `β, ε, ε', Nε`. -/
theorem L27 (η cS τ e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 100) (he : 0 < e) : ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (W.lo ^ κ) ρ S →
      W.E (badCount S) / ms S ≤ ε + ε' + e ∧
      β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E F := by
  -- Constants. `C` is Lemma 15's absolute constant (through `F_rc_ge`), `B = 2^335` bounds `rc S`
  -- (Lemma 14, `k = 335`), `e0` is the Proposition D tolerance, `q` the budget of each small term.
  obtain ⟨C, hCpos, hRC⟩ := F_rc_ge
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 ^ 335 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min cS 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min hc one_pos
  have hac : a ≤ cS := by rw [ha]; exact min_le_left _ _
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_right _ _
  obtain ⟨e0, he0def⟩ : ∃ e0 : ℝ, e0 = e * a * τ / (100 * (B + 1) * (C + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e0 := by rw [he0def]; positivity
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = a * τ * e / 10 := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; positivity
  obtain ⟨N1, hP⟩ := PropD η hη 1 e0 he0
  obtain ⟨Nmm, hmm⟩ := mu_mul_le η hη
  obtain ⟨Nc3, hc3⟩ := const_le_exp 3
  have hev : ∀ᶠ lo : ℝ in atTop, (max N1 3) ^ 2 ≤ lo ∧ Nmm ≤ lo ∧ Nc3 ≤ lo ∧ 1 / η ≤ Real.log lo ∧
      Real.log lo ^ (-(1 / 3 : ℝ)) ≤ e0 ∧ 2 ≤ lo ^ (0.001 : ℝ) ∧ 3 ≤ lo ^ (0.003 : ℝ) ∧
      (C / q) ^ 2 + 1 ≤ Real.log lo ∧ C * B / (η * q) ≤ lo ∧ C / (η * q) ≤ lo ^ (0.06 : ℝ) ∧
      8 / e ≤ lo ^ (0.49 : ℝ) := by
    have hlog := Real.tendsto_log_atTop
    have h5 : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ (-(1 / 3 : ℝ)) ≤ e0 :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlog).eventually (ge_mem_nhds he0)
    filter_upwards [eventually_ge_atTop ((max N1 3) ^ 2), eventually_ge_atTop Nmm,
      eventually_ge_atTop Nc3, hlog.eventually_ge_atTop (1 / η), h5,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.003)).eventually_ge_atTop 3,
      hlog.eventually_ge_atTop ((C / q) ^ 2 + 1), eventually_ge_atTop (C * B / (η * q)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).eventually_ge_atTop (C / (η * q)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.49)).eventually_ge_atTop (8 / e)]
      with lo h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hev
  refine ⟨max N' (max N1 Nmm), fun β ε ε' Nε hε hε' hExt W hW hlen hE κ hκ1 hκ2 hN ρ S hρ hS => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hN' W.lo (le_trans (le_max_left _ _) hW.le_lo)
  have hW1 : W.Adm η N1 := hW.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWmm : W.Adm η Nmm := hW.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo3 := hW.three_le
  have hlo0 : 0 < W.lo := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith
  have hl1 := hW.one_lt_log
  have hL0 := hW.len_pos hη
  have hlenl : η * Real.log W.lo ≤ W.len := hW.le_len
  have hhi : W.lo ≤ W.hi := hW.lo_lt.le
  have hhi0 : 0 < W.hi := hW.hi_pos
  have hlen1 : 1 ≤ W.len := by
    have : 1 ≤ η * Real.log W.lo := by rw [div_le_iff₀ hη] at f4; linarith
    linarith
  have hmem := hS.mem
  have hY1 : 1 ≤ W.lo ^ κ := Real.one_le_rpow hlo1 (by linarith)
  have hY0 : 0 < W.lo ^ κ := by linarith
  have hθ : κ * (1 + τ) ≤ 0.47 := by nlinarith [mul_nonneg (sub_nonneg.2 hκ2) hτ.le]
  -- every `s ∈ S` lies in `[1, lo^0.47]`
  have hs_sup' : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (κ * (1 + τ)) := fun s hs => by
    refine ((hmem s hs).2.2.2.1).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hlo0.le]
  have hs_sup : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.47 : ℝ) := fun s hs =>
    (hs_sup' s hs).trans (Real.rpow_le_rpow_of_exponent_le hlo1 hθ)
  have hs_ge : ∀ s ∈ S, W.lo ^ κ ≤ s := fun s hs => (hmem s hs).2.2.1
  have hs_one : ∀ s ∈ S, 1 ≤ s := fun s hs => by
    have := hs_ge s hs
    have : (1 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hs_pos : ∀ s ∈ S, (0 : ℝ) < s := fun s hs => by
    have := hs_one s hs; exact_mod_cast this
  have hN2 : max N1 3 ≤ W.lo ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc max N1 3 = Real.sqrt ((max N1 3) ^ 2) :=
          (Real.sqrt_sq (le_trans (by norm_num) (le_max_right _ _))).symm
      _ ≤ _ := Real.sqrt_le_sqrt f1
  have hlos : ∀ s ∈ S, W.lo ^ (1 / 2 : ℝ) ≤ W.lo / s := fun s hs => by
    calc W.lo ^ (1 / 2 : ℝ) ≤ W.lo ^ (1 - (0.47 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      _ = W.lo / W.lo ^ (0.47 : ℝ) := by rw [Real.rpow_sub hlo0, Real.rpow_one]
      _ ≤ W.lo / s := div_le_div_of_nonneg_left hlo0.le (hs_pos s hs) (hs_sup s hs)
  have hlos' : ∀ s ∈ S, W.lo ^ (1 - κ * (1 + τ)) ≤ W.lo / s := fun s hs => by
    calc W.lo ^ (1 - κ * (1 + τ)) = W.lo / W.lo ^ (κ * (1 + τ)) := by
          rw [Real.rpow_sub hlo0, Real.rpow_one]
      _ ≤ W.lo / s := div_le_div_of_nonneg_left hlo0.le (hs_pos s hs) (hs_sup' s hs)
  have hAdm : ∀ s ∈ S, ∀ N' : ℝ, N' ≤ W.lo / s → (W.div s).Adm η N' := fun s hs N' hN' =>
    Win.Adm.div hη.le hW (t := 4) hlen (by exact_mod_cast hs_one s hs)
      ((le_max_right _ _).trans (hN2.trans (hlos s hs))) hN' (by
        have h1 : Real.log (W.lo ^ (1 / 2 : ℝ)) ≤ Real.log (W.lo / s) :=
          Real.log_le_log (by positivity) (hlos s hs)
        rw [Real.log_rpow hlo0] at h1
        linarith)
  have hext : ∀ s ∈ S, (W.div s).E F ≤ β + ε := fun s hs =>
    hExt _ (hAdm s hs Nε (hN.trans (hlos' s hs)))
  have hG3 : ∀ s ∈ S, (W.div s).mu G3 ≤ e0 := fun s hs =>
    (hP _ (hAdm s hs N1 (((le_max_left _ _).trans hN2).trans (hlos s hs)))).1.2.2.2.2.2
  have hPW := hP W hW1
  -- the bound `rc S ≤ B` on `[1, hi + H]`
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊Real.log W.lo⌋₊ := ⟨_, rfl⟩
  have hHl : (H : ℝ) ≤ Real.log W.lo := by rw [hHdef]; exact Nat.floor_le (by linarith)
  have hH1 : 1 ≤ H := by rw [hHdef]; exact Nat.le_floor (by simpa using hl1.le)
  have hlogle : Real.log W.lo ≤ W.lo := by linarith [Real.log_le_sub_one_of_pos hlo0]
  have hhi_le : W.hi ≤ W.lo ^ (1.004 : ℝ) := by
    have h1 : W.hi = W.lo * Real.exp W.len := by
      rw [Win.len, Real.exp_log (div_pos hhi0 hlo0)]; field_simp
    have h2 : Real.exp W.len ≤ W.lo ^ (0.004 : ℝ) := by
      rw [Real.rpow_def_of_pos hlo0]
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_nonneg (sub_nonneg.2 hη1) (by linarith : 0 ≤ Real.log W.lo)]
    calc W.hi = W.lo * Real.exp W.len := h1
      _ ≤ W.lo * W.lo ^ (0.004 : ℝ) := by gcongr
      _ = W.lo ^ (1.004 : ℝ) := by
        rw [← Real.rpow_one_add' hlo0.le (by norm_num)]; norm_num
  have hz : W.lo ^ (κ / 100) = (W.lo ^ κ) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; ring_nf
  have hz3 : 3 ≤ (W.lo ^ κ) ^ (1 / 100 : ℝ) := by
    rw [← hz]
    exact f7.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith))
  have hrcB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rc S n ≤ B := fun n hn hnh => by
    have hnz : (n : ℝ) ≤ ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 335 := by
      rw [← hz, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]
      refine hnh.trans ?_
      calc W.hi + H ≤ 2 * W.hi := by linarith
        _ ≤ W.lo ^ (0.001 : ℝ) * W.lo ^ (1.004 : ℝ) := by
          calc 2 * W.hi ≤ W.lo ^ (0.001 : ℝ) * W.hi := mul_le_mul_of_nonneg_right f6 hhi0.le
            _ ≤ _ := mul_le_mul_of_nonneg_left hhi_le (Real.rpow_nonneg hlo0.le _)
        _ = W.lo ^ (1.005 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlo1 (by push_cast; linarith)
    rw [hBdef]
    exact L14_pointwise _ (by linarith) S (fun s hs => (hmem s hs).2.2.2.2) 335 n hn hnz
  clear hBdef
  -- Step 1: the bad set. `E_W Bad⁺ ≤ 6 B e0 + m e0`.
  have hmsmem : ∀ s ∈ S, s ∈ A ∧ s % 9 ≠ 0 := fun s hs =>
    ⟨(hmem s hs).1, by have := (hmem s hs).2.1; omega⟩
  have hBad : W.E (fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s))) ≤ 6 * B * e0 + ms S * e0 := by
    have h3 : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * (e0 + e0) := by
      have := hmm W hWmm 3 (by norm_num) (by exact_mod_cast hc3 W.lo f3) (Es 3)
      refine this.trans ?_
      have h1 : W.mu (Es 3) ≤ e0 := hPW.1.2.1
      have h2 : W.edge ≤ e0 := f5
      push_cast; linarith
    have hmono1 := Win.E_mono (W := W) hL0.le
      (g := fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)))
      (g' := fun n => rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      fun n hn => badPlus_le S hmsmem n (one_le_of_mem_pts hW hn)
    have hmono2 := Win.E_mono (W := W) hL0.le
      (g := fun n => rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      (g' := fun n => B * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      fun n hn => by
        have hn1 := one_le_of_mem_pts hW hn
        have hnh : (n : ℝ) ≤ W.hi := ((Win.mem_pts hlo0.le hhi0.le).mp hn).2
        have := hrcB n hn1 (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
        linarith [mul_le_mul_of_nonneg_right this (ind_nonneg (3 * n ∈ Es 3))]
    rw [Win.E_add, Win.E_add, Win.E_const_mul, E_family_eq W hlo0 hhi S hs_one (fun x => ind (x ∈ G3))] at hmono2
    rw [Win.E_add, E_family_eq W hlo0 hhi S hs_one (fun x => ind (x ∈ G3))] at hmono1
    have hfam : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E (fun x => ind (x ∈ G3)) ≤ ms S * e0 := by
      rw [ms, Finset.sum_mul]
      exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hG3 s hs) (by positivity)
    have := mul_le_mul_of_nonneg_left h3 hB0
    linarith
  -- Step 3: the identity.
  have hid : W.E (badCount S) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F
      - W.E (fun n => F n * rc S n)
      + 2 * W.E (fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s))) := by
    have e1 : badCount S = fun n => (∑ s ∈ S with s ∣ n, F (n / s)) - F n * rc S n
        + 2 * ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) := funext (badCount_eq_id S)
    rw [e1, Win.E_add, Win.E_sub, Win.E_const_mul, E_family_eq W hlo0 hhi S hs_one F]
  -- Step 2: `E_W[F r_S] ≥ m E_W F - error`.
  have hzY : ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 100 = W.lo ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hblocks : IsBlocks 1 S := by
    refine ⟨fun _ => (W.lo ^ κ) ^ (1 / 100 : ℝ), fun _ => S, fun j hj => ⟨le_trans (by norm_num) hz3,
      fun s hs => ⟨?_, ?_, (hmem s hs).2.2.2.2⟩⟩, fun j hj => absurd hj (by omega), by simp⟩
    · have h1 := hs_ge s hs
      rw [← hzY] at h1
      refine lt_of_lt_of_le ?_ h1
      exact lt_self_pow₀ (by linarith) (by norm_num)
    · refine ((hmem s hs).2.2.2.1).trans ?_
      calc (W.lo ^ κ) ^ (1 + τ) ≤ (W.lo ^ κ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
        _ = (((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 100) ^ 2 := by rw [hzY, Real.rpow_two]
        _ = ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 200 := by rw [← pow_mul]
  have hHM : ∀ h : ℕ, 1 ≤ h → h ≤ H → W.D h ≤ e0 := fun h h1 h2 =>
    hPW.2.1 h h1 (by rw [pow_one]; exact (Nat.cast_le.mpr h2).trans hHl)
  have hrc := hRC W S hblocks hlo1 hhi hlen1 H hH1 B hB0 hrcB e0 hHM
  -- Error budget: each small term is at most `q`.
  have hm : cS * τ ≤ ms S := hS.mass
  have hmpos : 0 < ms S := lt_of_lt_of_le (by positivity) hm
  have hHpos : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hsqrtH : C / q ≤ Real.sqrt H := by
    have : Real.log W.lo < H + 1 := by rw [hHdef]; exact Nat.lt_floor_add_one _
    calc C / q = Real.sqrt ((C / q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have t1 : C * (1 / Real.sqrt H) ≤ q := by
    calc C * (1 / Real.sqrt H) = C / Real.sqrt H := by ring
      _ ≤ C / (C / q) := div_le_div_of_nonneg_left hCpos.le (by positivity) hsqrtH
      _ = q := by field_simp
  have hHη : H * η ≤ W.len :=
    calc (H : ℝ) * η ≤ Real.log W.lo * η := mul_le_mul_of_nonneg_right hHl hη.le
      _ = η * Real.log W.lo := mul_comm _ _
      _ ≤ W.len := hlenl
  have t2 : C * (B * H / (W.lo * W.len)) ≤ q := by
    have h1 : B * H / (W.lo * W.len) ≤ B / (η * W.lo) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc B * H * (η * W.lo) = B * W.lo * (H * η) := by ring
        _ ≤ B * W.lo * W.len := mul_le_mul_of_nonneg_left hHη (by positivity)
        _ = B * (W.lo * W.len) := by ring
    have h2 := (div_le_iff₀ (by positivity)).mp f9
    calc C * (B * H / (W.lo * W.len)) ≤ C * (B / (η * W.lo)) := by gcongr
      _ = C * B / (η * W.lo) := by ring
      _ ≤ q := by rw [div_le_iff₀ (by positivity)]; linarith
  have hcard : (S.card : ℝ) ≤ W.lo ^ (0.47 : ℝ) := by
    have h1 : S.card ≤ (Icc 1 ⌊W.lo ^ (0.47 : ℝ)⌋₊).card :=
      card_le_card fun s hs => mem_Icc.mpr ⟨hs_one s hs, Nat.le_floor (hs_sup s hs)⟩
    rw [Nat.card_Icc] at h1
    have h2 : ((⌊W.lo ^ (0.47 : ℝ)⌋₊ : ℕ) : ℝ) ≤ W.lo ^ (0.47 : ℝ) := Nat.floor_le (by positivity)
    have h3 : (S.card : ℝ) ≤ ((⌊W.lo ^ (0.47 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ _)
    exact h3.trans h2
  have hc2 : (S.card : ℝ) ^ 2 ≤ W.lo ^ (0.94 : ℝ) := by
    calc (S.card : ℝ) ^ 2 ≤ (W.lo ^ (0.47 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      _ = W.lo ^ (0.94 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]; norm_num
  have hsqH : Real.sqrt H ≤ Real.log W.lo := by
    refine le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hHpos (by norm_num)⟩) hHl
  have t3 : C * ((S.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) ≤ q := by
    have h1 : W.lo ^ (0.06 : ℝ) * W.lo ^ (0.94 : ℝ) = W.lo := by
      rw [← Real.rpow_add hlo0]; norm_num
    have h2 : C ≤ W.lo ^ (0.06 : ℝ) * (η * q) := by
      have := (div_le_iff₀ (by positivity)).mp f10; linarith
    have key : C * ((S.card : ℝ) ^ 2 * Real.sqrt H) ≤ q * (W.lo * W.len) := by
      calc C * ((S.card : ℝ) ^ 2 * Real.sqrt H) ≤ C * (W.lo ^ (0.94 : ℝ) * Real.log W.lo) := by
            gcongr
        _ ≤ (W.lo ^ (0.06 : ℝ) * (η * q)) * (W.lo ^ (0.94 : ℝ) * Real.log W.lo) := by gcongr
        _ = (W.lo ^ (0.06 : ℝ) * W.lo ^ (0.94 : ℝ)) * (η * q * Real.log W.lo) := by ring
        _ = W.lo * (η * q * Real.log W.lo) := by rw [h1]
        _ = q * W.lo * (η * Real.log W.lo) := by ring
        _ ≤ q * W.lo * W.len := mul_le_mul_of_nonneg_left hlenl (by positivity)
        _ = q * (W.lo * W.len) := by ring
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact key
  have hT := L27_budget (X1 := 1 / Real.sqrt H) (X2 := B * H / (W.lo * W.len))
    (X3 := (S.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) hB0 hCpos he ha0 ha1 hτ hτ1
    ((mul_le_mul_of_nonneg_right hac hτ.le).trans hS.mass) hmpos he0def hqdef t1 t2 t3
  -- `W/s` versus `W/Y`, for `s ∈ S`.
  have hdiff : ∀ s ∈ S, (W.div s).E F ≤ (W.div (W.lo ^ κ)).E F + (2 * τ / η + e / 2) := fun s hs => by
    have hspos := hs_pos s hs
    have hc1 : 1 ≤ (s : ℝ) / W.lo ^ κ := by rw [le_div_iff₀ hY0]; linarith [hs_ge s hs]
    have hlo' : 0 < (W.div (W.lo ^ κ)).lo := div_pos hlo0 hY0
    have hd := E_div_diff (W.div (W.lo ^ κ)) hlo' (div_le_div_of_nonneg_right hhi hY0.le)
      (by rw [Win.len_div hY0.ne']; exact hL0) ((s : ℝ) / W.lo ^ κ) hc1 F F_nonneg F_le_one
    have hW' : (W.div (W.lo ^ κ)).div ((s : ℝ) / W.lo ^ κ) = W.div s := by
      simp only [Win.div]
      congr 1 <;> field_simp
    rw [hW', Win.len_div hY0.ne'] at hd
    have hd1 := (le_abs_self _).trans hd
    have hlogY : Real.log (W.lo ^ κ) = κ * Real.log W.lo := Real.log_rpow hlo0 κ
    have hlogc : Real.log ((s : ℝ) / W.lo ^ κ) ≤ τ * Real.log W.lo := by
      rw [Real.log_div hspos.ne' hY0.ne', hlogY]
      have h1 : Real.log (s : ℝ) ≤ κ * (1 + τ) * Real.log W.lo := by
        rw [← Real.log_rpow hlo0]; exact Real.log_le_log hspos (hs_sup' s hs)
      nlinarith [mul_nonneg hτ.le (by linarith : 0 ≤ Real.log W.lo)]
    have hcle : (s : ℝ) / W.lo ^ κ ≤ W.lo ^ (0.01 : ℝ) := by
      rw [div_le_iff₀ hY0]
      calc (s : ℝ) ≤ W.lo ^ (κ * (1 + τ)) := hs_sup' s hs
        _ = W.lo ^ κ * W.lo ^ (κ * τ) := by rw [← Real.rpow_add hlo0]; ring_nf
        _ ≤ W.lo ^ κ * W.lo ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlo1
              (by nlinarith [mul_nonneg (sub_nonneg.2 hκ2) hτ.le])) (Real.rpow_nonneg hlo0.le _)
        _ = _ := mul_comm _ _
    have hlo'ge : W.lo ^ (0.5 : ℝ) ≤ W.lo / W.lo ^ κ := by
      rw [← Real.rpow_one_sub' hlo0.le (by intro h; linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith)
    have hlo'pos : 0 < W.lo / W.lo ^ κ := div_pos hlo0 hY0
    have hlo'eq : (W.div (W.lo ^ κ)).lo = W.lo / W.lo ^ κ := rfl
    rw [hlo'eq] at hd1
    have hcpos : 0 < (s : ℝ) / W.lo ^ κ := by positivity
    have h1 : 2 * Real.log ((s : ℝ) / W.lo ^ κ) / W.len ≤ 2 * τ / η := by
      rw [div_le_div_iff₀ hL0 hη]
      have := mul_le_mul_of_nonneg_right hlogc hη.le
      have := mul_le_mul_of_nonneg_left hlenl hτ.le
      linarith
    have h2 : 4 * ((s : ℝ) / W.lo ^ κ) / (W.lo / W.lo ^ κ) / W.len ≤ e / 2 := by
      have h3 := L27_small hlo1 he hcle hlo'ge hlo'pos f11
      refine le_trans (div_le_self (by positivity) hlen1) h3
    have : (2 * Real.log ((s : ℝ) / W.lo ^ κ) + 4 * ((s : ℝ) / W.lo ^ κ) / (W.lo / W.lo ^ κ)) / W.len
        ≤ 2 * τ / η + e / 2 := by
      rw [add_div]; linarith
    linarith
  have hbc0 : 0 ≤ W.E (badCount S) :=
    Win.E_nonneg hL0.le fun n _ => Finset.sum_nonneg fun s _ => ind_nonneg _
  have hSig1 : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F ≤ ms S * (β + ε) := by
    rw [ms, Finset.sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hext s hs) (by positivity)
  have hSig2 : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F ≤
      ms S * ((W.div (W.lo ^ κ)).E F + (2 * τ / η + e / 2)) := by
    rw [ms, Finset.sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hdiff s hs) (by positivity)
  exact L27_final hmpos he hE hid hrc hSig1 hSig2 hbc0 (by linarith)

end E424
