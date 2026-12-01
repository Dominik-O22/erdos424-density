module

public import E424.HighBand.L31Aux3
public import E424.RoughElements.L12

@[expose] public section

/-!
# Lemma 31 auxiliaries, part 4: one cell
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Geometry of the cell of `s0 ∈ S`: with `v = ⌊ξ log s0⌋`, `a = e^{v/ξ}` satisfies `z^99 ≤ a ≤ z^200`
and every `s ∈ S` of the same cell lies in `[a, a e^{1/ξ}]`. -/
theorem cell_geom {z xi : ℝ} (hz : 3 ≤ z) (hxi : 1 ≤ xi) {S : Finset ℕ} (hS : IsFam z S)
    (hlow : ∀ s ∈ S, z ^ 100 ≤ s) {s0 : ℕ} (hs0 : s0 ∈ S) :
    ∃ a : ℝ, z ^ 99 ≤ a ∧ a ≤ z ^ 200 ∧ Real.log a = (⌊xi * Real.log s0⌋₊ : ℝ) / xi ∧
      ∀ s ∈ S, ⌊xi * Real.log s⌋₊ = ⌊xi * Real.log s0⌋₊ → a ≤ s ∧ (s : ℝ) ≤ a * Real.exp (1 / xi) := by
  have hxi0 : 0 < xi := by linarith
  set v := ⌊xi * Real.log s0⌋₊ with hv
  set a := Real.exp ((v : ℝ) / xi) with ha
  have hgen : ∀ s ∈ S, ⌊xi * Real.log s⌋₊ = v → a ≤ s ∧ (s : ℝ) < a * Real.exp (1 / xi) := by
    intro s hs hsv
    have hs1 : (1 : ℝ) < s := by linarith [(hS s hs).1]
    have hlog : 0 ≤ Real.log s := (Real.log_pos hs1).le
    have h1 := Nat.floor_le (mul_nonneg hxi0.le hlog)
    have h2 := Nat.lt_floor_add_one (xi * Real.log s)
    rw [hsv] at h1 h2
    have hspos : (0 : ℝ) < s := by linarith
    constructor
    · rw [ha, ← Real.exp_log hspos]
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hxi0]; linarith
    · rw [ha, ← Real.exp_add, ← Real.exp_log hspos]
      apply Real.exp_lt_exp.2
      rw [← add_div, lt_div_iff₀ hxi0]; linarith
  obtain ⟨h0a, h0b⟩ := hgen s0 hs0 hv.symm
  have hs0z := hS s0 hs0
  have hexp : Real.exp (1 / xi) ≤ 3 := by
    have h1 : 1 / xi ≤ 1 := by rw [div_le_one hxi0]; exact hxi
    have := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.2 h1]
  have hapos : 0 < a := Real.exp_pos _
  refine ⟨a, ?_, h0a.trans hs0z.2.1, by rw [ha, Real.log_exp], fun s hs hsv => ?_⟩
  · have h1 : z ^ 100 < 3 * a := by
      have := hlow s0 hs0
      nlinarith [Real.exp_pos (1 / xi)]
    have h2 : z * z ^ 99 < z * a := by
      calc z * z ^ 99 = z ^ 100 := by ring
        _ < 3 * a := h1
        _ ≤ z * a := by gcongr
    exact le_of_lt (lt_of_mul_lt_mul_left h2 (by linarith))
  · exact ⟨(hgen s hs hsv).1, (hgen s hs hsv).2.le⟩

/-- Mass of a cell: `∑_{s ∈ S, a ≤ s ≤ a e^ε} 1/s ≤ 1` from Lemma 12(c), when `log z` is large. -/
theorem cell_mass : ∃ C12 > 0, ∀ z : ℝ, 3 ≤ z → 5 * C12 ≤ Real.log z → ∀ S : Finset ℕ, IsFam z S →
    ∀ a ε : ℝ, z ^ 99 ≤ a → 0 ≤ ε → ε ≤ 1 →
    ∑ s ∈ S.filter (fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε), 1 / (s : ℝ) ≤ 1 := by
  obtain ⟨C, hC, h12⟩ := L12_short
  refine ⟨C, hC, fun z hz hlogz S hS a ε ha hε0 hε1 => ?_⟩
  have hz1 : 1 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos hz1
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hexp3 : Real.exp ε ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.2 hε1]
  have hza : z ≤ a / 2 := by
    have : z * z ^ 98 = z ^ 99 := by ring
    have h98 : 2 ≤ z ^ 98 := by
      calc (2 : ℝ) ≤ z := by linarith
        _ = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ 98 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hxpos : 0 < a / 2 := by linarith
  have hl : z ≤ a / 2 * (2 * Real.exp ε - 1) := by
    have : a / 2 ≤ a / 2 * (2 * Real.exp ε - 1) := by
      apply le_mul_of_one_le_right hxpos.le; linarith
    linarith
  have hsub : (S.filter fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε) ⊆
      S.filter fun s : ℕ => a / 2 < (s : ℝ) ∧ (s : ℝ) ≤ a / 2 * (1 + (2 * Real.exp ε - 1)) := by
    intro s hs
    obtain ⟨hs1, hs2, hs3⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨hs1, by linarith, ?_⟩
    nlinarith
  have := h12 z (by linarith) S hS (a / 2) (2 * Real.exp ε - 1) hxpos hl
  calc _ ≤ ∑ s ∈ S.filter (fun s : ℕ => a / 2 < (s : ℝ) ∧ (s : ℝ) ≤ a / 2 * (1 + (2 * Real.exp ε - 1))),
        1 / (s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ C * (2 * Real.exp ε - 1) / Real.log z := this
    _ ≤ 1 := by
        rw [div_le_one hlz]
        nlinarith

/-- **One cell.** For `lo` with `log lo` large, a `1`-separated set `τ ⊂ [-N, N]` on which the cell
polynomial of `s0 ∈ S` exceeds `(log lo)^{-200}` has at most `N^{0.006} / (2 V)` points,
where `V = 200 ξ log z + 1` bounds the number of cells. -/
theorem cell_sep : ∃ L0 : ℝ, ∀ lo : ℝ, Real.exp L0 ≤ lo → ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ),
    BlockFam cS (K2 lo) ρ S → ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∀ s0 ∈ S,
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    (∀ t ∈ τ, (Real.log lo ^ 200)⁻¹ < ‖Pv lo S ⌊xi lo * Real.log (s0 : ℕ)⌋₊ t‖) →
    (τ.card : ℝ) ≤ Real.exp (0.006 * Real.log N) /
      (2 * (200 * Real.log lo ^ 100 * (200000 * Real.log (Real.log lo)) + 1)) := by
  obtain ⟨C, hC, hcc⟩ := cell_count
  obtain ⟨C12, hC12, hm⟩ := cell_mass
  obtain ⟨L0a, harith⟩ := arith_final C hC
  refine ⟨max L0a (max (Real.exp (5 * C12)) 3), fun lo hlo' cS ρ S hSB N hloN hNlo s0 hs0 τ hτN hsep hτδ => ?_⟩
  have hlo : max L0a (max (Real.exp (5 * C12)) 3) ≤ Real.log lo :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlo')).2 hlo'
  have hL0a : L0a ≤ Real.log lo := le_trans (le_max_left _ _) hlo
  have hLe : Real.exp (5 * C12) ≤ Real.log lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlo
  have hL3 : 3 ≤ Real.log lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlo
  set L := Real.log lo with hLdef
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hlo0 : 0 < lo := lt_of_lt_of_le (Real.exp_pos _) hlo'
  have hlo1 : 1 < lo := (Real.log_pos_iff hlo0.le).1 (by linarith)
  have hN0 : 0 < N := by linarith
  have hz_eq : K2 lo = L ^ 200000 := by simp [K2, C2, hLdef]
  have hxi_eq : xi lo = L ^ 100 := rfl
  set z := K2 lo with hzdef
  have hz3 : 3 ≤ z := by
    rw [hz_eq]
    calc (3 : ℝ) ≤ L := hL3
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 200000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlogz : Real.log z = 200000 * LL := by rw [hz_eq, Real.log_pow]; push_cast; ring
  have hLL5 : 5 * C12 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]; exact hLe
  clear_value z
  have hxi1 : 1 ≤ xi lo := by rw [hxi_eq]; exact one_le_pow₀ (by linarith)
  have hxi0 : 0 < xi lo := by linarith
  obtain ⟨hfam, hmem, -⟩ := hSB
  have hlow : ∀ s ∈ S, z ^ 100 ≤ (s : ℝ) := fun s hs => (hmem s hs).2.2
  obtain ⟨a, haz1, haz2, hlog_a, hcell⟩ := cell_geom hz3 hxi1 hfam hlow hs0
  set v := ⌊xi lo * Real.log (s0 : ℕ)⌋₊ with hv
  set ε := 1 / xi lo with hε
  have hε0 : 0 ≤ ε := div_nonneg zero_le_one hxi0.le
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hxi0]; exact hxi1
  have hz1 : 1 ≤ z := by linarith
  have ha1 : 1 ≤ a := le_trans (one_le_pow₀ hz1) haz1
  have ha0 : 0 < a := by linarith
  set la := Real.log a with hla
  have hla1 : 1.98e7 * LL ≤ la := by
    have := Real.log_le_log (pow_pos (by linarith) _) haz1
    rw [Real.log_pow, hlogz] at this
    push_cast at this
    linarith
  have hla2 : la ≤ 4e7 * LL := by
    have := Real.log_le_log ha0 haz2
    rw [Real.log_pow, hlogz] at this
    push_cast at this
    linarith
  have hLL1 : 1 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hla0 : 0 < la := by linarith
  -- u = log N
  set u := Real.log N with hu
  have hLu : L ≤ u := Real.log_le_log hlo0 hloN
  have huL : u ≤ 1.01 * L := by
    have := Real.log_le_log hN0 hNlo
    rwa [Real.log_rpow hlo0] at this
  -- the exponent
  set k := ⌈u / la⌉₊ with hk
  have hupos : 0 < u / la := div_pos (by linarith) hla0
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 hupos
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, k = ℓ + 1 := ⟨k - 1, by omega⟩
  have hl1 : (ℓ : ℝ) * la < u := by
    have h := Nat.ceil_lt_add_one hupos.le
    rw [← hk, hℓ] at h
    push_cast at h
    have : (ℓ : ℝ) < u / la := by linarith
    rwa [lt_div_iff₀ hla0] at this
  have hl2 : u ≤ ((ℓ : ℝ) + 1) * la := by
    have h := Nat.le_ceil (u / la)
    rw [← hk, hℓ] at h
    push_cast at h
    rwa [div_le_iff₀ hla0] at h
  have hNa : N ≤ a ^ (ℓ + 1) := by
    rw [← Real.log_le_log_iff hN0 (by positivity), Real.log_pow]
    push_cast; exact hl2
  -- the cell
  set Sv := S.filter (fun s => ⌊xi lo * Real.log (s : ℕ)⌋₊ = v) with hSv
  have hSvfam : IsFam z Sv := fun s hs => hfam s (mem_filter.1 hs).1
  have hSvmass : ∑ s ∈ Sv, 1 / (s : ℝ) ≤ 1 := by
    have hsub : Sv ⊆ S.filter (fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε) := by
      intro s hs
      obtain ⟨hsS, hsv⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨hsS, hcell s hsS hsv⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
    refine hm z hz3 ?_ S hfam a ε haz1 hε0 hε1
    rw [hlogz]; linarith
  have hrng : ∀ s ∈ Sv, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε := fun s hs =>
    hcell s (mem_filter.1 hs).1 (mem_filter.1 hs).2
  have hδ : 0 < (L ^ 200)⁻¹ := by positivity
  have hmain := hcc z hz3 Sv hSvfam hSvmass ℓ N a (a * Real.exp ε) (by linarith) ha1
    (le_mul_of_one_le_right ha0.le (Real.one_le_exp hε0)) hrng hNa _ hδ τ hτN hsep hτδ
  have hlogM : Real.log (a * Real.exp ε) = la + ε := by
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hA : Real.log ((a * Real.exp ε) ^ (ℓ + 1) / N) + 1 =
      ((ℓ : ℝ) + 1) * (la + ε) - u + 1 := by
    rw [Real.log_div (by positivity) hN0.ne', Real.log_pow, hlogM]; push_cast; ring
  have hB : Real.log (2 * (a * Real.exp ε) ^ (ℓ + 1)) = Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlogM]; push_cast; ring
  rw [hA, hB] at hmain
  have hfin := harith L u la ε ℓ hL0a hLu huL hε0 hε1 hla1 hla2 hl1 hl2
  have hVb : 0 < 2 * (200 * L ^ 100 * (200000 * LL) + 1) := by positivity
  rw [le_div_iff₀ hVb]
  have hP : 0 < (L ^ 200) ^ (2 * (ℓ + 1)) := by positivity
  rw [inv_pow] at hmain
  have h := (mul_inv_le_iff₀ hP).1 hmain
  calc (τ.card : ℝ) * (2 * (200 * L ^ 100 * (200000 * LL) + 1)) ≤
        ((L ^ 200) ^ (2 * (ℓ + 1)) *
          ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
            (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ))) * (2 * (200 * L ^ 100 * (200000 * LL) + 1)) := by
        exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact h) hVb.le
    -- hide the powers: `ring` would expand `(200 * (ℓ + 1) + 1) ^ 200` and the kernel would need minutes
    _ = _ := by
      generalize ((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ = Y, L ^ 100 = X, L ^ 200 = Z; ring
    _ ≤ _ := hfin

end E424
