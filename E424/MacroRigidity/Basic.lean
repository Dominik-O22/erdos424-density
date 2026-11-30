module

public import E424.PropD

@[expose] public section

/-!
# Section 6: extremal windows (`β*`, Lemma 26, cutting), all proved
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Cutting lemma: if `W.sum g ≤ c W.len` for all windows of ratio in `[η, tη]`, then for all windows of
ratio at least `η`. Pieces of length exactly `η log lo` are cut off from the left. -/
theorem cut_windows {η t c N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (ht : 21 / 10 ≤ t) (g : ℕ → ℝ)
    (H : ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo → η * Real.log W.lo ≤ W.len →
      W.len ≤ t * η * Real.log W.lo → W.sum g ≤ c * W.len) :
    ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo → η * Real.log W.lo ≤ W.len →
      W.sum g ≤ c * W.len := by
  have key : ∀ n : ℕ, ∀ W : Win, W.len ≤ n * η → 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo →
      η * Real.log W.lo ≤ W.len → W.sum g ≤ c * W.len := by
    intro n
    induction n with
    | zero =>
        intro W hn h3 hlt _ hl
        exfalso
        have hl1 : 1 < Real.log W.lo := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
        have : W.len ≤ 0 := by simpa using hn
        nlinarith
    | succ n ih =>
        intro W hn h3 hlt hN hl
        by_cases hsmall : W.len ≤ t * η * Real.log W.lo
        · exact H W h3 hlt hN hl hsmall
        · rw [not_le] at hsmall
          have hlo : 0 < W.lo := by linarith
          have hl1 : 1 < Real.log W.lo := by
            rw [Real.lt_log_iff_exp_lt hlo]; linarith [Real.exp_one_lt_d9]
          set ℓ := η * Real.log W.lo with hℓ
          have hℓ0 : 0 < ℓ := by positivity
          set m := W.lo * Real.exp ℓ with hm
          have hm0 : 0 < m := by positivity
          have hlm : W.lo < m := by
            have := Real.add_one_lt_exp hℓ0.ne'
            rw [hm]; nlinarith
          have hlogm : Real.log m = Real.log W.lo + ℓ := by
            rw [hm, Real.log_mul hlo.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hlen : W.len = Real.log W.hi - Real.log W.lo := Real.log_div (by linarith) hlo.ne'
          have hmhi : m < W.hi := by
            rw [← Real.log_lt_log_iff hm0 (by linarith), hlogm]
            have : ℓ < W.len := by
              refine lt_of_le_of_lt ?_ hsmall
              rw [hℓ, mul_assoc]; nlinarith
            linarith
          have h1len : (Win.mk W.lo m).len = ℓ := by
            simp only [Win.len]
            rw [Real.log_div hm0.ne' hlo.ne', hlogm]; ring
          have h2len : (Win.mk m W.hi).len = W.len - ℓ := by
            simp only [Win.len]
            rw [Real.log_div (by linarith) hm0.ne', Real.log_div (by linarith) hlo.ne', hlogm]; ring
          have hA := H ⟨W.lo, m⟩ h3 hlm hN h1len.ge (by
            rw [h1len, hℓ]; change _ ≤ t * η * Real.log W.lo; nlinarith)
          have hB := ih ⟨m, W.hi⟩ (by
              rw [h2len]; push_cast at hn
              have : η ≤ ℓ := by rw [hℓ]; nlinarith
              linarith) (by change 3 ≤ m; linarith) hmhi (by change N ≤ m; linarith) (by
              rw [h2len]; change η * Real.log m ≤ _
              rw [hlogm]
              have e1 : t * η * Real.log W.lo = t * ℓ := by rw [hℓ]; ring
              rw [e1] at hsmall
              have e2 : η * (Real.log W.lo + ℓ) = ℓ + η * ℓ := by rw [hℓ]; ring
              rw [e2]; nlinarith)
          have hsum := Win.sum_concat (g := g) hlm.le hmhi.le
          have : W.sum g = (Win.mk W.lo m).sum g + (Win.mk m W.hi).sum g := by rw [hsum]
          rw [this]
          rw [h1len] at hA
          rw [h2len] at hB
          nlinarith
  intro W h3 hlt hN hl
  obtain ⟨n, hn⟩ := exists_nat_ge (W.len / η)
  exact key n W (by rw [div_le_iff₀ hη] at hn; linarith) h3 hlt hN hl

/-- The window `(lo, lo^{1+η}]`. -/
theorem exists_adm {η : ℝ} (hη : 0 < η) (N : ℝ) : ∃ W : Win, W.Adm η N := by
  set lo := max 3 N with hlo
  have h3 : 3 ≤ lo := le_max_left _ _
  have hl0 : 0 < lo := by linarith
  have hl : 0 < Real.log lo := Real.log_pos (by linarith)
  have hlen : (Win.mk lo (lo * Real.exp (η * Real.log lo))).len = η * Real.log lo := by
    simp only [Win.len]
    rw [mul_div_cancel_left₀ _ hl0.ne', Real.log_exp]
  refine ⟨⟨lo, lo * Real.exp (η * Real.log lo)⟩, h3, ?_, le_max_right _ _, hlen.ge, ?_⟩
  · have := Real.add_one_lt_exp (show η * Real.log lo ≠ 0 by positivity)
    change lo < lo * _
    have : 0 < η * Real.log lo := by positivity
    nlinarith
  · rw [hlen]; change _ ≤ 8 * η * Real.log lo
    have : 0 < η * Real.log lo := by positivity
    linarith

/-- **β\*** (v2, section 6): upper and lower characterisation of the limsup. -/
theorem exists_beta (η : ℝ) (hη : 0 < η) : ∃ β : ℝ, 0 ≤ β ∧
    (∀ ε > 0, ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ β + ε) ∧
    (∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) := by
  set V : ℕ → Set ℝ := fun N => {v | ∃ W : Win, W.Adm η N ∧ W.E F = v} with hV
  have hne : ∀ N, (V N).Nonempty := fun N => by
    obtain ⟨W, hW⟩ := exists_adm hη (N : ℝ); exact ⟨_, W, hW, rfl⟩
  have h0 : ∀ N, ∀ v ∈ V N, 0 ≤ v := by
    rintro N v ⟨W, hW, rfl⟩
    exact Win.E_nonneg (hW.len_pos hη).le fun n _ => F_nonneg n
  have hbd : ∀ N, BddAbove (V N) := fun N => by
    refine ⟨1 * (1 + 1 / (η * 3)), ?_⟩
    rintro v ⟨W, hW, rfl⟩
    refine (E_le_const hη hW zero_le_one fun n _ => F_le_one n).trans ?_
    have h1 := hW.three_le
    have h2 := hW.one_lt_log
    have h3 := hW.le_len
    gcongr
    all_goals nlinarith
  have hs0 : ∀ N, 0 ≤ sSup (V N) := fun N => by
    obtain ⟨v, hv⟩ := hne N
    exact (h0 N v hv).trans (le_csSup (hbd N) hv)
  have hbb : BddBelow (Set.range fun N => sSup (V N)) := ⟨0, by rintro _ ⟨N, rfl⟩; exact hs0 N⟩
  refine ⟨⨅ N, sSup (V N), le_ciInf hs0, fun ε hε => ?_, fun ε hε N => ?_⟩
  · obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (show (⨅ N, sSup (V N)) < (⨅ N, sSup (V N)) + ε by linarith)
    exact ⟨N, fun W hW => (le_csSup (hbd N) ⟨W, hW, rfl⟩).trans hN.le⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge N
    have h1 : (⨅ N, sSup (V N)) - ε < sSup (V n) := by
      have := ciInf_le hbb n
      linarith
    obtain ⟨v, ⟨W, hW, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hne n) h1
    exact ⟨W, hW.mono hn, hv.le⟩

/-- **Lemma 26**, choice of `W`, with ratio at most `2.1 η` (v2's `2η` is not attainable). -/
theorem L26 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (β : ℝ)
    (hβ : ∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) (ε : ℝ) (hε : 0 < ε) (N : ℝ) :
    ∃ W : Win, W.Adm η N ∧ W.len ≤ 21 / 10 * η * Real.log W.lo ∧ β - ε ≤ W.E F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨W, hW, hWE⟩ := hβ (ε / 2) (by positivity) N
  have := cut_windows hη hη1 le_rfl F (c := β - ε) (N := N) (fun W' h3 hlt hN hl hu => by
    have hl1 : 0 < η * Real.log W'.lo := mul_pos hη (Real.log_pos (by linarith))
    have hA : W'.Adm η N := ⟨h3, hlt, hN, hl, by linarith⟩
    have := hcon W' hA hu
    rw [Win.sum_eq_E_mul (hA.len_pos hη)]
    exact mul_le_mul_of_nonneg_right this.le (hA.len_pos hη).le) W hW.three_le hW.lo_lt hW.le_lo hW.le_len
  rw [Win.sum_eq_E_mul (hW.len_pos hη)] at this
  have := le_of_mul_le_mul_right this (hW.len_pos hη)
  linarith

/-- Extremality at level `N`: `E_W F ≤ β + ε` for all windows of `𝓦(N)`. -/
def Ext (η β ε Nε : ℝ) : Prop := ∀ W : Win, W.Adm η Nε → W.E F ≤ β + ε

end E424
