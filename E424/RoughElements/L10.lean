module

public import E424.RoughElements.L9

@[expose] public section

/-!
# Section 3 of the outline: L10
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 10**, macroscopic family. -/
theorem L10 : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, MacroFam cS τ Y ρ S := by
  classical
  obtain ⟨a, b, c, X0, ha, ha1, hb1, hab, hc, hX0, h9⟩ := L9
  set r := b / a with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ ha]; linarith
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hb0 : 0 < b := by linarith
  refine ⟨c / (4 * b * Real.log r), by positivity, fun τ hτ hτ1 => ?_⟩
  refine ⟨max (max X0 2) (Real.exp (2 * Real.log r / τ)), fun Y hY ρ hρ => ?_⟩
  have hYX : X0 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY1 : 1 < Y := hX0.trans_le hYX
  have hY0 : 0 < Y := by linarith
  have hYe : Real.exp (2 * Real.log r / τ) ≤ Y := (le_max_right _ _).trans hY
  have hlY : 2 * Real.log r / τ ≤ Real.log Y := by
    rwa [Real.le_log_iff_exp_le hY0]
  have hlY' : 2 * Real.log r ≤ τ * Real.log Y := by
    rw [div_le_iff₀ hτ] at hlY; linarith
  have hlYpos : 0 < Real.log Y := Real.log_pos hY1
  set n : ℕ := ⌊τ * Real.log Y / Real.log r⌋₊ with hn
  set X : ℕ → ℝ := fun i => Y / a * r ^ i with hX
  have hXge : ∀ i, Y ≤ X i := fun i => by
    have h1 : Y ≤ Y / a := by rw [le_div_iff₀ ha]; nlinarith
    have h2 : 1 ≤ r ^ i := one_le_pow₀ hr1.le
    calc Y ≤ Y / a := h1
      _ = Y / a * 1 := by ring
      _ ≤ _ := by simp only [hX]; gcongr
  have hbX : ∀ i, b * X i = Y * r ^ (i + 1) := fun i => by
    simp only [hX, hr, pow_succ]; field_simp
  have haX : ∀ i, a * X i = Y * r ^ i := fun i => by
    simp only [hX]; field_simp
  have hrpow : ∀ i, i < n → Y * r ^ (i + 1) ≤ Y ^ (1 + τ) := fun i hi => by
    have hin : ((i + 1 : ℕ) : ℝ) ≤ τ * Real.log Y / Real.log r :=
      (Nat.le_floor_iff (by positivity)).mp (by omega)
    rw [le_div_iff₀ hlr] at hin
    rw [Real.rpow_add hY0, Real.rpow_one]
    gcongr
    have hr0 : 0 < r := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hY0]
    exact hin
  set S : Finset ℕ := (range n).biUnion fun i => rough9 a b (X i) ρ with hS
  have hmem : ∀ i s, s ∈ rough9 a b (X i) ρ → (Y * r ^ i < s ∧ (s : ℝ) ≤ Y * r ^ (i + 1)) ∧ s ∈ A ∧
      s % 54 = ρ ∧ Rough (X i ^ (1 / 100 : ℝ)) s := fun i s hs => by
    have hXi := (hY0.trans_le (hXge i)).le
    rw [mem_rough9 (by positivity) (by positivity), haX, hbX] at hs
    exact hs
  have hr0 : 0 < r := by linarith
  refine ⟨S, ⟨fun s hs => ?_, ?_⟩⟩
  · obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hs
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hmem i s hs
    refine ⟨h3, h4, ?_, h2.trans (hrpow i (mem_range.mp hi)), fun p hp hps => ?_⟩
    · have : 1 ≤ r ^ i := one_le_pow₀ hr1.le
      nlinarith
    · refine lt_of_le_of_lt ?_ (h5 p hp hps)
      exact Real.rpow_le_rpow hY0.le (hXge i) (by norm_num)
  · have hdisj : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
        Disjoint (rough9 a b (X i) ρ) (rough9 a b (X j) ρ) := by
      have key : ∀ i j, i < j → Disjoint (rough9 a b (X i) ρ) (rough9 a b (X j) ρ) := by
        intro i j hij
        refine disjoint_left.mpr fun s hs hs' => ?_
        have h1 := (hmem i s hs).1.2
        have h2 := (hmem j s hs').1.1
        have h3 : r ^ (i + 1) ≤ r ^ j := pow_le_pow_right₀ hr1.le hij
        nlinarith
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    have hsum : ms S = ∑ i ∈ range n, ms (rough9 a b (X i) ρ) := by
      unfold ms; rw [hS, sum_biUnion hdisj]
    have hterm : ∀ i ∈ range n, c / (2 * b * Real.log Y) ≤ ms (rough9 a b (X i) ρ) := by
      intro i hi
      have hXi0 : 0 < X i := hY0.trans_le (hXge i)
      have hXi1 : 1 < X i := hY1.trans_le (hXge i)
      have hlX : Real.log (X i) ≤ 2 * Real.log Y := by
        have h1 : X i ≤ Y ^ (1 + τ) := by
          refine le_trans ?_ (hrpow i (mem_range.mp hi))
          rw [← hbX]; nlinarith
        have := Real.log_le_log hXi0 h1
        rw [Real.log_rpow hY0] at this
        nlinarith
      have hlX0 : 0 < Real.log (X i) := Real.log_pos hXi1
      have hcard := h9 (X i) (hYX.trans (hXge i)) ρ hρ
      have hbXi : 0 < b * X i := by positivity
      calc c / (2 * b * Real.log Y) ≤ c / (b * Real.log (X i)) := by
            apply div_le_div_of_nonneg_left hc.le (by positivity)
            nlinarith
        _ = (c * X i / Real.log (X i)) * (1 / (b * X i)) := by field_simp
        _ ≤ (rough9 a b (X i) ρ).card * (1 / (b * X i)) := by gcongr
        _ = ∑ s ∈ rough9 a b (X i) ρ, 1 / (b * X i) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ms (rough9 a b (X i) ρ) := by
            refine sum_le_sum fun s hs => ?_
            obtain ⟨⟨h1, h2⟩, -⟩ := hmem i s hs
            have : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) h1
            rw [← hbX] at h2
            exact one_div_le_one_div_of_le this h2
    have hn2 : τ * Real.log Y / (2 * Real.log r) ≤ n := by
      have h1 := Nat.lt_floor_add_one (τ * Real.log Y / Real.log r)
      rw [← hn] at h1
      have h2 : 1 ≤ τ * Real.log Y / (2 * Real.log r) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : τ * Real.log Y / Real.log r = 2 * (τ * Real.log Y / (2 * Real.log r)) := by
        field_simp
      linarith
    rw [hsum]
    calc c / (4 * b * Real.log r) * τ
        = τ * Real.log Y / (2 * Real.log r) * (c / (2 * b * Real.log Y)) := by field_simp; ring
      _ ≤ n * (c / (2 * b * Real.log Y)) := by gcongr
      _ = ∑ i ∈ range n, c / (2 * b * Real.log Y) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hterm

/-- **Lemma 11**, block at `z` (Lemma 10 with `Y = z^100`, `τ = 1`). -/
theorem L11 : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, BlockFam cS z ρ S := by
  obtain ⟨cS, hcS, h⟩ := L10
  obtain ⟨Y0, hY0⟩ := h 1 one_pos le_rfl
  refine ⟨cS, hcS, max Y0 2, fun z hz ρ hρ => ?_⟩
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  have hz1 : 1 ≤ z := by linarith
  have hzY : Y0 ≤ z ^ 100 := ((le_max_left _ _).trans hz).trans (le_self_pow₀ hz1 (by norm_num))
  obtain ⟨S, hS⟩ := hY0 (z ^ 100) hzY ρ hρ
  refine ⟨S, ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS.mem s hs
    refine ⟨lt_of_lt_of_le ?_ h3, ?_, ?_⟩
    · exact lt_self_pow₀ (by linarith) (by norm_num)
    · rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul] at h4
      exact h4
    · have : (z ^ 100) ^ (1 / 100 : ℝ) = z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rwa [this] at h5
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS.mem s hs
    exact ⟨h1, h2, h3⟩
  · have := hS.mass; linarith

/-- Macroscopic families are θ-families at `Y^{1/100}`. -/
theorem MacroFam.isFam {c τ Y : ℝ} {ρ : ℕ} {S : Finset ℕ} (hY : 1 < Y) (hτ : τ ≤ 1)
    (h : MacroFam c τ Y ρ S) : IsFam (Y ^ (1 / 100 : ℝ)) S := by
  intro s hs
  obtain ⟨-, -, h3, h4, h5⟩ := h.mem s hs
  refine ⟨lt_of_lt_of_le ?_ h3, h4.trans ?_, h5⟩
  · calc Y ^ (1 / 100 : ℝ) < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      _ = Y := Real.rpow_one Y
  · rw [← Real.rpow_natCast (Y ^ (1 / 100 : ℝ)), ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num; linarith)

end E424
