module

public import E424.LowBand.L40Aux

@[expose] public section

/-!
# Section 9: helpers for Lemma 40, part 3

The core estimate of Lemma 40 for abstract functions: `g ∈ {0, 1}` (the step function `F (⌊e^x⌋)`),
`h` (the smoothed `F̄`), and `γ` (the exceptional set `G1`). If `g` is `≥ 1 - α + ...` on average over
every window `[z, z + L]`, and `h` is nearly constant on windows, then `g` is rarely `1`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- Bounded measurable functions are interval integrable along a window `z + x`, `x ∈ [0, L]`. -/
theorem ii_shift {φ : ℝ → ℝ} (hφ : Measurable φ) {a b L M : ℝ} (hL : 0 ≤ L)
    (hM : ∀ x ∈ Set.Icc a (b + L), |φ x| ≤ M) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    IntervalIntegrable (fun x => φ (z + x)) volume 0 L :=
  ii_of_bdd hL (hφ.comp (measurable_const.add measurable_id)) fun x hx =>
    hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩

set_option maxHeartbeats 800000 in
/-- Core estimate of Lemma 40. -/
theorem core {g γ h : ℝ → ℝ} {α L a b R : ℝ} (hg : Measurable g) (hγ : Measurable γ)
    (hh : Measurable h) (hg01 : ∀ x, g x = 0 ∨ g x = 1) (hγ0 : ∀ x, 0 ≤ γ x) (hγ1 : ∀ x, γ x ≤ 1)
    (hh2 : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ 2) (hα : 0 < α) (hL : 0 < L) (hab : a ≤ b)
    (hL3 : ∀ z ∈ Set.Icc a b, α * L - 3 ≤ ∫ x in z..(z + L), ((1 - g x) + γ x))
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ R) :
    α * (∫ z in a..b, g z) ≤ 2 * (∫ x in a..(b + L), |h x - g x|) + 3 * (b - a) / L +
      (∫ x in a..(b + L), γ x) + R := by
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by rcases hg01 x with h | h <;> simp [h]
  have hγ1' : ∀ x, |γ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hγ0 x)]; exact hγ1 x
  have hu : Measurable fun x => |h x - g x| := (hh.sub hg).abs
  have hu3 : ∀ x ∈ Set.Icc a (b + L), |h x - g x| ≤ 3 := fun x hx => by
    calc |h x - g x| ≤ |h x| + |g x| := abs_sub _ _
      _ ≤ 3 := by linarith [hh2 x hx, hg1 x]
  set ψ : ℝ → ℝ := fun x => γ x + |h x - g x| with hψdef
  have hψm : Measurable ψ := hγ.add hu
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => add_nonneg (hγ0 x) (abs_nonneg _)
  have hψ4 : ∀ x ∈ Set.Icc a (b + L), |ψ x| ≤ 4 := fun x hx => by
    rw [abs_of_nonneg (hψ0 x)]; linarith [hγ1 x, hu3 x hx]
  have hLab : a ≤ b + L := by linarith
  -- per-window estimate
  have hwin : ∀ z ∈ Set.Icc a b, (∫ x in (0 : ℝ)..L, h (z + x)) ≤
      L * (1 - α) + 3 + ∫ x in (0 : ℝ)..L, ψ (z + x) := by
    intro z hz
    have ih := ii_shift hh hL.le hh2 hz
    have ig := ii_shift (M := 1) hg hL.le (fun x _ => hg1 x) hz
    have iγ := ii_shift (M := 1) hγ hL.le (fun x _ => hγ1' x) hz
    have iu := ii_shift (M := 3) hu hL.le (fun x hx => (abs_abs _).le.trans (hu3 x hx)) hz
    have h3 := hL3 z hz
    have e1 : ∫ x in z..(z + L), ((1 - g x) + γ x) =
        ∫ x in (0 : ℝ)..L, ((1 - g (z + x)) + γ (z + x)) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := L) (fun x => (1 - g x) + γ x) z
      simpa using this.symm
    rw [e1, intervalIntegral.integral_add (intervalIntegrable_const.sub ig) iγ,
      intervalIntegral.integral_sub intervalIntegrable_const ig] at h3
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h3
    have h4 : ∫ x in (0 : ℝ)..L, h (z + x) ≤ ∫ x in (0 : ℝ)..L, (g (z + x) + |h (z + x) - g (z + x)|) :=
      intervalIntegral.integral_mono_on hL.le ih (ig.add iu) fun x _ => by
        have := le_abs_self (h (z + x) - g (z + x)); linarith
    rw [intervalIntegral.integral_add ig iu] at h4
    have h5 : ∫ x in (0 : ℝ)..L, ψ (z + x) =
        (∫ x in (0 : ℝ)..L, γ (z + x)) + ∫ x in (0 : ℝ)..L, |h (z + x) - g (z + x)| :=
      intervalIntegral.integral_add iγ iu
    linarith
  -- the averages
  set A : ℝ → ℝ := fun z => L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) with hA
  set E : ℝ → ℝ := fun z => 3 / L + L⁻¹ * ∫ x in (0 : ℝ)..L, ψ (z + x) with hE
  have hAE : ∀ z ∈ Set.Icc a b, A z ≤ 1 - α + E z := by
    intro z hz
    have := hwin z hz
    simp only [hA, hE]
    have h1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hL.le)
    calc L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) ≤ L⁻¹ * (L * (1 - α) + 3 + ∫ x in (0 : ℝ)..L, ψ (z + x)) := h1
      _ = 1 - α + (3 / L + L⁻¹ * ∫ x in (0 : ℝ)..L, ψ (z + x)) := by field_simp; ring
  have hE0 : ∀ z ∈ Set.Icc a b, 0 ≤ E z := by
    intro z hz
    have : 0 ≤ ∫ x in (0 : ℝ)..L, ψ (z + x) :=
      intervalIntegral.integral_nonneg hL.le fun x _ => hψ0 _
    simp only [hE]; positivity
  have hpt : ∀ z ∈ Set.Icc a b, α * g z ≤ |h z - g z| + E z + |h z - A z| := by
    intro z hz
    have e0 := hE0 z hz
    have n1 := abs_nonneg (h z - g z)
    have n2 := abs_nonneg (h z - A z)
    rcases hg01 z with h0 | h0
    · rw [h0] at n1 ⊢
      linarith
    · rw [h0] at n1 ⊢
      have h1 := hAE z hz
      have h3 := le_abs_self (h z - A z)
      have h4 := neg_abs_le (h z - 1)
      linarith
  -- integrability
  have hψ4' := hψ4
  obtain ⟨hswap, hiE, -⟩ := swap_ii (M := 4) hab hL.le (G := fun z x => ψ (z + x))
    (hψm.comp measurable_add) fun z hz x hx => hψ4 _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  obtain ⟨-, hiA, -⟩ := swap_ii (M := 2) hab hL.le (G := fun z x => h (z + x))
    (hh.comp measurable_add) fun z hz x hx => hh2 _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  have iEab : IntervalIntegrable E volume a b :=
    intervalIntegrable_const.add (hiE.const_mul L⁻¹)
  have iAab : IntervalIntegrable A volume a b := hiA.const_mul L⁻¹
  have iuab : IntervalIntegrable (fun z => |h z - g z|) volume a b :=
    ii_of_bdd hab hu fun x hx => by rw [abs_abs]; exact hu3 x ⟨hx.1, by linarith [hx.2]⟩
  have ihab : IntervalIntegrable h volume a b :=
    ii_of_bdd hab hh fun x hx => hh2 x ⟨hx.1, by linarith [hx.2]⟩
  have igab : IntervalIntegrable g volume a b := ii_of_bdd (M := 1) hab hg fun x _ => hg1 x
  have hmain : ∫ z in a..b, α * g z ≤ ∫ z in a..b, (|h z - g z| + E z + |h z - A z|) :=
    intervalIntegral.integral_mono_on hab (igab.const_mul α) ((iuab.add iEab).add (ihab.sub iAab).abs)
      hpt
  rw [intervalIntegral.integral_add (iuab.add iEab) (ihab.sub iAab).abs,
    intervalIntegral.integral_add iuab iEab, intervalIntegral.integral_const_mul] at hmain
  -- the three pieces
  have hdev := avg_dev hh hab hL (M := 2) hh2 hR
  have hEint : ∫ z in a..b, E z ≤ 3 * (b - a) / L + ∫ x in a..(b + L), ψ x := by
    have h1 : ∫ z in a..b, E z = 3 / L * (b - a) + L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) := by
      simp only [hE]
      rw [intervalIntegral.integral_add intervalIntegrable_const (hiE.const_mul L⁻¹),
        intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h2 := avg_le (M := 4) hψm hψ0 hab hL hψ4
    rw [h1]
    have h3 : L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ ∫ x in a..(b + L), ψ x := by
      calc L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ L⁻¹ * (L * ∫ x in a..(b + L), ψ x) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hL.le)
        _ = _ := by field_simp
    have h4 : 3 / L * (b - a) = 3 * (b - a) / L := by ring
    linarith
  have hu_mono : ∫ z in a..b, |h z - g z| ≤ ∫ x in a..(b + L), |h x - g x| :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (ii_of_bdd hLab hu fun x hx => by rw [abs_abs]; exact hu3 x hx)
  have hψint : ∫ x in a..(b + L), ψ x = (∫ x in a..(b + L), γ x) + ∫ x in a..(b + L), |h x - g x| :=
    intervalIntegral.integral_add
      (ii_of_bdd (M := 1) hLab hγ fun x _ => hγ1' x)
      (ii_of_bdd hLab hu fun x hx => by rw [abs_abs]; exact hu3 x hx)
  linarith

end E424
