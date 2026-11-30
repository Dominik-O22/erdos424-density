module

public import E424.Tools.T7Aux2

@[expose] public section

/-!
# Erdős 424: helpers for tool T7 (mean value estimates).
-/

set_option linter.style.header false

namespace E424

open Finset

/-- Mean value theorem for a function with derivative on `[x, x+1] ⊆ [a, b]`. -/
lemma mvt_unit {a b : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    {x : ℝ} (hx : a ≤ x) (hx1 : x + 1 ≤ b) : ∃ ξ ∈ Set.Ioo x (x + 1), f' ξ = f (x + 1) - f x := by
  have hc : ContinuousOn f (Set.Icc x (x + 1)) := fun t ht =>
    (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hc
    (fun t ht => hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨ξ, hξ, by rw [h]; simp⟩

/-- Increments `D n = φ(n+1) - φ n` of a function with `λ ≤ φ'' ≤ hλ`. -/
lemma incr_bounds {a b lam h : ℝ} {φ φ' φ'' : ℝ → ℝ} (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧
      lam ≤ φ'' x ∧ φ'' x ≤ h * lam)
    {n n' : ℕ} (hnn : n ≤ n') (han : a ≤ n) (hnb : (n' : ℝ) + 1 ≤ b) :
    (φ (n + 1) - φ n ≤ φ (n' + 1) - φ n') ∧
    lam * ((n' : ℝ) - n - 1) ≤ (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) ∧
    (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) ≤ h * lam * ((n' : ℝ) - n + 1) := by
  have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have hh : 0 ≤ h * lam - lam := by
    have := (hφ n ⟨han, by linarith⟩).2.2
    linarith [this.1, this.2]
  rcases hnn.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_add, le_refl, true_and]
    refine ⟨by nlinarith, by nlinarith⟩
  have hlt' : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
  obtain ⟨ξ, hξ, hξe⟩ := mvt_unit (fun x hx => (hφ x hx).1) han (by linarith : (n : ℝ) + 1 ≤ b)
  obtain ⟨ξ', hξ', hξe'⟩ := mvt_unit (fun x hx => (hφ x hx).1) (by linarith : a ≤ (n' : ℝ)) hnb
  have hord : ξ < ξ' := by linarith [hξ.2, hξ'.1]
  have hc : ContinuousOn φ' (Set.Icc ξ ξ') := fun t ht =>
    (hφ t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2, hξ'.2]⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope φ' φ'' hord hc
    (fun t ht => (hφ t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2, hξ'.2]⟩).2.1)
  have hηb := (hφ η ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ'.2]⟩).2.2
  have hd : φ' ξ' - φ' ξ = φ'' η * (ξ' - ξ) := by
    rw [hηe, div_mul_cancel₀ _ (by linarith : ξ' - ξ ≠ 0)]
  have hpos : 0 < ξ' - ξ := by linarith
  have hD : (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) = φ'' η * (ξ' - ξ) := by
    rw [← hξe, ← hξe', hd]
  rw [hD]
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ φ'' η * (ξ' - ξ) := mul_nonneg (by linarith [hηb.1]) hpos.le
    linarith [hD]
  · nlinarith [hηb.1, hξ.2, hξ'.1]
  · nlinarith [hηb.2, hξ.1, hξ'.2]

/-- Unit increments of `G` are bounded by `G1`. -/
lemma unit_incr_le {a b G1 : ℝ} {G G' : ℝ → ℝ}
    (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G' x| ≤ G1)
    {x : ℝ} (hx : a ≤ x) (hx1 : x + 1 ≤ b) : |G (x + 1) - G x| ≤ G1 := by
  obtain ⟨ξ, hξ, h⟩ := mvt_unit (fun x hx => (hG x hx).1) hx hx1
  rw [← h]
  exact (hG ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).2

end E424
