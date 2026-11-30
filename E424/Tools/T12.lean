module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: tool T12. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Schur test for a nonnegative symmetric kernel `K` on `R` with row sums at most `Δ`:
the weighted form `∑ f r f r' K r r'` is at most `Δ ∑ f r ^ 2`. -/
theorem T12_schur {ι : Type} (R : Finset ι) (K : ι → ι → ℝ) (Δ : ℝ)
    (hK0 : ∀ r r', 0 ≤ K r r') (hsymm : ∀ r r', K r r' = K r' r)
    (hK : ∀ r ∈ R, ∑ r' ∈ R, K r r' ≤ Δ) (f : ι → ℝ) :
    ∑ r ∈ R, ∑ r' ∈ R, f r * f r' * K r r' ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
  have key : ∀ r r', 2 * (f r * f r' * K r r') ≤ f r ^ 2 * K r r' + f r' ^ 2 * K r r' := by
    intro r r'
    nlinarith [mul_nonneg (sq_nonneg (f r - f r')) (hK0 r r')]
  have h2 : 2 * ∑ r ∈ R, ∑ r' ∈ R, f r * f r' * K r r' ≤
      ∑ r ∈ R, ∑ r' ∈ R, (f r ^ 2 * K r r' + f r' ^ 2 * K r r') := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r' _ => key r r'
  have h3 : ∑ r ∈ R, ∑ r' ∈ R, (f r ^ 2 * K r r' + f r' ^ 2 * K r r') =
      ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r r' + ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r' r := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have h4 : ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r r' ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => by
      nlinarith [hK r hr, sq_nonneg (f r)]
  have h5 : ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r' r ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => by
      have : ∑ r' ∈ R, K r' r = ∑ r' ∈ R, K r r' := Finset.sum_congr rfl fun r' _ => hsymm r' r
      nlinarith [hK r hr, sq_nonneg (f r)]
  linarith

/-- Duality: the squared norms of the `b`-pairings with the vectors `v r` are bounded by the
largest row sum `Δ` of the Gram matrix times `‖b‖²`. Proof: with `x r = ⟨b, v r⟩` and
`y n = ∑ r x r conj(v r n)`, one has `∑ |x r|² = ∑ conj(b n) y n`, `∑ |y n|² ≤ Δ ∑ |x r|²`
by the Schur test, and Cauchy-Schwarz closes it. -/
theorem T12_duality (ι : Type) (s : Finset ℕ) (R : Finset ι) (v : ι → ℕ → ℂ) (b : ℕ → ℂ) (Δ : ℝ)
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ r ∈ R, ∑ r' ∈ R, ‖∑ n ∈ s, v r n * starRingEnd ℂ (v r' n)‖ ≤ Δ) :
    ∑ r ∈ R, ‖∑ n ∈ s, b n * v r n‖ ^ 2 ≤ Δ * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  set x : ι → ℂ := fun r => ∑ n ∈ s, b n * v r n with hx
  set G : ι → ι → ℂ := fun r r' => ∑ n ∈ s, v r n * starRingEnd ℂ (v r' n) with hG
  set y : ℕ → ℂ := fun n => ∑ r ∈ R, x r * starRingEnd ℂ (v r n) with hy
  set S : ℝ := ∑ r ∈ R, ‖x r‖ ^ 2 with hS
  set B : ℝ := ∑ n ∈ s, ‖b n‖ ^ 2 with hB
  set Y : ℝ := ∑ n ∈ s, ‖y n‖ ^ 2 with hY
  -- `↑‖z‖² = z * conj z`
  have hnorm2 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hGs : ∀ r r', starRingEnd ℂ (G r r') = G r' r := by
    intro r r'
    simp only [hG, map_sum, map_mul, Complex.conj_conj, mul_comm]
  have hsymm : ∀ r r', ‖G r r'‖ = ‖G r' r‖ := by
    intro r r'
    rw [← hGs r r', RCLike.norm_conj]
  -- Step A: `S = ∑ conj(b n) * y n`
  have hA : (S : ℂ) = ∑ n ∈ s, starRingEnd ℂ (b n) * y n := by
    have hxc : ∀ r, ((‖x r‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ s, starRingEnd ℂ (b n) * (x r * starRingEnd ℂ (v r n)) := by
      intro r
      rw [hnorm2, hx]
      simp only [map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hS, Complex.ofReal_sum]
    simp only [hxc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hy, Finset.mul_sum]
  -- Step B: `Y = ∑ r r' x r conj(x r') conj(G r r')`
  have hB' : (Y : ℂ) = ∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r') := by
    have hyy : ∀ n, ((‖y n‖ ^ 2 : ℝ) : ℂ) = ∑ r ∈ R, ∑ r' ∈ R,
        x r * starRingEnd ℂ (x r') * (starRingEnd ℂ (v r n) * v r' n) := by
      intro n
      rw [hnorm2, hy]
      simp only [map_sum, map_mul, Finset.sum_mul_sum, Complex.conj_conj]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
    have hconjG : ∀ r r', starRingEnd ℂ (G r r') = ∑ n ∈ s, starRingEnd ℂ (v r n) * v r' n := by
      intro r r'
      simp only [hG, map_sum, map_mul, Complex.conj_conj]
    rw [hY, Complex.ofReal_sum]
    simp only [hyy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [hconjG, Finset.mul_sum]
  -- Step C: `Y ≤ Δ S` by the Schur test
  have hC : Y ≤ Δ * S := by
    have hZ : Y = (∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r')).re := by
      rw [← hB']; simp
    have hschur := T12_schur R (fun r r' => ‖G r r'‖) Δ (fun _ _ => norm_nonneg _) hsymm
      (fun r hr => hΔ r hr) (fun r => ‖x r‖)
    have hnorm : ‖∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r')‖
        ≤ ∑ r ∈ R, ∑ r' ∈ R, ‖x r‖ * ‖x r'‖ * ‖G r r'‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r' _ => by simp)))
    have hS' : S = ∑ r ∈ R, ‖x r‖ ^ 2 := rfl
    rw [hZ]
    exact (Complex.re_le_norm _).trans (hnorm.trans (by rw [hS']; exact hschur))
  -- Step D: `S ≤ ∑ ‖b n‖ ‖y n‖`
  have hD : S ≤ ∑ n ∈ s, ‖b n‖ * ‖y n‖ := by
    have h1 : S = (∑ n ∈ s, starRingEnd ℂ (b n) * y n).re := by
      rw [← hA]; simp
    rw [h1]
    exact (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ => by simp))
  -- Step E: Cauchy-Schwarz, then solve `S² ≤ B Δ S`
  have hE : (∑ n ∈ s, ‖b n‖ * ‖y n‖) ^ 2 ≤ B * Y :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖b n‖) (fun n => ‖y n‖)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hSS : S ^ 2 ≤ B * Y := le_trans (pow_le_pow_left₀ hS0 hD 2) hE
  have hBY : B * Y ≤ B * (Δ * S) := mul_le_mul_of_nonneg_left hC hB0
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg hΔ0 hB0
  · exact le_of_mul_le_mul_right (by nlinarith) h

end E424
