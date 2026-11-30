module

public import E424.MacroRigidity.Basic
public import E424.Setup
public import E424.Calc

@[expose] public section

/-!
# Section 6: helpers for Lemma 27 (macroscopic rigidity)

`F_mul_le_of_not_bad` is the pointwise step of Lemma 27 (i). The other statements are the
analytic inputs of the proof, stated but not yet proved.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Pointwise step of Lemma 27 (i). For `s ∈ A` with `9 ∤ s`, if `3n ∉ E_3` and `z ∉ G_3`
then `F (s z) ≤ F z`, where `n = s z`. -/
theorem F_mul_le_of_not_bad {s z : ℕ} (hs : s ∈ A) (hs9 : s % 9 ≠ 0) (hz : 1 ≤ z)
    (h3 : 3 * (s * z) ∉ Es 3) (hG : z ∉ G3) : F (s * z) ≤ F z := by
  by_cases hU : 3 * (s * z) ∈ U
  · have hfix : f (3 * (s * z)) = f (3 * (3 * (s * z)) - 1) := by
      by_contra hne
      exact h3 ⟨hU, hne⟩
    have h9U : 9 * z ∈ U := ⟨by omega, by omega⟩
    have hsne : s ≠ 9 * z := by
      intro h
      apply hs9
      rw [h]
      exact Nat.mul_mod_right 9 z
    have e1 : 3 * (3 * (s * z)) - 1 = s * (9 * z) - 1 := by
      rw [show 3 * (3 * (s * z)) = s * (9 * z) by ring]
    have hL4 : f (s * (9 * z) - 1) ≤ f (9 * z) := L4 hs h9U hsne
    have hFz : F (3 * z) = F z := by
      by_contra h
      exact hG h
    calc F (s * z) = f (3 * (s * z)) := rfl
      _ = f (3 * (3 * (s * z)) - 1) := hfix
      _ = f (s * (9 * z) - 1) := by rw [e1]
      _ ≤ f (9 * z) := hL4
      _ = F (3 * z) := by unfold F; rw [show 3 * (3 * z) = 9 * z by ring]
      _ = F z := hFz
  · have h0 : F (s * z) = 0 := by
      unfold F
      exact f_eq_zero_of_not_U hU
    rw [h0]
    exact F_nonneg z

/-- Family-sum identity: `E_W ∑_{s ∣ n} G(n/s) = ∑_s (1/s) E_{W/s} G`. Exact, no error term. -/
theorem E_family_eq (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s) (G : ℕ → ℝ) :
    W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E G := by
  unfold Win.E
  rw [L17_family W hlo.le hhi S hS fun _ => G, sum_div]
  refine sum_congr rfl fun s hs => ?_
  have : (s : ℝ) ≠ 0 := by have := hS s hs; positivity
  rw [Win.len_div this]; ring

/-- Lemma 27 (step (c)): moving the window by `c` in log-scale changes `E_W G` by at most
`(2 log c + 4c/lo) / len`, for `0 ≤ G ≤ 1`. Used for `W/s` versus `W/Y`. -/
theorem E_div_diff (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (hL : 0 < W.len)
    (c : ℝ) (hc : 1 ≤ c) (G : ℕ → ℝ) (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |(W.div c).E G - W.E G| ≤ (2 * Real.log c + 4 * c / W.lo) / W.len := by
  have hc0 : 0 < c := by linarith
  have h := L17_div W hlo hhi c hc G h0 h1
  have hlg : 0 ≤ Real.log c := Real.log_nonneg hc
  unfold Win.E
  rw [Win.len_div hc0.ne', ← sub_div, abs_div, abs_of_pos hL]
  refine div_le_div_of_nonneg_right (h.trans ?_) hL.le
  have : c / W.lo ≤ 4 * c / W.lo := by gcongr; linarith
  linarith

end E424
