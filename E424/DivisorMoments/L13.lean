module

public import E424.Setup
public import E424.DivisorMoments.L13Aux

@[expose] public section

/-!
# Section 4 of the outline: L13. Un-normalised window sums, valid on arbitrarily short windows.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 13.** Log-count of a residue class. -/
theorem L13 (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (D r : ℕ) (hD : 0 < D) :
    |W.sum (fun n => ind (n ≡ r [MOD D])) - W.len / D| ≤ 1 / W.lo :=
  L13Aux.main_bound hlo hhi hD r

theorem sum_one_le (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) :
    |W.sum (fun _ => 1) - W.len| ≤ 1 / W.lo := by
  have h := L13 W hlo hhi 1 0 one_pos
  have h1 : (fun n : ℕ => ind (n ≡ 0 [MOD 1])) = fun _ => 1 := by
    funext n; exact ind_true (Nat.modEq_one)
  rw [h1] at h
  simpa using h

/-- `W.sum g ≤ c (len + 1/lo)` when `g ≤ c`. -/
theorem sum_le_const (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n ∈ W.pts, g n ≤ c) : W.sum g ≤ c * (W.len + 1 / W.lo) := by
  have h1 := (abs_le.mp (sum_one_le W hlo hhi)).2
  calc W.sum g ≤ W.sum fun _ => c * 1 := Win.sum_mono fun n hn => by rw [mul_one]; exact h n hn
    _ = c * W.sum fun _ => 1 := Win.sum_const_mul c
    _ ≤ _ := by gcongr; linarith

theorem E_le_const {η N : ℝ} (hη : 0 < η) {W : Win} (hW : W.Adm η N) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n ∈ W.pts, g n ≤ c) : W.E g ≤ c * (1 + 1 / (W.len * W.lo)) := by
  have hL := hW.len_pos hη
  have := sum_le_const W hW.lo_pos hW.lo_lt.le hc h
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine this.trans (le_of_eq ?_)
  have := hW.lo_pos
  field_simp

end E424
