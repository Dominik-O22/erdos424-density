module

public import E424.DivisorMoments.L13
public import E424.DivisorMoments.L17Aux

@[expose] public section

/-!
# Section 4 of the outline: L17. Un-normalised window sums, valid on arbitrarily short windows.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 17**, exact dilation by `s`. -/
theorem L17_dilate (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 1 ≤ s) (G : ℕ → ℝ) :
    W.sum (fun n => if s ∣ n then G (n / s) else 0) = (W.div s).sum G / s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hhi0 : 0 ≤ W.hi := hlo.trans hhi
  unfold Win.sum
  simp only [ite_div, zero_div]
  rw [← sum_filter, sum_div]
  symm
  refine sum_bij' (fun y _ => s * y) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Win.mem_pts (by simp only [Win.div]; positivity) (by simp only [Win.div]; positivity)] at hy
    simp only [Win.div] at hy
    rw [div_lt_iff₀ hs0, le_div_iff₀ hs0] at hy
    rw [mem_filter, Win.mem_pts hlo hhi0]
    push_cast
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, dvd_mul_right s y⟩
  · intro n hn
    rw [mem_filter, Win.mem_pts hlo hhi0] at hn
    obtain ⟨⟨h1, h2⟩, y, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left y hs]
    rw [Win.mem_pts (by simp only [Win.div]; positivity) (by simp only [Win.div]; positivity)]
    simp only [Win.div]
    rw [div_lt_iff₀ hs0, le_div_iff₀ hs0]
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro y _; exact Nat.mul_div_cancel_left y hs
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro y _
    rw [Nat.mul_div_cancel_left y hs]; push_cast; rw [div_div, mul_comm (s : ℝ)]

/-- **Lemma 17**, exact: divisor sums over a family. -/
theorem L17_family (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s)
    (G : ℕ → ℕ → ℝ) :
    W.sum (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) = ∑ s ∈ S, (W.div s).sum (G s) / s := by
  have : (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) =
      fun n => ∑ s ∈ S, if s ∣ n then G s (n / s) else 0 := by
    funext n; rw [sum_filter]
  rw [this, Win.sum_finset_sum]
  exact sum_congr rfl fun s hs => L17_dilate W hlo hhi (hS s hs) (G s)

/-- **Lemma 17**, change of window under dilation. -/
theorem L17_div (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (c : ℝ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |(W.div c).sum G - W.sum G| ≤ Real.log c + c / W.lo := by
  exact L17Aux.div_bound hlo hhi hc G h0 h1

/-- **Lemma 17**, shifts. -/
theorem L17_shift (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (h : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.sum (fun n => G (n + h)) - W.sum G| ≤ 4 * h * M / W.lo := by
  exact L17Aux.shift_bound (hi := W.hi) hlo h G hG

/-- **Lemma 17**, preimage under multiplication. -/
theorem L17_mul (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    W.sum (fun n => G (c * n)) ≤ c * (W.sum G + Real.log c + 1 / W.lo) := by
  have h := L17Aux.mul_bound (hi := W.hi) hlo hhi c hc G h0 h1
  calc W.sum (fun n => G (c * n)) ≤ (c : ℝ) * (W.sum G + (Real.log c + 1 / W.lo)) := h
    _ = (c : ℝ) * (W.sum G + Real.log c + 1 / W.lo) := by ring

end E424
