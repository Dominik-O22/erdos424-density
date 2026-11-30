module

public import E424.Input.Drift

@[expose] public section

/-!
# Input, part 7: the stopped tree
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

/-- A leaf lies in the interval of its root. -/
theorem leaves_interval (L n : ℕ) (ν : Ex) (N : ℕ) {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) :
    N * l.1.slope ≤ l.2 * ν.slope ∧ l.2 * ν.slope < (N + 1) * l.1.slope := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (slope_pos _)⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (slope_pos _)⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        rw [mem_range] at hr
        have h := ih _ _ hl
        rw [slope_mul _ (act_letter _ _)] at h
        set a := act ν (N % 36)
        have hp := slope_pos l.1
        have ha : 0 < a := by have := (act_letter ν (N % 36)).two_le; omega
        have hr' : r + 1 ≤ a := hr
        constructor
        · refine Nat.le_of_mul_le_mul_left ?_ ha
          calc a * (N * l.1.slope) ≤ (a * N + r) * l.1.slope := by nlinarith
            _ ≤ l.2 * (a * ν.slope) := h.1
            _ = a * (l.2 * ν.slope) := by ring
        · refine Nat.lt_of_mul_lt_mul_left (a := a) ?_
          calc a * (l.2 * ν.slope) = l.2 * (a * ν.slope) := by ring
            _ < (a * N + r + 1) * l.1.slope := h.2
            _ ≤ a * ((N + 1) * l.1.slope) := by nlinarith

/-- Subtrees of different children are disjoint. -/
theorem leaves_disj (L n : ℕ) (ν : Ex) (N a : ℕ) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (leaves L n ν (a * N + r)) (leaves L n ν (a * N + s)) := by
  rw [Finset.disjoint_left]
  intro l hr hs
  have h1 := leaves_interval L n _ _ hr
  have h2 := leaves_interval L n _ _ hs
  have h3 := Nat.lt_of_mul_lt_mul_right (h1.1.trans_lt h2.2)
  have h4 := Nat.lt_of_mul_lt_mul_right (h2.1.trans_lt h1.2)
  omega

/-- Sums over a subdivided node. -/
theorem sum_leaves_succ (L n : ℕ) {ν : Ex} (N : ℕ) (hL : ¬ L ≤ ν.om) (Φ : Ex × ℕ → ℝ) :
    ∑ l ∈ leaves L (n + 1) ν N, Φ l = ∑ r ∈ range (act ν (N % 36)),
      ∑ l ∈ leaves L n (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r), Φ l := by
  rw [leaves, if_neg hL, sum_biUnion]
  intro r _ s _ hrs
  exact leaves_disj _ _ _ _ _ hrs

/-- Total mass is conserved. -/
theorem mass (L n : ℕ) (ν : Ex) (N : ℕ) :
    ∑ l ∈ leaves L n ν N, (ν.slope : ℝ) / l.1.slope = 1 := by
  have h0 : (ν.slope : ℝ) ≠ 0 := by exact_mod_cast (slope_pos ν).ne'
  induction n generalizing ν N with
  | zero => rw [leaves, sum_singleton, div_self h0]
  | succ n ih =>
      by_cases hL : L ≤ ν.om
      · rw [leaves, if_pos hL, sum_singleton, div_self h0]
      rw [sum_leaves_succ L n N hL]
      have hl := act_letter ν (N % 36)
      set a := act ν (N % 36)
      have ha : (a : ℝ) ≠ 0 := by have := hl.two_le; exact_mod_cast (by omega : a ≠ 0)
      have hs : ((ν.mul a).slope : ℝ) = a * ν.slope := by exact_mod_cast slope_mul ν hl
      have hr : ∀ r ∈ range a, ∑ l ∈ leaves L n (ν.mul a) (a * N + r),
          (ν.slope : ℝ) / l.1.slope = 1 / a := by
        intro r _
        rw [← ih (ν.mul a) (a * N + r) (by rw [hs]; positivity), sum_div]
        refine sum_congr rfl fun l _ => ?_
        rw [hs]
        field_simp
      rw [sum_congr rfl hr, sum_const, card_range, nsmul_eq_mul]
      field_simp

/-- Expected potential at the leaves. -/
theorem vmass (L n : ℕ) (ν : Ex) (N : ℕ) (hN : Alive (N % 36)) (hn : L ≤ ν.om + n) :
    ∑ l ∈ leaves L n ν N, (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
      lam ^ (L - ν.om) * V ν N + c0 * ∑ i ∈ range (L - ν.om), lam ^ i := by
  have h0 : (ν.slope : ℝ) ≠ 0 := by exact_mod_cast (slope_pos ν).ne'
  have hstop : L ≤ ν.om → ∑ l ∈ ({(ν, N)} : Finset (Ex × ℕ)), (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
      lam ^ (L - ν.om) * V ν N + c0 * ∑ i ∈ range (L - ν.om), lam ^ i := by
    intro h
    rw [sum_singleton, div_self h0, Nat.sub_eq_zero_of_le h]
    simp
  induction n generalizing ν N with
  | zero => rw [leaves]; exact hstop (by simpa using hn)
  | succ n ih =>
      by_cases hL : L ≤ ν.om
      · rw [leaves, if_pos hL]; exact hstop hL
      rw [sum_leaves_succ L n N hL]
      have hl := act_letter ν (N % 36)
      have hom := om_mul ν hl
      have hd := drift (ν := ν) hN
      have hch := fun r (hr : r < act ν (N % 36)) => child_alive hN hr
      set a := act ν (N % 36)
      have ha : (0 : ℝ) < a := by have := hl.two_le; exact_mod_cast (by omega : 0 < a)
      have hs : ((ν.mul a).slope : ℝ) = a * ν.slope := by exact_mod_cast slope_mul ν hl
      have hell : 1 ≤ ell a := by unfold ell; split_ifs <;> omega
      have hl0 := lam_pos
      have hl1 := lam_lt
      have hc := c0_nonneg
      set m := L - (ν.mul a).om with hm
      have hr : ∀ r ∈ range a, ∑ l ∈ leaves L n (ν.mul a) (a * N + r),
          (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
          1 / a * (lam ^ m * V (ν.mul a) (a * N + r) + c0 * ∑ i ∈ range m, lam ^ i) := by
        intro r hr
        have hs0 : ((ν.mul a).slope : ℝ) ≠ 0 := by rw [hs]; positivity
        have hi := ih (ν.mul a) (a * N + r) (hch r (mem_range.1 hr)) (by omega) hs0 (by
          intro h
          rw [sum_singleton, div_self hs0, Nat.sub_eq_zero_of_le h]
          simp)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (by positivity))
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [hs]
        field_simp
      refine (sum_le_sum hr).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      -- it remains to use the drift inequality
      have h1 : 1 / (a : ℝ) * (lam ^ m * ∑ r ∈ range a, V (ν.mul a) (a * N + r) +
          a * (c0 * ∑ i ∈ range m, lam ^ i)) ≤
          lam ^ m * (lam ^ ell a * V ν N + c0) + c0 * ∑ i ∈ range m, lam ^ i := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha]
        have := mul_le_mul_of_nonneg_left hd (pow_pos lam_pos m).le
        nlinarith
      refine h1.trans ?_
      have hV := V_nonneg ν N
      have hmle : m + 1 ≤ L - ν.om := by omega
      have h2 : lam ^ m * lam ^ ell a * V ν N ≤ lam ^ (L - ν.om) * V ν N := by
        refine mul_le_mul_of_nonneg_right ?_ hV
        rw [← pow_add]
        exact pow_le_pow_of_le_one hl0.le hl1.le (by omega)
      have h3 : lam ^ m + ∑ i ∈ range m, lam ^ i ≤ ∑ i ∈ range (L - ν.om), lam ^ i := by
        rw [add_comm, ← sum_range_succ]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hmle) fun i _ _ => by positivity
      have h4 := mul_le_mul_of_nonneg_left h3 hc
      nlinarith

/-- Leaves are valid nodes. -/
theorem leaves_valid (L n : ℕ) (ν : Ex) (N : ℕ) (hN : Alive (N % 36))
    (hm : IsMap ν.slope (N / 36)) {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) :
    Alive (l.2 % 36) ∧ IsMap l.1.slope (l.2 / 36) := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨hN, hm⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨hN, hm⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        rw [mem_range] at hr
        exact ih _ _ (child_alive hN hr) (child_isMap hN hr hm) hl

/-- Leaves stop at the right time. -/
theorem leaves_om (L n : ℕ) (ν : Ex) (N : ℕ) (hn : L ≤ ν.om + n) (hL : ν.om ≤ L + 1)
    {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) : L ≤ l.1.om ∧ l.1.om ≤ L + 1 := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨by simpa using hn, hL⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL'
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨hL', hL⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        have h := om_mul ν (act_letter ν (N % 36))
        have hell : 1 ≤ ell (act ν (N % 36)) ∧ ell (act ν (N % 36)) ≤ 2 := by
          unfold ell; split_ifs <;> omega
        exact ih _ _ (by omega) (by omega) hl

end E424.Inp
