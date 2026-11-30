module

public import E424.ToolDefs
public import E424.Tools.T9Aux

@[expose] public section

/-!
# Erdős 424: tool T9. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset MeasureTheory intervalIntegral

namespace E424

/-- Telescoping sum: `∑_{k<m} (g k + g (k+1)) = 2 ∑_{k<m} g k + g m - g 0`. -/
lemma sum_adjacent_add (g : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range m, (g k + g (k + 1)) = 2 * ∑ k ∈ range m, g k + g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- **T9**, second order Euler-Maclaurin (any absolute constant; true with `1/12`). -/
theorem T9_euler_maclaurin : ∀ h : ℝ → ℂ, ContDiff ℝ 2 h → HasCompactSupport h →
    ‖∑' n : ℤ, h n - ∫ x, h x‖ ≤ ∫ x, ‖deriv (deriv h) x‖ := by
  intro h hh hcs
  -- support inside `(-R, R)`
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hRr⟩ := exists_nat_gt r
  have hout : ∀ x : ℝ, x ∉ Set.Ioo (-(R : ℝ)) R → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have := hr hxs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at this
    exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = (k : ℝ) - R := ⟨_, fun _ => rfl⟩
  have ha1 : ∀ k, a (k + 1) = a k + 1 := by intro k; rw [ha, ha]; push_cast; ring
  have ha0 : h (a 0) = 0 := hout _ (by rw [ha]; simp)
  have ha2 : h (a (2 * R)) = 0 := hout _ (by rw [ha]; push_cast; intro hx; linarith [hx.2])
  have hA0 : a 0 = -(R : ℝ) := by rw [ha]; simp
  have hA2 : a (2 * R) = (R : ℝ) := by rw [ha]; push_cast; ring
  have hc : Continuous h := hh.continuous
  have hc2 : Continuous (deriv (deriv h)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh)).2.2.continuous_deriv (by norm_num)
  -- the lattice sum is a sum over `range (2R)` of `h (a k)`
  have hsum : ∑' n : ℤ, h n = ∑ k ∈ range (2 * R), h (a k) := by
    rw [tsum_eq_sum (s := Finset.Ico (-(R : ℤ)) R)]
    · apply Finset.sum_nbij' (fun n : ℤ => (n + R).toNat) (fun k : ℕ => (k : ℤ) - R)
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro n hn; rw [Finset.mem_Ico] at hn; omega
      · intro k hk; omega
      · intro n hn
        rw [ha]
        congr 1
        have h1 : (((n + R).toNat : ℕ) : ℤ) = n + R := Int.toNat_of_nonneg (by rw [Finset.mem_Ico] at hn; omega)
        have h2 : (((n + R).toNat : ℕ) : ℝ) = ((n + R : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; push_cast; ring
    · intro n hn
      apply hout
      intro hI
      apply hn
      have h1 : -(R : ℤ) < n := by exact_mod_cast hI.1
      have h2 : n < (R : ℤ) := by exact_mod_cast hI.2
      rw [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
  -- the integral over ℝ is the sum of the unit-interval integrals
  have hI : ∫ x, h x = ∑ k ∈ range (2 * R), ∫ x in a k..a (k + 1), h x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hc.intervalIntegrable _ _),
      hA0, hA2, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hout x ?_).symm
    exact fun hI => hx ⟨hI.1, hI.2.le⟩
  have hpiece : ∀ k ∈ range (2 * R), ‖(h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x‖ ≤
      ∫ x in a k..a (k + 1), ‖deriv (deriv h) x‖ := by
    intro k _
    have := trap_unit_bound h hh (a k)
    rw [← ha1 k] at this
    exact this
  have hS : ∑' n : ℤ, h n - ∫ x, h x =
      ∑ k ∈ range (2 * R), ((h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x) := by
    rw [hsum, hI, Finset.sum_sub_distrib]
    congr 1
    have hT := sum_adjacent_add (fun k => h (a k)) (2 * R)
    rw [ha0, ha2, sub_zero, add_zero] at hT
    rw [← Finset.sum_div, hT]
    ring
  calc ‖∑' n : ℤ, h n - ∫ x, h x‖
      = ‖∑ k ∈ range (2 * R), ((h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x)‖ := by
        rw [hS]
    _ ≤ ∑ k ∈ range (2 * R), ‖(h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (2 * R), ∫ x in a k..a (k + 1), ‖deriv (deriv h) x‖ :=
        sum_le_sum hpiece
    _ = ∫ x in a 0..a (2 * R), ‖deriv (deriv h) x‖ :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc2.norm.intervalIntegrable _ _
    _ = ∫ x in Set.Ioc (-(R : ℝ)) R, ‖deriv (deriv h) x‖ := by
        rw [hA0, hA2, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ ∫ x, ‖deriv (deriv h) x‖ := by
        refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun x => norm_nonneg _)
        exact (hc2.norm.integrable_of_hasCompactSupport (hcs.deriv.deriv.norm))

end E424
