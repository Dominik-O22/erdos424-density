module

public import Mathlib

@[expose] public section

/-!
# Lemma 34, auxiliary: exponent bookkeeping for the high band

For `lo` large and a dyadic scale `N ∈ [4 lo, lo^1.01]` and a family element `s ∈ [lo^0.45, lo^0.4545]`,
the frequency level `Y = N / s` lies in `[lo^0.5455, lo^0.56]`, and every hypothesis of L33 and L31 used
in `L34` follows from these two bounds. Everything here is a fact about real powers of `lo`.
-/

set_option linter.style.header false
open Filter

namespace E424

/-- The level `Y = N / s` of a dyadic scale `N` and an element `s` of the macroscopic family. -/
lemma level_bounds {lo N s : ℝ} (hlo : 1 ≤ lo) (hN1 : 4 * lo ≤ N) (hN2 : N ≤ lo ^ (1.01 : ℝ))
    (hs1 : lo ^ (0.45 : ℝ) ≤ s) (hs2 : s ≤ lo ^ (0.4545 : ℝ)) :
    lo ^ (0.5455 : ℝ) ≤ N / s ∧ N / s ≤ lo ^ (0.56 : ℝ) := by
  have hlo0 : 0 < lo := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hlo0 _) hs1
  have split1 : lo ^ (0.4545 : ℝ) * lo ^ (0.5455 : ℝ) = lo := by
    rw [← Real.rpow_add hlo0]; norm_num
  have split2 : lo ^ (0.45 : ℝ) * lo ^ (0.56 : ℝ) = lo ^ (1.01 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  constructor
  · rw [le_div_iff₀ hs0]
    calc lo ^ (0.5455 : ℝ) * s ≤ lo ^ (0.5455 : ℝ) * lo ^ (0.4545 : ℝ) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = lo := by rw [mul_comm, split1]
      _ ≤ N := by linarith
  · rw [div_le_iff₀ hs0]
    calc N ≤ lo ^ (1.01 : ℝ) := hN2
      _ = lo ^ (0.45 : ℝ) * lo ^ (0.56 : ℝ) := split2.symm
      _ ≤ s * lo ^ (0.56 : ℝ) := mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ = lo ^ (0.56 : ℝ) * s := by ring

/-- All the exponent inequalities used by L34 at a level `Y = N / s` in the range of `level_bounds`. -/
lemma range_facts {lo N Y : ℝ} (hlo : 1 ≤ lo) (hN1 : 4 * lo ≤ N) (hN2 : N ≤ lo ^ (1.01 : ℝ))
    (hY1 : lo ^ (0.5455 : ℝ) ≤ Y) (hY2 : Y ≤ lo ^ (0.56 : ℝ))
    (e2 : 2 ≤ lo ^ (0.0032 : ℝ)) (e4 : 2 ≤ lo ^ (0.00463 : ℝ)) :
    Y ^ (1.03 : ℝ) + 1 ≤ N ^ (0.58 : ℝ) ∧ N + 1 ≤ Y ^ (1.86 : ℝ) ∧
      N ^ (0.006 : ℝ) ≤ Y ^ (0.012 : ℝ) ∧ Y ^ (-0.003 : ℝ) ≤ (lo ^ (0.0015 : ℝ))⁻¹ := by
  have hlo0 : 0 < lo := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hlo0 _) hY1
  have hN0 : 0 < N := by linarith
  have one_le_lo : ∀ a : ℝ, 0 ≤ a → 1 ≤ lo ^ a := fun a ha => Real.one_le_rpow hlo ha
  have hlo_le_N : lo ≤ N := by linarith
  -- (a) `Y^1.03 + 1 ≤ N^0.58`
  have hA1 : Y ^ (1.03 : ℝ) ≤ lo ^ (0.5768 : ℝ) := by
    calc Y ^ (1.03 : ℝ) ≤ (lo ^ (0.56 : ℝ)) ^ (1.03 : ℝ) :=
          Real.rpow_le_rpow hY0.le hY2 (by norm_num)
      _ = lo ^ (0.5768 : ℝ) := by rw [← Real.rpow_mul hlo0.le]; norm_num
  have hA2 : lo ^ (0.58 : ℝ) ≤ N ^ (0.58 : ℝ) :=
    Real.rpow_le_rpow hlo0.le hlo_le_N (by norm_num)
  have hA3 : lo ^ (0.58 : ℝ) = lo ^ (0.5768 : ℝ) * lo ^ (0.0032 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have hA4 : 1 ≤ lo ^ (0.5768 : ℝ) := one_le_lo _ (by norm_num)
  have hA : Y ^ (1.03 : ℝ) + 1 ≤ N ^ (0.58 : ℝ) := by
    have : lo ^ (0.5768 : ℝ) + 1 ≤ lo ^ (0.58 : ℝ) := by
      rw [hA3]; nlinarith
    linarith
  -- (b) `N + 1 ≤ Y^1.86`
  have hB1 : (lo ^ (0.5455 : ℝ)) ^ (1.86 : ℝ) ≤ Y ^ (1.86 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hlo0.le _) hY1 (by norm_num)
  have hB2 : (lo ^ (0.5455 : ℝ)) ^ (1.86 : ℝ) = lo ^ (1.01463 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hB3 : lo ^ (1.01 : ℝ) * lo ^ (0.00463 : ℝ) = lo ^ (1.01463 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have hB : N + 1 ≤ Y ^ (1.86 : ℝ) := by
    have h1 : N + 1 ≤ 2 * lo ^ (1.01 : ℝ) := by linarith
    have h2 : 2 * lo ^ (1.01 : ℝ) ≤ lo ^ (1.01 : ℝ) * lo ^ (0.00463 : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos hlo0 (1.01 : ℝ)]
    linarith
  -- (c) `N^0.006 ≤ Y^0.012`
  have hC1 : N ^ (0.006 : ℝ) ≤ (lo ^ (1.01 : ℝ)) ^ (0.006 : ℝ) :=
    Real.rpow_le_rpow hN0.le hN2 (by norm_num)
  have hC2 : (lo ^ (1.01 : ℝ)) ^ (0.006 : ℝ) = lo ^ (0.00606 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hC3 : (lo ^ (0.5455 : ℝ)) ^ (0.012 : ℝ) = lo ^ (0.006546 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hC4 : Y ^ (0.012 : ℝ) ≥ (lo ^ (0.5455 : ℝ)) ^ (0.012 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hlo0.le _) hY1 (by norm_num)
  have hC5 : lo ^ (0.00606 : ℝ) ≤ lo ^ (0.006546 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by norm_num)
  have hC : N ^ (0.006 : ℝ) ≤ Y ^ (0.012 : ℝ) := by linarith
  -- (d) `Y^(-0.003) ≤ (lo^0.0015)⁻¹`
  have hD1 : Y ^ (-0.003 : ℝ) ≤ (lo ^ (0.5455 : ℝ)) ^ (-0.003 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlo0 _) hY1 (by norm_num)
  have hD2 : (lo ^ (0.5455 : ℝ)) ^ (-0.003 : ℝ) = lo ^ (-0.0016365 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hD3 : lo ^ (-0.0016365 : ℝ) ≤ lo ^ (-0.0015 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by norm_num)
  have hD4 : lo ^ (-0.0015 : ℝ) = (lo ^ (0.0015 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hlo0.le]
  exact ⟨hA, hB, hC, by linarith⟩

/-- Eventually in `lo`: every largeness condition of L34 holds. -/
lemma asym_eventually (C e Y0 ND N31 : ℝ) :
    ∀ᶠ lo : ℝ in atTop, N31 ≤ lo ∧ 3 ≤ lo ∧ max (max Y0 ND) 3 ≤ lo ^ (0.5455 : ℝ) ∧
      2 ≤ lo ^ (0.0032 : ℝ) ∧ 2 ≤ lo ^ (0.00463 : ℝ) ∧ 16 * C / e ≤ lo ^ (0.0015 : ℝ) ∧
      32 * C / e + 2 ≤ Real.log lo := by
  filter_upwards [eventually_ge_atTop N31, eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.5455)).eventually_ge_atTop (max (max Y0 ND) 3),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0032)).eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.00463)).eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0015)).eventually_ge_atTop (16 * C / e),
    Real.tendsto_log_atTop.eventually_ge_atTop (32 * C / e + 2)] with lo h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end E424
