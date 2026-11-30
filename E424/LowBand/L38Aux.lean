module

public import E424.LowBand.Defs

@[expose] public section

/-!
# Lemma 38: helpers

`exp_facts`: elementary exponential bounds for small `lam`.
`card_mul_le_volume`: `#H` disjoint cells of length `lam` inside a compact `U` give `#H * lam ≤ volume U`.
`Xlen_nonneg`, `dq_nonneg`: `Xlen ≥ 0` makes `dq` nonnegative.
`Y5_eq_rpow`, `Qs_Wy`: `W.lo = Y5^(5/2)` and `Qs (Wy W).lo = Y5^0.885`, with `Y5 = lo^0.4`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

lemma exp_facts {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    2 * lam ≤ Real.exp (2 * lam) - 1 ∧ Real.exp (2 * lam) - 1 ≤ 4 * lam ∧
      1 / 2 ≤ Real.exp (-lam) := by
  have hlo := Real.add_one_le_exp (2 * lam)
  have hup := Real.abs_exp_sub_one_sub_id_le (x := 2 * lam)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hneg := Real.add_one_le_exp (-lam)
  refine ⟨by linarith, ?_, by linarith⟩
  have := (abs_le.1 hup).2
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `#H` cells `[ell + k lam, ell + (k+1) lam)` (`k ∈ H`) inside a compact `U` have total length
`#H * lam ≤ volume U`. -/
lemma card_mul_le_volume {U : Set ℝ} (hU : IsCompact U) {ell lam : ℝ} (hlam : 0 < lam)
    {H : Finset ℕ} (hsub : ∀ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam) ⊆ U) :
    (H.card : ℝ) * lam ≤ (volume U).toReal := by
  have key : ∀ a b : ℕ, a < b →
      Disjoint (Set.Ico (ell + a * lam) (ell + (a + 1) * lam))
        (Set.Ico (ell + b * lam) (ell + (b + 1) * lam)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro u hu hu'
    have h1 : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
    have h2 : ((a : ℝ) + 1) * lam ≤ b * lam := mul_le_mul_of_nonneg_right h1 hlam.le
    have := hu.2
    have := hu'.1
    linarith
  have hdisj : (H : Set ℕ).PairwiseDisjoint
      (fun k : ℕ => Set.Ico (ell + k * lam) (ell + (k + 1) * lam)) := by
    intro a _ b _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hcell : ∀ k : ℕ, (volume (Set.Ico (ell + k * lam) (ell + (k + 1) * lam))).toReal = lam := by
    intro k
    have e : (ell + ((k : ℝ) + 1) * lam) - (ell + k * lam) = lam := by ring
    rw [Real.volume_Ico, e, ENNReal.toReal_ofReal hlam.le]
  have hunion : (volume (⋃ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam))).toReal
      = (H.card : ℝ) * lam := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico),
      ENNReal.toReal_sum (fun k _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
      Finset.sum_congr rfl (fun k _ => hcell k), Finset.sum_const, nsmul_eq_mul]
  have hle : volume (⋃ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam)) ≤ volume U :=
    measure_mono (Set.iUnion₂_subset fun k hk => hsub k hk)
  rw [← hunion]
  exact ENNReal.toReal_mono hU.measure_lt_top.ne hle

/-- `Xlen ≥ 0` when `log lo ≥ 8/η`, since `Lt ≤ η log lo / 10`. -/
lemma Xlen_nonneg {W : Win} {η τ N : ℝ} (hW : W.Adm η N) (hη : 0 < η)
    (hτη : τ ≤ η / 4) (hlog : 8 / η ≤ Real.log W.lo) : 0 ≤ Xlen W τ := by
  have hL : 0 ≤ Real.log W.lo := le_trans (by positivity) hlog
  have h8 : 8 ≤ η * Real.log W.lo := by
    rw [div_le_iff₀ hη] at hlog
    linarith
  have hm : τ * (0.4 * Real.log W.lo) ≤ η / 4 * (0.4 * Real.log W.lo) :=
    mul_le_mul_of_nonneg_right hτη (by positivity)
  have hle := hW.le_len
  unfold Xlen Lt ell
  nlinarith

/-- `dq` is nonnegative when `Xlen ≥ 0`. -/
lemma dq_nonneg {W : Win} {τ : ℝ} (hX : 0 ≤ Xlen W τ) (hlo : 0 < W.lo) (hhi : 0 < W.hi)
    (u : ℝ) : 0 ≤ dq W τ u := by
  unfold dq
  refine div_nonneg (intervalIntegral.integral_nonneg ?_ (fun x _ => abs_nonneg _)) hX
  have hlen : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi.ne' hlo.ne'
  unfold Xlen at hX
  linarith

/-- `W.lo = Y5^(5/2)`, since `Y5 = lo^(2/5)`. -/
lemma lo_eq_Y5_rpow {W : Win} (hlo : 0 < W.lo) : W.lo = Y5 W ^ (5 / 2 : ℝ) := by
  unfold Y5
  rw [← Real.rpow_mul hlo.le]
  norm_num

/-- `Qs (Wy W).lo = Y5^0.885`: `W.lo / Y5 = Y5^(3/2)` and `Qs` raises it to `0.59`. -/
lemma Qs_Wy {W : Win} (hlo : 0 < W.lo) : Qs (Wy W).lo = Y5 W ^ (0.885 : ℝ) := by
  have hY : 0 < Y5 W := by unfold Y5; positivity
  have h1 : (Wy W).lo = Y5 W ^ (3 / 2 : ℝ) := by
    show W.lo / Y5 W = _
    have e : Y5 W ^ (5 / 2 : ℝ) = Y5 W ^ (3 / 2 : ℝ) * Y5 W := by
      rw [← Real.rpow_add_one hY.ne']
      norm_num
    rw [div_eq_iff hY.ne', lo_eq_Y5_rpow hlo, e]
  unfold Qs
  rw [h1, ← Real.rpow_mul hY.le]
  norm_num

end E424
