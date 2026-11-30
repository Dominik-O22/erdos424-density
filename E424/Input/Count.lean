module

public import E424.Input.Leaves

@[expose] public section

/-!
# Input, part 8: many maps of one slope
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

/-- `ν` is within `B` of `m (24, 27, 12, 2)`. -/
def Near (B m : ℕ) (ν : Ex) : Prop :=
  (ν.e2 ≤ 24 * m + B ∧ 24 * m ≤ ν.e2 + B) ∧ (ν.e3 ≤ 27 * m + B ∧ 27 * m ≤ ν.e3 + B) ∧
  (ν.e5 ≤ 12 * m + B ∧ 12 * m ≤ ν.e5 + B) ∧ (ν.e7 ≤ 2 * m + B ∧ 2 * m ≤ ν.e7 + B)

/-- Small imbalance and the right clock force `ν` to be near the target. -/
theorem near_of_g {R m : ℕ} {ν : Ex} (hm : 65 * m ≤ ν.om) (hm' : ν.om ≤ 65 * m + 1)
    (hg : ∀ κ, g κ ν ≤ R) : Near (R + 1) m ν := by
  have a0 : h1 ν ≤ R := hg 0
  have a1 : -h1 ν ≤ R := hg 1
  have a2 : h2 ν ≤ R := hg 2
  have a3 : -h2 ν ≤ R := hg 3
  have a4 : h3 ν ≤ R := hg 4
  have a5 : -h3 ν ≤ R := hg 5
  simp only [h1, h2, h3] at a0 a1 a2 a3 a4 a5
  simp only [Ex.om] at hm hm'
  unfold Near
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- The box of `Near`. -/
def box (B m : ℕ) : Finset Ex :=
  ((range (2 * B + 1) ×ˢ range (2 * B + 1)) ×ˢ (range (2 * B + 1) ×ˢ range (2 * B + 1))).image
    fun t => ⟨24 * m + B - t.1.1, 27 * m + B - t.1.2, 12 * m + B - t.2.1, 2 * m + B - t.2.2⟩

theorem mem_box {B m : ℕ} {ν : Ex} (h : Near B m ν) : ν ∈ box B m := by
  unfold Near at h
  refine mem_image.2 ⟨((24 * m + B - ν.e2, 27 * m + B - ν.e3), (12 * m + B - ν.e5, 2 * m + B - ν.e7)),
    ?_, ?_⟩
  · simp only [mem_product, mem_range]; omega
  · ext <;> simp only <;> omega

theorem card_box (B m : ℕ) : (box B m).card ≤ (2 * B + 1) ^ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_product, card_range]
  ring

/-- The total expected potential is bounded, uniformly in the clock. -/
theorem vbound : ∃ W : ℝ, 0 < W ∧ ∀ L : ℕ,
    ∑ l ∈ leaves L L ⟨0, 0, 0, 0⟩ 3, 1 / (l.1.slope : ℝ) * V l.1 l.2 ≤ W := by
  refine ⟨V ⟨0, 0, 0, 0⟩ 3 + c0 * (1 - lam)⁻¹ + 1, ?_, fun L => ?_⟩
  · have := V_nonneg ⟨0, 0, 0, 0⟩ 3
    have := c0_nonneg
    have : 0 < (1 - lam)⁻¹ := inv_pos.2 (by linarith [lam_lt])
    positivity
  · have h := vmass L L ⟨0, 0, 0, 0⟩ 3 (by norm_num [Alive]) (by simp [Ex.om])
    simp only [Ex.om, Ex.slope, pow_zero, mul_one, Nat.cast_one, add_zero, Nat.sub_zero] at h
    refine h.trans ?_
    have h1 : lam ^ L ≤ 1 := pow_le_one₀ lam_pos.le lam_lt.le
    have h2 : ∑ i ∈ range L, lam ^ i ≤ (1 - lam)⁻¹ := by
      rw [← tsum_geometric_of_lt_one lam_pos.le lam_lt]
      exact (summable_geometric_of_lt_one lam_pos.le lam_lt).sum_le_tsum _
        fun i _ => pow_nonneg lam_pos.le i
    have h3 := mul_le_mul_of_nonneg_right h1 (V_nonneg ⟨0, 0, 0, 0⟩ 3)
    have h4 := mul_le_mul_of_nonneg_left h2 c0_nonneg
    linarith

/-- **Many maps of one slope.** -/
theorem exists_dense : ∃ B : ℕ, 1 ≤ B ∧ ∃ κ > (0 : ℝ), ∀ m : ℕ, ∃ ν : Ex, Near B m ν ∧
    ∃ S : Finset ℕ, κ * ν.slope ≤ S.card ∧ ∀ c ∈ S, IsMap ν.slope c := by
  classical
  obtain ⟨W, hW, hvb⟩ := vbound
  -- `z ^ t ≤ 2 W` forces `t ≤ R`
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (2 * W) one_lt_z
  refine ⟨R + 1, by omega, 1 / (72 * (2 * (R + 1 : ℕ) + 1 : ℕ) ^ 4), by positivity, fun m => ?_⟩
  set T := leaves (65 * m) (65 * m) ⟨0, 0, 0, 0⟩ 3 with hT
  have hval : ∀ l ∈ T, Alive (l.2 % 36) ∧ IsMap l.1.slope (l.2 / 36) := fun l hl =>
    leaves_valid _ _ _ _ (by norm_num [Alive]) (by simpa [Ex.slope] using IsMap.one) hl
  have hom : ∀ l ∈ T, 65 * m ≤ l.1.om ∧ l.1.om ≤ 65 * m + 1 := fun l hl =>
    leaves_om _ _ _ _ (by simp [Ex.om]) (by simp [Ex.om]) hl
  have hmass : ∑ l ∈ T, 1 / (l.1.slope : ℝ) = 1 := by
    have h := mass (65 * m) (65 * m) ⟨0, 0, 0, 0⟩ 3
    simpa only [Ex.slope, pow_zero, mul_one, Nat.cast_one] using h
  have hsp : ∀ ν : Ex, (0 : ℝ) < ν.slope := fun ν => by exact_mod_cast slope_pos ν
  -- Markov: the leaves with `V ≤ 2 W` carry half of the mass
  set T' := T.filter fun l => V l.1 l.2 ≤ 2 * W with hT'
  have hhalf : 1 / 2 ≤ ∑ l ∈ T', 1 / (l.1.slope : ℝ) := by
    have h1 := sum_filter_add_sum_filter_not T (fun l => V l.1 l.2 ≤ 2 * W)
      fun l => 1 / (l.1.slope : ℝ)
    have h2 : ∑ l ∈ T.filter (fun l => ¬ V l.1 l.2 ≤ 2 * W), 1 / (l.1.slope : ℝ) ≤ 1 / 2 := by
      have h3 : 2 * W * ∑ l ∈ T.filter (fun l => ¬ V l.1 l.2 ≤ 2 * W), 1 / (l.1.slope : ℝ) ≤ W := by
        refine le_trans ?_ (hvb (65 * m))
        rw [mul_sum]
        refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun l _ _ =>
            mul_nonneg (one_div_nonneg.2 (hsp l.1).le) (V_nonneg _ _))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hl).2).le
          (one_div_nonneg.2 (hsp l.1).le)
      rw [← not_lt]
      intro h
      nlinarith
    linarith
  have hnear : ∀ l ∈ T', Near (R + 1) m l.1 := by
    intro l hl
    obtain ⟨hl, hlV⟩ := mem_filter.1 hl
    refine near_of_g (hom l hl).1 (hom l hl).2 fun κ => ?_
    have h := ((le_V (hval l hl).1 κ).trans hlV).trans_lt hR
    rw [← zpow_natCast] at h
    exact ((zpow_lt_zpow_iff_right₀ one_lt_z).1 h).le
  -- pigeonhole over the box
  have hmaps : ∀ l ∈ T', l.1 ∈ box (R + 1) m := fun l hl => mem_box (hnear l hl)
  have hcard : ((box (R + 1) m).card : ℝ) ≤ ((2 * (R + 1) + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast card_box (R + 1) m
  set P : ℝ := ((2 * (R + 1) + 1 : ℕ) : ℝ) ^ 4 with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨ν, hν, hpig⟩ : ∃ ν ∈ box (R + 1) m,
      1 / (2 * P) ≤ ∑ l ∈ T' with l.1 = ν, 1 / (l.1.slope : ℝ) := by
    by_contra hcon
    push Not at hcon
    rw [← sum_fiberwise_of_maps_to hmaps] at hhalf
    have hne : (box (R + 1) m).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hhalf
      linarith
    have h1 := sum_lt_sum_of_nonempty hne hcon
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((box (R + 1) m).card : ℝ) * (1 / (2 * P)) ≤ P * (1 / (2 * P)) := by gcongr
    have h3 : P * (1 / (2 * P)) = 1 / 2 := by field_simp
    linarith
  have hfib : ∑ l ∈ T' with l.1 = ν, 1 / (l.1.slope : ℝ) =
      ((T'.filter fun l => l.1 = ν).card : ℝ) * (1 / ν.slope) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]
  set T₂ := T'.filter fun l => l.1 = ν with hT₂
  have hbig : 1 / (2 * P) * ν.slope ≤ T₂.card := by
    rw [hfib, mul_one_div, le_div_iff₀ (hsp ν)] at hpig
    exact hpig
  have hne : T₂.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < T₂.card := lt_of_lt_of_le (mul_pos (by positivity) (hsp ν)) hbig
    exact_mod_cast this
  have hmem : ∀ l ∈ T₂, l ∈ T ∧ l ∈ T' ∧ l.1 = ν := fun l hl =>
    ⟨(mem_filter.1 (mem_filter.1 hl).1).1, (mem_filter.1 hl).1, (mem_filter.1 hl).2⟩
  refine ⟨ν, ?_, T₂.image fun l => l.2 / 36, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hne
    rw [← (hmem l hl).2.2]
    exact hnear l (hmem l hl).2.1
  · -- at most 36 leaves share an offset
    have h36 : T₂.card ≤ 36 * (T₂.image fun l => l.2 / 36).card := by
      refine card_le_mul_card_image _ _ fun c _ => ?_
      refine (card_le_card_of_injOn (fun l => l.2 % 36) (t := range 36)
        (fun l _ => by simp [Nat.mod_lt]) ?_).trans (card_range 36).le
      intro l hl l' hl' h
      rw [mem_coe, mem_filter] at hl hl'
      refine Prod.ext ((hmem l hl.1).2.2.trans (hmem l' hl'.1).2.2.symm) ?_
      have h1 := hl.2
      have h2 := hl'.2
      simp only at h h1 h2
      omega
    have h36' : (T₂.card : ℝ) ≤ 36 * (T₂.image fun l => l.2 / 36).card := by exact_mod_cast h36
    have e : 1 / (72 * P) * ν.slope = 1 / (2 * P) * ν.slope / 36 := by field_simp; ring
    rw [e, div_le_iff₀ (by norm_num)]
    linarith
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
    have := (hval l (hmem l hl).1).2
    rwa [(hmem l hl).2.2] at this

end E424.Inp
