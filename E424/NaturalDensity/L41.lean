module

public import E424.NaturalDensity.L41Aux

@[expose] public section

/-!
# Section 10: Lemma 41, Turán-Kubilius in natural density

For blocks `T = ⋃ S_j`, expand `∑ (rc T n - ms T)²` over pairs `s, t ∈ T`. A pair contributes
`X/lcm(s,t)` up to an error of at most 1, and `∑ 1/lcm(s,t) ≤ ms² + ∑_{gcd>1} gcd/(st)`. Pairs with
`gcd > 1` lie in one block, so the last sum is at most `J · C` by L12(b). The error terms total `O(|T|²) ≤ X`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 41**, Turán-Kubilius in natural density. -/
theorem L41 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ X : ℝ, 1 ≤ X →
    (∀ s ∈ T, (s : ℝ) ≤ X ^ (0.1 : ℝ)) →
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (rc T n - ms T) ^ 2 ≤ C * J * X := by
  obtain ⟨C1, hC1, hG⟩ := L12_gcd
  refine ⟨C1 + 4, by positivity, fun J T hT X hX hTX => ?_⟩
  obtain ⟨z, S, hfam, hmono, hT⟩ := hT
  have hX0 : 0 ≤ X := by linarith
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · have hT0 : T = ∅ := by rw [hT]; simp
    subst hT0
    simp [rc, ms]
  have hz3 : ∀ j < J, 3 ≤ z j := fun j hj => (hfam j hj).1
  have hfam' : ∀ j < J, IsFam (z j) (S j) := fun j hj => (hfam j hj).2
  have hsc := blocks_scale hz3 hmono
  have hcop : ∀ j k, j < J → k < J → j ≠ k → ∀ s ∈ S j, ∀ t ∈ S k, Nat.gcd s t = 1 := by
    intro j k hj hk hne s hs t ht
    rcases lt_or_gt_of_ne hne with h | h
    · exact gcd_eq_one_of_blocks hz3 hfam' hsc h hk hs ht
    · rw [Nat.gcd_comm]
      exact gcd_eq_one_of_blocks hz3 hfam' hsc h hj ht hs
  have hblk : ∀ j < J, ∑ s ∈ S j, ∑ t ∈ S j, (Nat.gcd s t : ℝ) / ((s : ℝ) * t) ≤ C1 :=
    fun j hj => hG (z j) (by linarith [hz3 j hj]) (S j) (hfam' j hj)
  have hgsum := sum_gcd_gt_le hT hblk hcop
  have hpos : ∀ s ∈ T, 0 < s := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := exists_block_of_mem hT hs
    have h := (hfam' j hj s hsj).1
    have : (0 : ℝ) < s := by linarith [hz3 j hj]
    exact_mod_cast this
  have hms0 : 0 ≤ ms T := ms_nonneg T
  have hmsT : ms T ≤ T.card := by
    unfold ms
    calc ∑ s ∈ T, 1 / (s : ℝ) ≤ ∑ s ∈ T, (1 : ℝ) := sum_le_sum fun s hs => by
          have : (0 : ℝ) < s := by exact_mod_cast hpos s hs
          have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos s hs
          rw [div_le_iff₀ this]
          linarith
      _ = T.card := by simp
  have hTcard : (T.card : ℝ) ^ 2 ≤ X := by
    have hsub : T ⊆ Icc 1 ⌊X ^ (0.1 : ℝ)⌋₊ := fun s hs =>
      mem_Icc.2 ⟨hpos s hs, Nat.le_floor (hTX s hs)⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (T.card : ℝ) ≤ X ^ (0.1 : ℝ) := by
      have : T.card ≤ ⌊X ^ (0.1 : ℝ)⌋₊ := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (Real.rpow_nonneg hX0 _))
    have h3 : (T.card : ℝ) ^ 2 ≤ (X ^ (0.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    have h4 : (X ^ (0.1 : ℝ)) ^ 2 = X ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
      norm_num
    have h5 : X ^ (0.2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    rw [Real.rpow_one] at h5
    linarith
  rw [sum_sq_expand]
  -- diagonal-free count bounds
  have hA : ∑ s ∈ T, ∑ t ∈ T, (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => Nat.lcm s t ∣ n).card : ℝ) ≤
      X * ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ) + (T.card : ℝ) ^ 2 := by
    calc _ ≤ ∑ s ∈ T, ∑ t ∈ T, (X * (1 / (Nat.lcm s t : ℝ)) + 1) :=
          sum_le_sum fun s hs => sum_le_sum fun t ht =>
            (card_dvd_Ioc_bounds hX0 (Nat.lcm_pos (hpos s hs) (hpos t ht))).2
      _ = _ := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
          ring
  have hB : X * ms T - T.card ≤ ∑ s ∈ T, (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => s ∣ n).card : ℝ) := by
    calc X * ms T - T.card = ∑ s ∈ T, (X * (1 / (s : ℝ)) - 1) := by
          unfold ms
          simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      _ ≤ _ := sum_le_sum fun s hs => (card_dvd_Ioc_bounds hX0 (hpos s hs)).1
  have hc1 : (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => 1 ∣ n).card : ℝ) ≤ X + 1 := by
    have := (card_dvd_Ioc_bounds hX0 one_pos).2
    simpa using this
  have hGsum : ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ) ≤ ms T ^ 2 + J * C1 := by
    have hsq : ∑ s ∈ T, ∑ t ∈ T, 1 / ((s : ℝ) * t) = ms T ^ 2 := by
      rw [sq]
      unfold ms
      rw [sum_mul_sum]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => (one_div_mul_one_div _ _).symm
    calc ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ)
        ≤ ∑ s ∈ T, ∑ t ∈ T, (1 / ((s : ℝ) * t) +
            (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)) :=
          sum_le_sum fun s hs => sum_le_sum fun t ht =>
            one_div_lcm_le s t (hpos s hs) (hpos t ht)
      _ = ∑ s ∈ T, ∑ t ∈ T, 1 / ((s : ℝ) * t) +
            ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
          simp only [sum_add_distrib]
      _ ≤ ms T ^ 2 + J * C1 := by rw [hsq]; linarith [hgsum]
  have hXJ : X ≤ J * X := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hsub2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * ms T)
  have hc1' := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (ms T))
  have hG2 := mul_le_mul_of_nonneg_left hGsum hX0
  have hms2 : ms T ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hms0 hmsT 2
  have hmsc : ms T * T.card ≤ (T.card : ℝ) * T.card :=
    mul_le_mul_of_nonneg_right hmsT (Nat.cast_nonneg _)
  nlinarith

end E424
