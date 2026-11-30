module

public import E424.DirichletError.L29AuxA
public import E424.DivisorMoments.Moments

@[expose] public section

/-!
# L29, step 2: the variance along intervals of variable length, from Lemma 15
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Range of `Lp` for `N < p < 4N`, `T = N / H`. -/
theorem Lp_bounds {N H : ℝ} (hH : 1 ≤ H) (hN : 40 * H ≤ N) {p : ℕ} (hp1 : N < p) (hp2 : (p : ℝ) < 4 * N) :
    let δ := Real.exp (1 / (N / H)) - 1
    0 < δ ∧ δ * N ≤ 41 / 40 * H ∧ 1 ≤ Lp δ p ∧ H < 2 * Lp δ p ∧ (Lp δ p : ℝ) + 3 ≤ 8 * H ∧
      (Lp δ p : ℝ) < δ * p ∧ δ * p ≤ Lp δ p + 1 := by
  intro δ
  have hN0 : 0 < N := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨h1, h2, -⟩ := exp_inv_bounds hT
  have e : 1 / (N / H) = H / N := by rw [one_div_div]
  change 1 / (N / H) < δ at h1
  change δ ≤ _ at h2
  rw [e] at h1 h2
  have h3 : H < δ * N := by rwa [div_lt_iff₀ hN0] at h1
  have h4 : δ * N ≤ 41 / 40 * H := by
    have : (H / N) ≤ 1 / 40 := by rw [div_le_iff₀ hN0]; linarith
    calc δ * N ≤ (H / N + (H / N) ^ 2) * N := by gcongr
      _ = H * (1 + H / N) := by field_simp
      _ ≤ _ := by nlinarith
  have hd : 0 < δ := lt_trans (by positivity) h1
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨h5, h6⟩ := Lp_spec (mul_pos hd hp0)
  have h7 : H < δ * p := h3.trans (by gcongr)
  have h8 : δ * p ≤ 41 / 10 * H := by nlinarith
  have h9 : 1 ≤ Lp δ p := by
    by_contra h
    have : Lp δ p = 0 := by omega
    rw [this] at h6; norm_num at h6; linarith
  have h10 : (1 : ℝ) ≤ Lp δ p := by exact_mod_cast h9
  exact ⟨hd, h4, h9, by linarith, by linarith, h5, h6⟩

theorem Sh_sq_eq (S : Finset ℕ) (n l : ℕ) (hl : 1 ≤ l) :
    Sh (fun n => ms S - rc S n) n l ^ 2 =
      (l : ℝ) ^ 2 * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S) ^ 2 := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have : Sh (fun n => ms S - rc S n) n l = -(l * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S)) := by
    unfold Sh
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hl0]
    simp only [one_mul, Nat.add_sub_cancel]; ring
  rw [this]; ring

theorem variance_sum : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → ∀ N H : ℝ, 1 ≤ H →
    40 * H ≤ N → ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
      stepC (N / H) (fun n => ms S - rc S n) p ≤ C * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N) := by
  obtain ⟨C, hC, h15⟩ := L15
  refine ⟨512 * C + 24576, by positivity, fun z S hz hS N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hblock : IsBlocks 1 S := ⟨fun _ => z, fun _ => S, fun _ _ => ⟨hz, hS⟩, fun j hj => by omega,
    by simp⟩
  set δ := Real.exp (1 / (N / H)) - 1 with hδ
  set Q := (Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).filter fun p : ℕ => N < (p : ℕ) ∧ (p : ℝ) < 4 * N with hQ
  set X := H ^ 2 * (S.card : ℝ) ^ 2 / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hmaps : ∀ p ∈ Q, Lp δ p ∈ Icc 1 ⌊8 * H⌋₊ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2
    obtain ⟨-, -, h3, -, h5, -⟩ := Lp_bounds hH hN hp1 hp2
    rw [← hδ] at h3 h5
    rw [mem_Icc, Nat.le_floor_iff (by linarith)]
    exact ⟨h3, by linarith⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have key : ∀ L ∈ Icc 1 ⌊8 * H⌋₊, ∑ p ∈ Q with Lp δ p = L,
      stepC (N / H) (fun n => ms S - rc S n) p ≤ 4 * (16 * C + 768 * X) := by
    intro L _
    rcases (Q.filter fun p => Lp δ p = L).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · rw [he, sum_empty]; positivity
    · obtain ⟨hp0Q, hp0L⟩ := mem_filter.mp hp0
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp0Q).2
      obtain ⟨hd, hdN, hL1, hL2, hL3, -, -⟩ := Lp_bounds hH hN hp1 hp2
      rw [← hδ, hp0L] at hL1 hL2 hL3
      rw [← hδ] at hd hdN
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
      set W : Win := ⟨L / δ, (L + 1) / δ⟩ with hW
      have hlo : N / 3 ≤ W.lo := by
        change N / 3 ≤ L / δ
        rw [le_div_iff₀ hd]; linarith
      have hhi : W.lo ≤ W.hi := by
        change L / δ ≤ (L + 1) / δ
        gcongr; linarith
      have hlen : W.len ≤ 2 / H := by
        have : W.hi / W.lo = 1 + 1 / L := by
          change ((L + 1) / δ) / (L / δ) = _
          field_simp
        rw [Win.len, this]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [add_sub_cancel_left, div_le_div_iff₀ hL0 (by linarith)]
        linarith
      have hsub : ∑ p ∈ Q with Lp δ p = L, stepC (N / H) (fun n => ms S - rc S n) p ≤
          W.sum fun n => ∑ j ∈ range 4, Sh (fun n => ms S - rc S n) n (L + j) ^ 2 := by
        unfold Win.sum
        have e1 : ∀ p ∈ Q.filter (fun p => Lp δ p = L), stepC (N / H) (fun n => ms S - rc S n) p =
            (∑ j ∈ range 4, Sh (fun n => ms S - rc S n) p (L + j) ^ 2) / p := fun p hp => by
          rw [stepC, ← hδ, (mem_filter.mp hp).2]
        rw [sum_congr rfl e1]
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          obtain ⟨hpQ, hpL⟩ := mem_filter.mp hp
          obtain ⟨hq1, hq2⟩ := (mem_filter.mp hpQ).2
          obtain ⟨-, -, -, -, -, h6, h7⟩ := Lp_bounds hH hN hq1 hq2
          rw [← hδ, hpL] at h6 h7
          rw [Win.mem_pts (by linarith) (by linarith)]
          change L / δ < p ∧ (p : ℝ) ≤ (L + 1) / δ
          rw [div_lt_iff₀ hd, le_div_iff₀ hd]
          constructor <;> linarith
        · intro n _ _
          exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
      refine hsub.trans ?_
      rw [Win.sum_finset_sum]
      have hj : ∀ j ∈ range 4, W.sum (fun n => Sh (fun n => ms S - rc S n) n (L + j) ^ 2) ≤
          16 * C + 768 * X := by
        intro j hj
        have hj3 : (j : ℝ) ≤ 3 := by
          have := mem_range.mp hj
          exact_mod_cast (by omega : j ≤ 3)
        have hl1 : 1 ≤ L + j := by omega
        have hl8 : ((L + j : ℕ) : ℝ) ≤ 8 * H := by push_cast; linarith
        set l := L + j with hl
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
        have e : (fun n => Sh (fun n => ms S - rc S n) n l ^ 2) = fun n =>
            (l : ℝ) ^ 2 * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S) ^ 2 :=
          funext fun n => Sh_sq_eq S n l hl1
        rw [e, Win.sum_const_mul]
        have h := h15 1 S hblock W (by linarith) hhi l hl1 1 (Or.inl rfl)
        have hlo0 : 0 < W.lo := by linarith
        calc (l : ℝ) ^ 2 * W.sum _ ≤ (l : ℝ) ^ 2 *
              (C * (1 : ℕ) / l * W.len + 4 * (S.card : ℝ) ^ 2 / W.lo) := by gcongr
          _ ≤ (l : ℝ) ^ 2 * (C * (1 : ℕ) / l * (2 / H) + 4 * (S.card : ℝ) ^ 2 / (N / 3)) := by gcongr
          _ = C * 2 * (l / H) + 12 * (l ^ 2 * (S.card : ℝ) ^ 2 / N) := by
              push_cast; field_simp; ring
          _ ≤ C * 2 * 8 + 12 * ((8 * H) ^ 2 * (S.card : ℝ) ^ 2 / N) := by
              have : (l : ℝ) / H ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
              gcongr
          _ = 16 * C + 768 * X := by rw [hX]; ring
      refine (sum_le_sum hj).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : (⌊8 * H⌋₊ : ℝ) ≤ 8 * H := Nat.floor_le (by linarith)
  calc (⌊8 * H⌋₊ : ℝ) * (4 * (16 * C + 768 * X)) ≤ 8 * H * (4 * (16 * C + 768 * X)) := by gcongr
    _ = 512 * C * H + 24576 * (H ^ 3 * (S.card : ℝ) ^ 2 / N) := by rw [hX]; ring
    _ ≤ _ := by
      have : 0 ≤ H ^ 3 * (S.card : ℝ) ^ 2 / N := by positivity
      nlinarith

end E424
