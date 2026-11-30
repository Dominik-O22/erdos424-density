module

public import E424.DivisorMoments.L13
public import E424.DivisorMoments.MomentsAux
public import E424.DivisorMoments.L16Dev
public import E424.RoughElements.L12

@[expose] public section

/-!
# Section 4 of the outline: Moments. Un-normalised window sums, valid on arbitrarily short windows.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 14.** Fourth moment of `r_S` for one θ-family. -/
theorem L14 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => rc S n ^ 4) ≤ C * W.len + (S.card : ℝ) ^ 4 / W.lo := by
  obtain ⟨C, hC, hlcm⟩ := L12_lcm4
  refine ⟨C, hC, fun z hz S hS W hlo hhi => ?_⟩
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => by
    have h0 : (0 : ℝ) < s := by linarith [(hS s hs).1]
    exact_mod_cast h0
  -- one divisibility indicator, by Lemma 13 with D = L
  have hterm : ∀ L : ℕ, 0 < L → W.sum (fun n => ind (L ∣ n)) ≤ W.len * (1 / (L : ℝ)) + 1 / W.lo := by
    intro L hL
    have h := abs_le.mp (L13 W hlo0 hhi L 0 hL)
    have key : W.sum (fun n => ind (L ∣ n)) = W.sum (fun n => ind (n ≡ 0 [MOD L])) := by
      simp only [Nat.modEq_zero_iff_dvd]
    rw [key, mul_one_div]
    linarith [h.2]
  have hsum : W.sum (fun n => rc S n ^ 4) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, W.sum (fun n => ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n)) := by
    simp only [rc_pow4, Win.sum_finset_sum]
  rw [hsum]
  calc ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, W.sum (fun n => ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n))
      ≤ ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, (W.len * (1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ))
          + 1 / W.lo) := by
        refine Finset.sum_le_sum fun s₁ h₁ => Finset.sum_le_sum fun s₂ h₂ =>
          Finset.sum_le_sum fun s₃ h₃ => Finset.sum_le_sum fun s₄ h₄ => hterm _ ?_
        exact Nat.lcm_pos (hpos _ h₁) (Nat.lcm_pos (hpos _ h₂) (Nat.lcm_pos (hpos _ h₃) (hpos _ h₄)))
    _ = W.len * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ)
          + (S.card : ℝ) ^ 4 / W.lo := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ C * W.len + (S.card : ℝ) ^ 4 / W.lo := by
        have := mul_le_mul_of_nonneg_left (hlcm z hz S hS) hlen
        linarith

open scoped Classical in
/-- **Lemma 14**, pointwise bound for macroscopic families. -/
theorem L14_pointwise (z : ℝ) (hz : 2 ≤ z) (S : Finset ℕ) (hS : ∀ s ∈ S, Rough z s) (k n : ℕ)
    (hn : 1 ≤ n) (hnk : (n : ℝ) ≤ z ^ k) : rc S n ≤ 2 ^ k := by
  have hcard : (S.filter (· ∣ n)).card ≤ (n.divisors.filter (Rough z)).card := by
    refine card_le_card fun s hs => ?_
    rw [mem_filter] at hs
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hs.2, by omega⟩, hS s hs.1⟩
  have := rough_divisors_card z hz k n hn hnk
  unfold rc
  exact_mod_cast hcard.trans this

/-- **Lemma 15**, smoothed Turán-Kubilius for blocks (`J = 1` is a single family).
`h1 ∈ {1, 54}`; `h1 = 0`-free form, so `H = 1` gives the plain variance up to the factor `h1`. -/
theorem L15 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    ∀ H ≥ 1, ∀ h1 : ℕ, h1 = 1 ∨ h1 = 54 →
    W.sum (fun n => ((∑ i ∈ Icc 1 H, rc T (n + h1 * i)) / H - ms T) ^ 2) ≤
      C * J / H * W.len + 4 * (T.card : ℝ) ^ 2 / W.lo := by
  obtain ⟨CG, hCG0, hCG⟩ := L12_gcd
  refine ⟨CG, hCG0, fun J T hT W hlo hhi H hH h1 hh1 => ?_⟩
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hM0 : 0 ≤ ms T := ms_nonneg T
  have hMT : ms T ≤ T.card := by
    unfold ms
    calc ∑ s ∈ T, 1 / (s : ℝ) ≤ ∑ s ∈ T, (1 : ℝ) := by
          refine sum_le_sum fun s hs => ?_
          have h1s : (1 : ℝ) ≤ s := by exact_mod_cast (blocks_coprime hT s hs).2
          exact (div_le_one (by linarith)).2 h1s
      _ = T.card := by simp
  -- Step 1: expand the square and push `W.sum` through the finite sums
  have hsum_eq : W.sum (fun n => ((∑ i ∈ Icc 1 H, rc T (n + h1 * i)) / H - ms T) ^ 2) =
      (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
          W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j))) -
        (2 * ms T / H) * (∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i))) +
        ms T ^ 2 * W.sum (fun _ => 1) := by
    have hc : W.sum (fun _ => ms T ^ 2) = ms T ^ 2 * W.sum (fun _ => 1) := by
      simpa using Win.sum_const_mul (g := fun _ => 1) (ms T ^ 2)
    simp only [sq_expand T (Icc 1 H) H hH (ms T) _ h1]
    rw [Win.sum_add, Win.sum_sub, Win.sum_const_mul, Win.sum_const_mul, hc]
    simp only [Win.sum_finset_sum]
  -- Step 2: bounds on the three pieces
  have hA : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j)) ≤
      ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) *
          (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun s hs => sum_le_sum fun s' hs' => ?_
    exact pair_bound W hlo0 hhi (blocks_coprime hT s hs).2 (blocks_coprime hT s' hs').2 _ _
  have hB : ∑ i ∈ Icc 1 H, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) ≤
      ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) :=
    sum_le_sum fun i _ => sum_le_sum fun s hs => single_bound W hlo0 hhi (blocks_coprime hT s hs).2 _
  have hBL : ∑ i ∈ Icc 1 H, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) =
      (H : ℝ) * (W.len * ms T - T.card / W.lo) := by
    have hinner : ∀ i : ℕ, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) = W.len * ms T - T.card / W.lo := by
      intro i
      have hms : W.len * ms T = ∑ s ∈ T, W.len / (s : ℝ) := by
        unfold ms; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hms]
      ring
    rw [sum_congr rfl fun i _ => hinner i, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
  have hW1 : W.sum (fun _ => 1) ≤ W.len + 1 / W.lo := by
    have := (abs_le.mp (sum_one_le W hlo0 hhi)).2
    linarith
  -- Step 3: the pair-sum inequality (the core variance estimate)
  have hN : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) ≤ (H : ℝ) ^ 2 * (T.card : ℝ) ^ 2 := by
    have h := sum_le_sum fun i (_ : i ∈ Icc 1 H) => sum_le_sum fun j (_ : j ∈ Icc 1 H) =>
      sum_le_sum fun s (_ : s ∈ T) => sum_le_sum fun s' (_ : s' ∈ T) =>
        ind_le_one (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])
    refine h.trans (le_of_eq ?_)
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring_nf
  have hX : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) ≤
      ms T ^ 2 + CG * J / H := by
    have hcopg : ∀ s ∈ T, ∀ s' ∈ T, Nat.Coprime (Nat.gcd s s') h1 := by
      intro s hs s' _
      have h54 : Nat.Coprime (Nat.gcd s s') 54 :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left s s') (blocks_coprime hT s hs).1
      rcases hh1 with rfl | rfl
      · exact Nat.coprime_one_right _
      · exact h54
    have hstep : ∀ s ∈ T, ∀ s' ∈ T,
        (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) ≤
        1 / ((s : ℝ) * s') + (if 1 < Nat.gcd s s' then
          (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0) := by
      intro s hs s' hs'
      have := pair_count H hH h1 (Nat.gcd s s') (Nat.gcd_pos_of_pos_left _ (blocks_coprime hT s hs).2)
        (hcopg s hs s' hs') (s : ℝ) (s' : ℝ) (by exact_mod_cast (blocks_coprime hT s hs).2)
        (by exact_mod_cast (blocks_coprime hT s' hs').2)
      simpa only [mul_sum, sum_mul, mul_assoc, mul_comm, mul_left_comm] using this
    have hreo : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) =
        ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) :=
      sum_swap4 _ _ _
    have e1 : ∑ s ∈ T, ∑ s' ∈ T, 1 / ((s : ℝ) * s') = ms T ^ 2 := by
      simp only [ms, sq, sum_mul_sum, one_div_mul_one_div]
    have e2 : ∑ s ∈ T, ∑ s' ∈ T, (if 1 < Nat.gcd s s' then
        (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0) =
        (1 / (H : ℝ)) * ∑ s ∈ T, ∑ s' ∈ T,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
      simp only [mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
      split_ifs
      · field_simp
      · simp
    have hblk := block_gcd_sum J T hT CG hCG
    have hH1 : (0 : ℝ) < 1 / H := by positivity
    rw [hreo]
    calc (1 / (H : ℝ) ^ 2) * ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))
        = ∑ s ∈ T, ∑ s' ∈ T, (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) := by
          simp only [mul_sum]
      _ ≤ ∑ s ∈ T, ∑ s' ∈ T, (1 / ((s : ℝ) * s') + (if 1 < Nat.gcd s s' then
            (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0)) :=
          sum_le_sum fun s hs => sum_le_sum fun s' hs' => hstep s hs s' hs'
      _ = ms T ^ 2 + (1 / (H : ℝ)) * ∑ s ∈ T, ∑ s' ∈ T,
            (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
          simp only [sum_add_distrib]
          rw [e1, e2]
      _ ≤ ms T ^ 2 + (1 / (H : ℝ)) * (J * CG) := by
          have := mul_le_mul_of_nonneg_left hblk hH1.le
          linarith
      _ = ms T ^ 2 + CG * J / H := by ring
  -- Step 4: combine the three pieces
  have hsplit : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) =
      W.len * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) +
      (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) * (1 / W.lo) := by
    simp only [mul_sum, sum_mul, mul_add, sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ =>
      sum_congr rfl fun s' _ => by ring
  rw [hBL] at hB
  have hB2 : (H : ℝ) * (W.len * ms T - T.card / W.lo) ≤
      ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) := hB
  have hN' : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) ≤ (T.card : ℝ) ^ 2 := by
    calc _ ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) ^ 2 * (T.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (T.card : ℝ) ^ 2 := by field_simp
  have hMT2 : ms T * T.card ≤ (T.card : ℝ) ^ 2 := by
    calc ms T * T.card ≤ T.card * T.card := mul_le_mul_of_nonneg_right hMT (by positivity)
      _ = (T.card : ℝ) ^ 2 := by ring
  have hMM : ms T ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hMT 2
  have hlo_inv : (0 : ℝ) ≤ 1 / W.lo := by positivity
  have h1' : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j))) ≤
      (1 / (H : ℝ) ^ 2) * (W.len * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) +
        (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) * (1 / W.lo)) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left (hA) (by positivity)
  have h2' : (2 * ms T / H) * (H * (W.len * ms T - T.card / W.lo)) ≤
      (2 * ms T / H) * ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) :=
    mul_le_mul_of_nonneg_left hB2 (by positivity)
  have h3' : ms T ^ 2 * W.sum (fun _ => 1) ≤ ms T ^ 2 * (W.len + 1 / W.lo) :=
    mul_le_mul_of_nonneg_left hW1 (sq_nonneg _)
  have h4' := mul_le_mul_of_nonneg_left hX hlen
  have h5' := mul_le_mul_of_nonneg_right hN' hlo_inv
  have h6' : (2 * ms T / H) * (H * (W.len * ms T - T.card / W.lo)) =
      2 * W.len * ms T ^ 2 - 2 * ms T * T.card * (1 / W.lo) := by
    field_simp
  have h7' : ms T ^ 2 * (1 / W.lo) ≤ (T.card : ℝ) ^ 2 * (1 / W.lo) :=
    mul_le_mul_of_nonneg_right hMM hlo_inv
  have h8' : ms T * T.card * (1 / W.lo) ≤ (T.card : ℝ) ^ 2 * (1 / W.lo) :=
    mul_le_mul_of_nonneg_right hMT2 hlo_inv
  have hcard_eq : (CG * J / H * W.len : ℝ) = W.len * (CG * J / H) := by ring
  have hgoal : 4 * (T.card : ℝ) ^ 2 / W.lo = 4 * (T.card : ℝ) ^ 2 * (1 / W.lo) := by ring
  rw [hsum_eq, hgoal]
  linarith only [h1', h2', h3', h4', h5', h6', h7', h8', hcard_eq]

/-- **Lemma 16**, fourth moment over blocks. -/
theorem L16 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => (rc T n - ms T) ^ 4) ≤
      C * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo :=
  L16_dev

end E424
