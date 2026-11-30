module

public import E424.HighBand.L31Aux2
public import E424.Defs

@[expose] public section

/-!
# Lemma 31 auxiliaries, part 3: the parameter arithmetic
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `log L ≤ c L` for large `L`. -/
theorem log_le_mul_eventually (c : ℝ) (hc : 0 < c) : ∃ L1 : ℝ, ∀ L ≥ L1, Real.log L ≤ c * L := by
  obtain ⟨L1, h⟩ := Filter.eventually_atTop.1 (Real.isLittleO_log_id_atTop.def hc)
  refine ⟨max L1 1, fun L hL => ?_⟩
  have := h L (le_trans (le_max_left _ _) hL)
  have h1 : 0 ≤ L := by linarith [le_max_right L1 1]
  have h2 : 0 ≤ Real.log L := Real.log_nonneg (by linarith [le_max_right L1 1])
  simpa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] using this

/-- The final parameter arithmetic of Lemma 31. `L = log lo`, `u = log N`, `la = log a` where the cell has
`a ∈ [z^99, z^200]`, `z = L^200000`, `ℓ + 1` is the power with `u ≤ (ℓ+1) la`, `ℓ la < u`, `ε = 1/ξ`. -/
theorem arith_final (C : ℝ) (hC : 0 < C) : ∃ L0 : ℝ, ∀ (L u la ε : ℝ) (ℓ : ℕ), L0 ≤ L → L ≤ u →
    u ≤ 1.01 * L → 0 ≤ ε → ε ≤ 1 → 1.98e7 * Real.log L ≤ la → la ≤ 4e7 * Real.log L →
    (ℓ : ℝ) * la < u → u ≤ ((ℓ : ℝ) + 1) * la →
    2 * (200 * L ^ 100 * (200000 * Real.log L) + 1) *
      ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
        (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ)) * ((L ^ 200) ^ (2 * (ℓ + 1))) ≤
      Real.exp (0.006 * u) := by
  obtain ⟨L1, hL1⟩ := log_le_mul_eventually 1e-8 (by norm_num)
  refine ⟨max 5e7 (max L1 (1000 * |Real.log (80 * C)|)), fun L u la ε ℓ hL hLu hu hε0 hε1 hla1 hla2
    hl1 hl2 => ?_⟩
  have hL5 : 5e7 ≤ L := le_trans (le_max_left _ _) hL
  have hLL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLC : 1000 * |Real.log (80 * C)| ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL0 : 0 < L := by linarith
  set LL := Real.log L with hLLdef
  have hLLle : LL ≤ 1e-8 * L := hL1 L hLL1
  have hLL1' : 1 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hla : 1 ≤ la := by linarith
  have hlu : (ℓ : ℝ) < u := by nlinarith
  have hk : (ℓ : ℝ) + 1 ≤ 2 * L := by linarith
  have hkLL : (ℓ : ℝ) * LL ≤ u / 1.98e7 := by
    have : (ℓ : ℝ) * (1.98e7 * LL) ≤ (ℓ : ℝ) * la := mul_le_mul_of_nonneg_left hla1 hl0
    linarith
  have hεk : ((ℓ : ℝ) + 1) * ε ≤ (ℓ : ℝ) + 1 := by nlinarith
  have hεk0 : 0 ≤ ((ℓ : ℝ) + 1) * ε := by positivity
  -- the factors
  have hA1u : ((ℓ : ℝ) + 1) * (la + ε) - u + 1 ≤ 4 * L := by nlinarith
  have hA1l : 0 ≤ ((ℓ : ℝ) + 1) * (la + ε) - u + 1 := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA2u : Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) ≤ 5 * L := by nlinarith
  have hA2l : 0 ≤ Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) := by nlinarith
  have hLge1 : 1 ≤ L := by linarith
  have hcmax : (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ) ≤ (L ^ 400) ^ (ℓ + 1) := by
    have h1 : 200 * ((ℓ : ℝ) + 1) + 1 ≤ L ^ 2 := by nlinarith
    calc _ ≤ ((L ^ 2) ^ 200) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _) _
      _ = (L ^ 400) ^ ℓ := by rw [← pow_mul L 2 200]
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hLge1) (Nat.le_succ ℓ)
  have hVb : 200 * L ^ 100 * (200000 * LL) + 1 ≤ L ^ 102 := by
    have hLLL : LL ≤ L := Real.log_le_self hL0.le
    have hP : 1 ≤ L ^ 100 := one_le_pow₀ hLge1
    have : L ^ 102 = L * L * L ^ 100 := by ring
    rw [this]
    have h1 : 4e7 * LL * L ^ 100 ≤ 4e7 * L * L ^ 100 := by gcongr
    have h2 : 5e7 * (L * L ^ 100) ≤ L * (L * L ^ 100) := by gcongr
    have h3 : 1 ≤ L * L ^ 100 := by nlinarith
    nlinarith
  have hcmax0 : 0 ≤ (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ) := by positivity
  have hpow : (L ^ 200) ^ (2 * (ℓ + 1)) = (L ^ 400) ^ (ℓ + 1) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  rw [hpow]
  have hmain : 2 * (200 * L ^ 100 * (200000 * LL) + 1) *
      ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
        (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ)) * ((L ^ 400) ^ (ℓ + 1)) ≤
      80 * C * L ^ 104 * (L ^ 800) ^ (ℓ + 1) := by
    have hP4 : 0 ≤ (L ^ 400) ^ (ℓ + 1) := by positivity
    calc _ ≤ 2 * L ^ 102 * ((4 * L) * (2 * C * (5 * L)) * ((L ^ 400) ^ (ℓ + 1))) *
          ((L ^ 400) ^ (ℓ + 1)) := by
          gcongr
      _ = 80 * C * L ^ 104 * ((L ^ 400) ^ (ℓ + 1) * (L ^ 400) ^ (ℓ + 1)) := by ring
      _ = _ := by rw [← mul_pow, ← pow_add]
  refine hmain.trans ?_
  have hCpos : 0 < 80 * C := by positivity
  have e1 : L ^ 104 = Real.exp (104 * LL) := by
    rw [show (104 : ℝ) = ((104 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hLLdef, Real.exp_log hL0]
  have e2 : (L ^ 800) ^ (ℓ + 1) = Real.exp (((ℓ : ℝ) + 1) * (800 * LL)) := by
    have : L ^ 800 = Real.exp (800 * LL) := by
      rw [show (800 : ℝ) = ((800 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hLLdef, Real.exp_log hL0]
    rw [this, ← Real.exp_nat_mul]; push_cast; rfl
  rw [e1, e2, mul_assoc, ← Real.exp_add]
  conv_lhs => rw [show 80 * C = Real.exp (Real.log (80 * C)) from (Real.exp_log hCpos).symm]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlogC : Real.log (80 * C) ≤ 0.001 * L := by
    have := le_abs_self (Real.log (80 * C))
    linarith
  have h4 : (ℓ : ℝ) * (800 * LL) ≤ 800 * (u / 1.98e7) := by linarith
  linarith

end E424
