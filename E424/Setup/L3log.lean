module

public import E424.Setup
public import E424.Setup.L3logAux

@[expose] public section

/-!
# Lemma 3, logarithmic form

Partial summation from `L3`. With `c n = ind (n ∈ A)` and `cum c N = ∑_{k ∈ (0, N]} c k`, `L3` gives
`cum c N ≥ α N` for `N ≥ x0`. Abel summation then bounds `∑_{n ∈ (⌊u⌋, ⌊v⌋]} c n / n` below by
`α (1 + log ((⌊v⌋+1)/(⌊u⌋+2))) - 1`, and `log (v/u) ≤ log 2 + log ((⌊v⌋+1)/(⌊u⌋+2))` for `u ≥ 2`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 3**, logarithmic form. Partial summation from `L3`. -/
theorem L3_log : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ u v : ℝ, x0 ≤ u → u ≤ v →
    α * Real.log (v / u) - 1 ≤ (Win.mk u v).sum fun n => ind (n ∈ A) := by
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3
  refine ⟨α, hα, hα1, max x0 2, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro u v hu huv
  have hu2 : (2 : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hux0 : x0 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  set c : ℕ → ℝ := fun n => ind (n ∈ A) with hc
  have hsum : (Win.mk u v).sum c = ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, c n / n := rfl
  have hcum : ∀ N : ℕ, cum c N = ((AIoc 0 (N : ℝ)).card : ℝ) := by
    intro N
    simp only [cum, AIoc, Nat.floor_natCast, Nat.floor_zero, hc, ind]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hcle : ∀ N : ℕ, cum c N ≤ N := by
    intro N
    unfold cum
    have h1 : ∀ k ∈ Ioc 0 N, c k ≤ 1 := fun k _ => by
      rw [hc]; dsimp only; unfold ind; split_ifs <;> norm_num
    calc ∑ k ∈ Ioc 0 N, c k ≤ ∑ _k ∈ Ioc 0 N, (1 : ℝ) := Finset.sum_le_sum h1
      _ = N := by simp
  have hcum_lb : ∀ N : ℕ, x0 ≤ (N : ℝ) → α * N ≤ cum c N := by
    intro N hN
    rw [hcum N]
    exact hL3 (N : ℝ) hN
  have hcpos : ∀ n : ℕ, 0 ≤ c n := fun n => by
    rw [hc]; dsimp only; unfold ind; split_ifs <;> norm_num
  generalize hm : ⌊u⌋₊ = m
  generalize hN : ⌊v⌋₊ = Nv
  have hmu : (m : ℝ) ≤ u := by rw [← hm]; exact Nat.floor_le hu0.le
  have hum : u < (m : ℝ) + 1 := by rw [← hm]; exact Nat.lt_floor_add_one u
  have hvN : v < (Nv : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one v
  rw [hsum, hm, hN]
  have hlog_nonneg : 0 ≤ Real.log (v / u) :=
    Real.log_nonneg ((one_le_div hu0).2 huv)
  rcases Nat.lt_or_ge m Nv with hlt | hle
  · obtain ⟨K, rfl⟩ : ∃ K, Nv = K + 1 := ⟨Nv - 1, by omega⟩
    have hmK : m ≤ K := by omega
    have habel := abel c m K hmK
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ K + 1)
    -- the top term: `α ≤ cum c (K+1) / (K+1)`
    have hA : α ≤ cum c (K + 1) / ((K : ℝ) + 1) := by
      rw [le_div_iff₀ hKpos]
      have := hcum_lb (K + 1) (by push_cast; linarith)
      push_cast at this
      linarith
    -- the bottom term: `cum c m / (m+1) ≤ 1`
    have hB : cum c m / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [hcle m]
    -- the middle sum, termwise: `cum c n ≥ α n` and `1/n - 1/(n+1) ≥ 0`
    have hC : α * ∑ n ∈ Ioc m K, 1 / ((n : ℝ) + 1)
        ≤ ∑ n ∈ Ioc m K, cum c n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
      have hnx : x0 ≤ (n : ℝ) := by linarith
      have h1 := hcum_lb n hnx
      have hn0 : (0 : ℝ) < n := by linarith
      have h2 : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hn0 (by linarith)
      have e : α * (1 / ((n : ℝ) + 1)) = α * n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 h2
    -- the telescoped log bound
    have hD := log_le_sum_inv m K hmK
    have hD' := mul_le_mul_of_nonneg_left hD hα.le
    -- `log (v/u) ≤ log 2 + log ((K+2)/(m+2))`
    have hm2 : (m : ℝ) + 2 ≤ 2 * u := by linarith
    have hv2 : v ≤ (K : ℝ) + 2 := by push_cast at hvN; linarith
    have hvu : v / u ≤ 2 * (((K : ℝ) + 2) / ((m : ℝ) + 2)) := by
      rw [div_le_iff₀ hu0]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      calc v ≤ (K : ℝ) + 2 := hv2
        _ = ((K : ℝ) + 2) / ((m : ℝ) + 2) * ((m : ℝ) + 2) := by field_simp
        _ ≤ ((K : ℝ) + 2) / ((m : ℝ) + 2) * (2 * u) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ = 2 * (((K : ℝ) + 2) / ((m : ℝ) + 2)) * u := by ring
    have hX : (0 : ℝ) < ((K : ℝ) + 2) / ((m : ℝ) + 2) := by positivity
    have hlog2 : Real.log (v / u) ≤ Real.log 2 + Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) := by
      rw [← Real.log_mul (by norm_num) hX.ne']
      exact Real.log_le_log (div_pos hv0 hu0) (by linarith [hvu])
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hα2 : α * Real.log 2 ≤ α := by nlinarith
    have hlog' := mul_le_mul_of_nonneg_left hlog2 hα.le
    have hS := habel
    linarith [hA, hB, hC, hD', hS, hlog', hα2]
  · have hsum0 : ∑ n ∈ Ioc m Nv, c n / n = 0 := by
      rw [Finset.Ioc_eq_empty (by omega)]
      simp
    rw [hsum0]
    have hNm : (Nv : ℝ) ≤ m := by exact_mod_cast hle
    have hlog1 : Real.log (v / u) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      have e : v / u - 1 < 1 := by
        rw [div_sub_one hu0.ne', div_lt_one hu0]
        linarith
      linarith
    nlinarith

end E424
