import E424.Input.Count

/-!
# Input, part 9: exact slopes `q ^ n`, and the interface used downstream

`inputK` has the statement of `E424.inputK`, with `q` from this file. `lower_density` is `E424.L3`.
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

/-- The base slope. -/
def q : ℕ := 2 ^ 24 * 3 ^ 27 * 5 ^ 12 * 7 ^ 2

/-- Append `k` copies of a letter. -/
theorem append_pow {a : ℕ} (ha : Letter a) (k : ℕ) : ∃ φ : ℕ → ℕ, Function.Injective φ ∧
    (0 < k → ∀ c, 0 < φ c) ∧ ∀ Q c, IsMap Q c → IsMap (a ^ k * Q) (φ c) := by
  induction k with
  | zero => exact ⟨id, Function.injective_id, by simp, fun Q c h => by simpa using h⟩
  | succ k ih =>
      obtain ⟨φ, hinj, -, hφ⟩ := ih
      refine ⟨fun c => a * φ c + 1, fun c d h => ?_, fun _ c => Nat.succ_pos _, fun Q c h => ?_⟩
      · have h2 := ha.two_le
        exact hinj (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.succ_injective h))
      · have := (hφ Q c h).step ha
        rwa [← mul_assoc, ← pow_succ'] at this

/-- Append a fixed word that brings a near exponent vector to `n (24, 27, 12, 2)` exactly. -/
theorem extend {B m : ℕ} (hB : 1 ≤ B) {ν : Ex} (hν : Near B m ν) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ ∀ c, IsMap ν.slope c →
      0 < φ c ∧ IsMap (q ^ (m + B)) (φ c) := by
  unfold Near at hν
  obtain ⟨d7, e7⟩ : ∃ d, 2 * (m + B) = d + ν.e7 := ⟨2 * (m + B) - ν.e7, by omega⟩
  obtain ⟨d2, e2⟩ : ∃ d, 24 * (m + B) = d + d7 + ν.e2 := ⟨24 * (m + B) - d7 - ν.e2, by omega⟩
  obtain ⟨d3, e3⟩ : ∃ d, 27 * (m + B) = d + ν.e3 := ⟨27 * (m + B) - ν.e3, by omega⟩
  obtain ⟨d5, e5⟩ : ∃ d, 12 * (m + B) = d + ν.e5 := ⟨12 * (m + B) - ν.e5, by omega⟩
  obtain ⟨φ1, i1, -, p1⟩ := append_pow (a := 14) (by simp [Letter]) d7
  obtain ⟨φ2, i2, -, p2⟩ := append_pow (a := 2) (by simp [Letter]) d2
  obtain ⟨φ3, i3, -, p3⟩ := append_pow (a := 3) (by simp [Letter]) d3
  obtain ⟨φ4, i4, pos, p4⟩ := append_pow (a := 5) (by simp [Letter]) d5
  refine ⟨φ4 ∘ φ3 ∘ φ2 ∘ φ1, i4.comp (i3.comp (i2.comp i1)), fun c hc =>
    ⟨pos (by omega) _, ?_⟩⟩
  have hq : q ^ (m + B) = 5 ^ d5 * (3 ^ d3 * (2 ^ d2 * (14 ^ d7 * ν.slope))) := by
    unfold q
    simp only [mul_pow, ← pow_mul]
    rw [e2, e3, e5, e7, show (14 : ℕ) = 2 * 7 by norm_num, mul_pow, Ex.slope]
    simp only [pow_add]
    ring
  rw [hq]
  exact p4 _ _ (p3 _ _ (p2 _ _ (p1 _ _ hc)))

/-- The appended slope is bounded. -/
theorem slope_ge {B m : ℕ} {ν : Ex} (hν : Near B m ν) :
    q ^ (m + B) ≤ q ^ B * 210 ^ B * ν.slope := by
  unfold Near at hν
  have h210 : 210 ^ B = 2 ^ B * 3 ^ B * 5 ^ B * 7 ^ B := by simp only [← mul_pow]; norm_num
  have hqm : q ^ m = 2 ^ (24 * m) * 3 ^ (27 * m) * 5 ^ (12 * m) * 7 ^ (2 * m) := by
    unfold q; simp only [mul_pow, ← pow_mul]
  have h2 : 2 ^ (24 * m) ≤ 2 ^ (B + ν.e2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (27 * m) ≤ 3 ^ (B + ν.e3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 5 ^ (12 * m) ≤ 5 ^ (B + ν.e5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 7 ^ (2 * m) ≤ 7 ^ (B + ν.e7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h : q ^ m ≤ 210 ^ B * ν.slope := by
    rw [hqm]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h5) h7).trans (le_of_eq ?_)
    rw [h210, Ex.slope]
    simp only [pow_add]
    ring
  calc q ^ (m + B) = q ^ B * q ^ m := by rw [pow_add, mul_comm]
    _ ≤ q ^ B * (210 ^ B * ν.slope) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- **Input K.** -/
theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < q ^ n ∧
      ∀ x ∈ Erdos424.generatedSet, 14 < x → q ^ n * x - c ∈ Erdos424.generatedSet := by
  obtain ⟨B, hB, κ, hκ, h⟩ := exists_dense
  have hq0 : (0 : ℝ) < ((q ^ B * 210 ^ B : ℕ) : ℝ) := by
    have : 0 < q ^ B * 210 ^ B := by unfold q; positivity
    exact_mod_cast this
  refine ⟨min 1 (κ / (q ^ B * 210 ^ B : ℕ)), lt_min one_pos (div_pos hκ hq0), min_le_left _ _, B,
    fun M _ => ⟨M + B, by omega, le_rfl, ?_⟩⟩
  obtain ⟨ν, hν, S, hS, hmap⟩ := h M
  obtain ⟨φ, hinj, hφ⟩ := extend hB hν
  refine ⟨S.image φ, ?_, fun c hc => ?_⟩
  · rw [card_image_of_injective _ hinj]
    have h1 : ((q ^ (M + B) : ℕ) : ℝ) ≤ ((q ^ B * 210 ^ B : ℕ) : ℝ) * ν.slope := by
      exact_mod_cast slope_ge hν
    calc min 1 (κ / (q ^ B * 210 ^ B : ℕ)) * ((q ^ (M + B) : ℕ) : ℝ)
        ≤ κ / (q ^ B * 210 ^ B : ℕ) * (((q ^ B * 210 ^ B : ℕ) : ℝ) * ν.slope) :=
          mul_le_mul (min_le_right _ _) h1 (Nat.cast_nonneg _) (div_pos hκ hq0).le
      _ = κ * ν.slope := by field_simp
      _ ≤ S.card := hS
  · obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    obtain ⟨hpos, hm⟩ := hφ d (hmap d hd)
    refine ⟨hpos, hm.1, fun x hx h14 => ?_⟩
    rw [mem_iff] at hx ⊢
    exact (hm.2 x hx h14).1

open Classical in
/-- **Positive lower density** (from `inputK` at `x = 17`); the counting form of `E424.L3`. -/
theorem lower_density : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x ≤ ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet)).card := by
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := inputK
  have hq2 : 2 ≤ q := by norm_num [q]
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ (K + 1) := by positivity
  refine ⟨κ / (17 * q ^ (K + 1)), by positivity, ?_, 17 * q ^ (K + 1), ?_, fun x hx => ?_⟩
  · rw [div_le_one (by positivity)]
    have := one_le_pow₀ hqR.le (n := K + 1)
    linarith
  · have := one_le_pow₀ hqR.le (n := K + 1)
    linarith
  -- `17 q^(t+K) ≤ x < 17 q^(t+K+1)`
  have hx1 : (1 : ℝ) ≤ x / (17 * q ^ K) := by
    rw [one_le_div (by positivity)]
    refine le_trans ?_ hx
    rw [pow_succ]
    have : (0 : ℝ) < (q : ℝ) ^ K := by positivity
    nlinarith
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hx1 hqR
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exfalso
      rw [zero_add, pow_one, div_lt_iff₀ (by positivity)] at ht2
      rw [ge_iff_le, pow_succ] at hx
      linarith
    · exact h
  obtain ⟨n, hn1, hn2, 𝒞, hc, h𝒞⟩ := hK t ht0
  have hmem : ∀ c ∈ 𝒞, q ^ n * 17 - c ∈
      (Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet) := by
    intro c hcm
    obtain ⟨h0, h1, h2⟩ := h𝒞 c hcm
    have hA := h2 17 ((mem_iff 17).2 Gen.seventeen) (by norm_num)
    rw [mem_filter, mem_Ioc, Nat.floor_zero]
    refine ⟨⟨by omega, Nat.le_floor ?_⟩, hA⟩
    rw [le_div_iff₀ (by positivity)] at ht1
    have h3 : ((q ^ n * 17 - c : ℕ) : ℝ) ≤ ((q ^ n * 17 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h4 : (q : ℝ) ^ n ≤ q ^ (t + K) := pow_le_pow_right₀ hqR.le hn2
    rw [pow_add] at h4
    push_cast at h3
    nlinarith
  have hinj : Set.InjOn (fun c => q ^ n * 17 - c) (𝒞 : Set ℕ) := by
    intro c hc d hd h
    have h1 := (h𝒞 c hc).2.1
    have h2 := (h𝒞 d hd).2.1
    simp only at h
    omega
  have hcard := card_le_card_of_injOn _ hmem hinj
  have hcard' : (𝒞.card : ℝ) ≤
      ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet)).card := by exact_mod_cast hcard
  refine le_trans ?_ hcard'
  refine le_trans ?_ hc
  rw [div_lt_iff₀ (by positivity)] at ht2
  have h5 : (q : ℝ) ^ t ≤ q ^ n := pow_le_pow_right₀ hqR.le hn1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  have h6 : x ≤ q ^ n * (17 * q ^ (K + 1)) := by
    calc x ≤ q ^ (t + 1) * (17 * q ^ K) := ht2.le
      _ = q ^ t * (17 * q ^ (K + 1)) := by ring
      _ ≤ _ := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h6 hκ.le]

end E424.Inp
