module

public import E424.ToolDefs

@[expose] public section

/-!
# Erdős 424: helpers for tool T7 (Kusmin-Landau).

`kl_sum_le`: `‖∑_{i<n} e(y i)‖ ≤ 2/θ` when the increments `y (i+1) - y i` are monotone in `i` and lie
in `[k+θ, k+1-θ]` for one integer `k`. Proof: `e(y i) = d_i (e(y i) - e(y (i+1)))` with
`d_i = 1/(1 - e(u_i)) = 1/2 + (cot(π u_i)/2) i`, Abel summation, and `cot` is antitone on `(0, π)`.
-/

set_option linter.style.header false

namespace E424

open Finset

/-- `e` is 1-periodic. -/
lemma kl_ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  unfold ee
  have h : ((2 * Real.pi * (x + k) : ℝ) : ℂ) * Complex.I
      = (2 * Real.pi * x : ℝ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e` is additive. -/
lemma kl_ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e(x) = (cos πx + i sin πx)²`. -/
lemma kl_ee_eq (x : ℝ) :
    ee x = ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I) ^ 2 := by
  have h1 : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
      = (Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : ee x = Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    unfold ee
    congr 1
    push_cast
    ring
  rw [h2, h1]

/-- Algebra behind `kl_inv_one_sub_ee`: `(1 - (c + s i)²)(1/2 + (c/s)/2 · i) = 1` for `s² + c² = 1`. -/
lemma kl_inv_aux (c s : ℝ) (hs : s ≠ 0) (hc : s ^ 2 + c ^ 2 = 1) :
    (1 - ((c : ℂ) + (s : ℂ) * Complex.I) ^ 2) * (1 / 2 + ((c / s / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
  apply Complex.ext
  · simp [pow_two]
    field_simp
    linear_combination hc
  · simp [pow_two]
    field_simp
    linear_combination (-c) * hc

/-- `1/(1 - e(x)) = 1/2 + (cot(πx)/2) i` when `sin(πx) ≠ 0`. -/
lemma kl_inv_one_sub_ee (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    (1 - ee x)⁻¹ = 1 / 2 + ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2 : ℝ) : ℂ) * Complex.I := by
  have hc : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [kl_ee_eq]
  exact inv_eq_of_mul_eq_one_right (kl_inv_aux _ _ hs hc)

/-- `1 - e(x) ≠ 0` when `sin(πx) ≠ 0`. -/
lemma kl_one_sub_ee_ne (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) : 1 - ee x ≠ 0 := by
  intro h
  have h' := kl_inv_one_sub_ee x hs
  rw [h, inv_zero] at h'
  generalize ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2 : ℝ)) = r at h'
  norm_num [Complex.ext_iff] at h'


/-- `cot` is antitone on `(0, π)`. -/
lemma kl_cot_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.cos b / Real.sin b ≤ Real.cos a / Real.sin a := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb
  have hsab : 0 ≤ Real.sin (b - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsa' := hsa.ne'
  have hsb' := hsb.ne'
  have key : Real.cos a / Real.sin a - Real.cos b / Real.sin b
      = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
    rw [Real.sin_sub]
    field_simp
  have : 0 ≤ Real.sin (b - a) / (Real.sin a * Real.sin b) := div_nonneg hsab (mul_pos hsa hsb).le
  linarith

/-- Abel summation: `∑_{i≤L} d_i (z_i - z_{i+1}) = d_0 z_0 - d_L z_{L+1} + ∑_{i<L} (d_{i+1} - d_i) z_{i+1}`. -/
lemma kl_abel (d z : ℕ → ℂ) (L : ℕ) :
    ∑ i ∈ range (L + 1), d i * (z i - z (i + 1))
      = d 0 * z 0 - d L * z (L + 1) + ∑ i ∈ range L, (d (i + 1) - d i) * z (i + 1) := by
  induction L with
  | zero => simp [mul_sub]
  | succ L ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (d (i + 1) - d i) * z (i + 1)) L]
    ring

/-- `‖r · i‖ = |r|` for real `r`. -/
lemma kl_norm_ofReal_mul_I (r : ℝ) : ‖(r : ℂ) * Complex.I‖ = |r| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Kusmin-Landau. If the increments `y (i+1) - y i` (`i < n`) are monotone in `i` and lie in
`[k+θ, k+1-θ]` for one integer `k`, then `‖∑_{i<n} e(y i)‖ ≤ 2/θ`. -/
theorem kl_sum_le (y : ℕ → ℝ) (n : ℕ) (k : ℤ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hinc : ∀ i < n, (k : ℝ) + θ ≤ y (i + 1) - y i ∧ y (i + 1) - y i ≤ k + 1 - θ)
    (hmono : ∀ i < n, ∀ j < n, i ≤ j → y (i + 1) - y i ≤ y (j + 1) - y j) :
    ‖∑ i ∈ range n, ee (y i)‖ ≤ 2 / θ := by
  rcases n with _ | L
  · simp only [range_zero, sum_empty, norm_zero]
    positivity
  -- `u i` is the fractional part of the increment, `c i = cot(π u i)`, `d i = 1/(1 - e(u i))`
  let u : ℕ → ℝ := fun i => y (i + 1) - y i - k
  let c : ℕ → ℝ := fun i => Real.cos (Real.pi * u i) / Real.sin (Real.pi * u i)
  let d : ℕ → ℂ := fun i => 1 / 2 + ((c i / 2 : ℝ) : ℂ) * Complex.I
  have hu : ∀ i < L + 1, θ ≤ u i ∧ u i ≤ 1 - θ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hinc i hi
    constructor <;> simp only [u] <;> linarith
  have hpos : ∀ i < L + 1, 0 < Real.pi * u i := fun i hi =>
    mul_pos Real.pi_pos (by linarith [(hu i hi).1])
  have hlt : ∀ i < L + 1, Real.pi * u i < Real.pi := fun i hi => by
    have h := mul_lt_mul_of_pos_left (show u i < 1 by linarith [(hu i hi).2]) Real.pi_pos
    linarith [mul_one Real.pi]
  have hsin : ∀ i < L + 1, Real.sin (Real.pi * u i) ≠ 0 := fun i hi =>
    (Real.sin_pos_of_pos_of_lt_pi (hpos i hi) (hlt i hi)).ne'
  -- one Abel term: `e(y i) = d i (e(y i) - e(y (i+1)))`
  have hstep : ∀ i < L + 1, ee (y i) = d i * (ee (y i) - ee (y (i + 1))) := by
    intro i hi
    have hy : y (i + 1) = y i + (u i + k) := by simp only [u]; ring
    have hee : ee (y (i + 1)) = ee (y i) * ee (u i) := by
      rw [hy, kl_ee_add, kl_ee_add_int]
    have hinv : (1 - ee (u i))⁻¹ = d i := kl_inv_one_sub_ee (u i) (hsin i hi)
    have hne := kl_one_sub_ee_ne (u i) (hsin i hi)
    have hfac : ee (y i) - ee (y i) * ee (u i) = ee (y i) * (1 - ee (u i)) := by ring
    rw [hee, ← hinv, hfac]
    field_simp
  have hz : ∀ i, ‖ee (y i)‖ = 1 := fun i => by
    unfold ee
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum : ∑ i ∈ range (L + 1), ee (y i)
      = d 0 * ee (y 0) - d L * ee (y (L + 1)) + ∑ i ∈ range L, (d (i + 1) - d i) * ee (y (i + 1)) := by
    have hS : ∑ i ∈ range (L + 1), ee (y i)
        = ∑ i ∈ range (L + 1), d i * (ee (y i) - ee (y (i + 1))) :=
      sum_congr rfl (fun i hi => hstep i (mem_range.mp hi))
    exact hS.trans (kl_abel d (fun i => ee (y i)) L)
  -- cot is antitone along the increasing `u`, and bounded by `K = cot(πθ)`
  have hcanti : ∀ i j, i < L + 1 → j < L + 1 → i ≤ j → c j ≤ c i := by
    intro i j hi hj hij
    have huij : u i ≤ u j := by
      have := hmono i hi j hj hij
      simp only [u]
      linarith
    exact kl_cot_anti (hpos i hi) (mul_le_mul_of_nonneg_left huij Real.pi_pos.le) (hlt j hj)
  set K : ℝ := Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) with hKdef
  have hsinθ : 2 * θ ≤ Real.sin (Real.pi * θ) := by
    have h := Real.mul_le_sin (x := Real.pi * θ) (mul_pos Real.pi_pos hθ).le
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp
    linarith
  have hKle : 2 * K ≤ 1 / θ := by
    have hs : 0 < Real.sin (Real.pi * θ) := by linarith
    have h1 : K ≤ 1 / Real.sin (Real.pi * θ) := by
      rw [hKdef]
      gcongr
      exact Real.cos_le_one _
    have h2 : 1 / Real.sin (Real.pi * θ) ≤ 1 / (2 * θ) :=
      one_div_le_one_div_of_le (by positivity) hsinθ
    have h3 : 2 * (1 / (2 * θ)) = 1 / θ := by field_simp
    linarith
  have hc0 : c 0 ≤ K := kl_cot_anti (mul_pos Real.pi_pos hθ)
    (mul_le_mul_of_nonneg_left (hu 0 (by omega)).1 Real.pi_pos.le) (hlt 0 (by omega))
  have hcL : -K ≤ c L := by
    have hrefl : Real.cos (Real.pi * (1 - θ)) / Real.sin (Real.pi * (1 - θ)) = -K := by
      rw [hKdef, show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, neg_div]
    have h := kl_cot_anti (hpos L (by omega))
      (mul_le_mul_of_nonneg_left (hu L (by omega)).2 Real.pi_pos.le)
      (by nlinarith [Real.pi_pos])
    rw [hrefl] at h
    exact h
  have hcK : ∀ i < L + 1, |c i| ≤ K := fun i hi =>
    abs_le.mpr ⟨by linarith [hcanti i L hi (by omega) (by omega)],
      by linarith [hcanti 0 i (by omega) hi (Nat.zero_le i)]⟩
  -- norms of the Abel weights
  have hdnorm : ∀ i < L + 1, ‖d i‖ ≤ 1 / 2 + K / 2 := fun i hi => by
    have h := norm_add_le (1 / 2 : ℂ) (((c i / 2 : ℝ) : ℂ) * Complex.I)
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [kl_norm_ofReal_mul_I, e1] at h
    change ‖d i‖ ≤ _ at h ⊢
    have := hcK i hi
    rw [abs_div, abs_two] at h
    linarith
  have hde : ∀ i, d (i + 1) - d i = ((c (i + 1) - c i) / 2 : ℝ) * Complex.I := fun i => by
    simp only [d]
    push_cast
    ring
  have hdiff : ∀ i ∈ range L, ‖d (i + 1) - d i‖ = (c i - c (i + 1)) / 2 := by
    intro i hi
    have hi' := mem_range.mp hi
    have hmon : c (i + 1) ≤ c i := hcanti i (i + 1) (by omega) (by omega) (by omega)
    rw [hde i, kl_norm_ofReal_mul_I, abs_of_nonpos (by linarith)]
    ring
  -- assemble
  have hnorm : ‖∑ i ∈ range (L + 1), ee (y i)‖ ≤ ‖d 0‖ + ‖d L‖ + ∑ i ∈ range L, ‖d (i + 1) - d i‖ := by
    rw [hsum]
    have hA := norm_add_le (d 0 * ee (y 0) - d L * ee (y (L + 1)))
      (∑ i ∈ range L, (d (i + 1) - d i) * ee (y (i + 1)))
    have hB := norm_sub_le (d 0 * ee (y 0)) (d L * ee (y (L + 1)))
    have hC := norm_sum_le (range L) (fun i => (d (i + 1) - d i) * ee (y (i + 1)))
    simp only [norm_mul, hz, mul_one] at hB hC
    linarith
  have htele : ∑ i ∈ range L, (c i - c (i + 1)) / 2 = (c 0 - c L) / 2 := by
    rw [← sum_div, sum_range_sub' c L]
  have hsumd : ∑ i ∈ range L, ‖d (i + 1) - d i‖ ≤ K := by
    rw [sum_congr rfl hdiff, htele]
    linarith [hc0, hcL]
  have h1 := hdnorm 0 (by omega)
  have h2 := hdnorm L (by omega)
  have hθ1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
  have h2θ : 2 / θ = 1 / θ + 1 / θ := by ring
  linarith

end E424
