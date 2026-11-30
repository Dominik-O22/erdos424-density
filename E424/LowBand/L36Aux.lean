module

public import E424.LowBand.Defs
public import E424.DivisorMoments.Moments
public import E424.LowBand.L37Aux

@[expose] public section

/-!
# Section 9: helpers for Lemma 36

`cs_avg`: Cauchy-Schwarz on an interval. `sum_div_le_int`: a log-weighted sum is at most twice an integral.
`dilate_sum_le`: the substitution `n = s z`, summed over a family.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

theorem cs_avg {h : ℝ → ℝ} {a b ς Λ : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable h volume a b)
    (hi2 : IntervalIntegrable (fun x => h x ^ 2) volume a b) (hς : 0 ≤ ς) (hL : b - a ≤ Λ)
    (hV : ∫ x in a..b, h x ^ 2 ≤ ς * Λ) : ∫ x in a..b, |h x| ≤ Real.sqrt ς * Λ := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same]
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  set I := ∫ x in a..b, |h x| with hI
  set V := ∫ x in a..b, h x ^ 2 with hVd
  have hl : 0 < b - a := sub_pos.mpr hlt
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _
  set m := I / (b - a) with hm
  have hkey : 0 ≤ V - 2 * m * I + m ^ 2 * (b - a) := by
    have h0 : 0 ≤ ∫ x in a..b, (h x ^ 2 - 2 * m * |h x| + m ^ 2) := by
      refine intervalIntegral.integral_nonneg hab fun x _ => ?_
      have : h x ^ 2 - 2 * m * |h x| + m ^ 2 = (|h x| - m) ^ 2 := by rw [sub_sq, sq_abs]; ring
      rw [this]; positivity
    rw [intervalIntegral.integral_add (hi2.sub (hi.abs.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.abs.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    linarith
  have hmI : m * (b - a) = I := by rw [hm]; field_simp
  have hsq : I ^ 2 ≤ V * (b - a) := by
    have : m ^ 2 * (b - a) = m * I := by rw [← hmI]; ring
    rw [this] at hkey
    have : 0 ≤ (V - m * I) * (b - a) := mul_nonneg (by linarith) hl.le
    nlinarith
  have hΛ : 0 ≤ Λ := by linarith
  have h2 : I ^ 2 ≤ (Real.sqrt ς * Λ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hς]
    have : V * (b - a) ≤ (ς * Λ) * Λ :=
      mul_le_mul hV hL hl.le (mul_nonneg hς hΛ)
    nlinarith
  exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) hΛ)

/-- The cell `[log n, log (n+1)]` has length between `1/(2n)` and `1/n`. -/
theorem log_cell {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ)) ≤ Real.log (n + 1 : ℕ) - Real.log n ∧
    Real.log (n + 1 : ℕ) - Real.log n ≤ 1 / n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n := by linarith
  rw [← Real.log_div (by positivity) h1.ne']
  have e : ((n + 1 : ℕ) : ℝ) / n = 1 + 1 / n := by push_cast; field_simp
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
    refine le_trans ?_ this
    push_cast
    rw [inv_div, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [e]
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (n : ℝ)) (by positivity)
    linarith

theorem sum_div_le_int {g : ℕ → ℝ} {ψ : ℝ → ℝ} {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (h0 : ∀ n, 0 ≤ g n)
    (hψ : IntervalIntegrable ψ volume (Real.log A) (Real.log B))
    (hg : ∀ n ∈ Ico A B, ∀ x, Real.log n < x → x < Real.log (n + 1 : ℕ) → g n ≤ ψ x) :
    ∑ n ∈ Ico A B, g n / n ≤ 2 * ∫ x in Real.log A..Real.log B, ψ x := by
  have hmono : ∀ k l : ℕ, 1 ≤ k → k ≤ l → Real.log k ≤ Real.log l := fun k l hk hkl =>
    Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkl)
  have hii : ∀ k ∈ Set.Ico A B, IntervalIntegrable ψ volume (Real.log k) (Real.log (k + 1 : ℕ)) := by
    intro k hk
    refine hψ.mono_set ?_
    rw [Set.uIcc_of_le (hmono _ _ (hA.trans hk.1) (by omega)), Set.uIcc_of_le (hmono _ _ hA hAB)]
    exact Set.Icc_subset_Icc (hmono _ _ hA hk.1) (hmono _ _ (by have := hk.1; omega) hk.2)
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := ψ)
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := A) (n := B) hAB hii
  rw [← h2, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := mem_Ico.mp hn
  have hn1 : 1 ≤ n := hA.trans hn'.1
  have hc := (log_cell hn1).1
  have hle := hmono n (n + 1) hn1 (by omega)
  have h3 : ∫ x in Real.log n..Real.log (n + 1 : ℕ), g n ≤ ∫ x in Real.log n..Real.log (n + 1 : ℕ), ψ x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const (hii n ⟨hn'.1, hn'.2⟩)
      fun x hx => hg n hn x hx.1 hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : 1 / (2 * (n : ℝ)) * g n ≤ (Real.log (n + 1 : ℕ) - Real.log n) * g n :=
    mul_le_mul_of_nonneg_right hc (h0 n)
  have h5 : g n / n = 2 * (1 / (2 * (n : ℝ)) * g n) := by
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- `∑_s s⁻¹ ∑_z G(s, s z)/z ≤ ∑_{n ∈ P} n⁻¹ ∑_{s ∣ n} G(s, n)`. -/
theorem dilate_sum_le {S Z P : Finset ℕ} {G : ℕ → ℕ → ℝ} (hG : ∀ s n, 0 ≤ G s n) (hS : ∀ s ∈ S, 1 ≤ s)
    (hP : ∀ s ∈ S, ∀ z ∈ Z, s * z ∈ P) :
    ∑ s ∈ S, 1 / (s : ℝ) * ∑ z ∈ Z, G s (s * z) / z ≤ ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n := by
  have hR : ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n = ∑ s ∈ S, ∑ n ∈ P with s ∣ n, G s n / n := by
    simp_rw [sum_div, sum_filter]
    exact sum_comm
  rw [hR]
  refine sum_le_sum fun s hs => ?_
  rw [mul_sum]
  have h1 : ∑ z ∈ Z, 1 / (s : ℝ) * (G s (s * z) / z) = ∑ n ∈ Z.image (s * ·), G s n / n := by
    rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (hS s hs) h)]
    refine sum_congr rfl fun z _ => ?_
    push_cast
    rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => div_nonneg (hG s n) n.cast_nonneg
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
  exact mem_filter.mpr ⟨hP s hs z hz, dvd_mul_right s z⟩

/-- `F ∘ ⌊exp⌋ - φ` and its square are integrable when `φ` is continuous on the interval. -/
theorem ii_F_sub {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b)) :
    IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ - φ x) volume a b ∧
    IntervalIntegrable (fun x => (F ⌊Real.exp x⌋₊ - φ x) ^ 2) volume a b := by
  have hF := Sm35.integrable_floor_exp (g := F) (B := 1)
    (fun n => by rw [abs_of_nonneg (F_nonneg n)]; exact F_le_one n) a b
  have hF2 := Sm35.integrable_floor_exp (g := fun n => F n ^ 2) (B := 1)
    (fun n => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (F_nonneg n) (F_le_one n)) a b
  have hφi : IntervalIntegrable φ volume a b := hφ.intervalIntegrable_of_Icc hab
  have hφ2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b :=
    (hφ.pow 2).intervalIntegrable_of_Icc hab
  refine ⟨hF.sub hφi, ?_⟩
  have hp : IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ * φ x) volume a b :=
    hF.mul_continuousOn (by rwa [Set.uIcc_of_le hab])
  refine ((hF2.sub (hp.const_mul 2)).add hφ2).congr fun x _ => ?_
  ring

end E424
