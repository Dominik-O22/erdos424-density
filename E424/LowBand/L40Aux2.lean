module

public import E424.LowBand.L40Aux
public import E424.Setup.L3log

@[expose] public section

/-!
# Section 9: helpers for Lemma 40, part 2

Sums over integers against integrals of `g (⌊e^x⌋)`, the integral form of `L3_log`, and the
Cauchy-Schwarz step.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- On the cell `[log n, log (n+1)]` the function `g ⌊e^x⌋` is the constant `g n`. -/
theorem cell_int (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Real.log n..Real.log (n + 1 : ℕ), g ⌊Real.exp x⌋₊ = g n * Real.log ((n + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => g n) hlog]
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    congr 1
    push_cast
    rw [Real.log_div (by positivity) hn0.ne']
  · intro x hx
    have h1 : (n : ℝ) ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hn0).mp hx.1).le
    have h3 : Real.exp x < n + 1 := by
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx.2
      push_cast at this; exact this
    have : ⌊Real.exp x⌋₊ = n := (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨h1, h3⟩
    simp only [this]

/-- A sum over integers is at most the integral of the step function, plus `B / m - B / M`. -/
theorem sum_le_int {g : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ g n) (hB : ∀ n, g n ≤ B) {m M : ℕ}
    (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∑ n ∈ Ico m M, g n / n ≤ (∫ x in Real.log m..Real.log M, g ⌊Real.exp x⌋₊) + (B / m - B / M) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := B)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact hB n) u v
  induction M, hmM using Nat.le_induction with
  | base => simp
  | succ M hmM ih =>
    have hM1 : 1 ≤ M := hm.trans hmM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [Finset.sum_Ico_succ_top hmM, ← intervalIntegral.integral_add_adjacent_intervals (hi _ _)
      (hi (Real.log M) (Real.log (M + 1 : ℕ))), cell_int g hM1]
    have hlog : 1 / ((M : ℝ) + 1) ≤ Real.log (((M : ℝ) + 1) / M) := by
      have := Real.one_sub_inv_le_log_of_pos (x := ((M : ℝ) + 1) / M) (by positivity)
      have e : 1 - (((M : ℝ) + 1) / M)⁻¹ = 1 / ((M : ℝ) + 1) := by field_simp; ring
      linarith
    have h1 : g M * (1 / ((M : ℝ) + 1)) ≤ g M * Real.log (((M : ℝ) + 1) / M) :=
      mul_le_mul_of_nonneg_left hlog (h0 M)
    have h2 : g M / M ≤ g M * (1 / ((M : ℝ) + 1)) + B / ((M : ℝ) * (M + 1)) := by
      have : g M / M = g M * (1 / ((M : ℝ) + 1)) + g M / ((M : ℝ) * (M + 1)) := by field_simp
      rw [this]
      gcongr
      exact hB M
    have h3 : B / ((M : ℝ) * (M + 1)) = B / M - B / ((M + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

/-- On `A`, `F` vanishes off `G1`: `ind (n ∈ A) ≤ (1 - F n) + ind (n ∈ G1)`. -/
theorem ind_A_le (n : ℕ) : ind (n ∈ A) ≤ (1 - F n) + ind (n ∈ G1) := by
  have h1 := F_le_one n
  have h2 := ind_nonneg (n ∈ G1)
  by_cases hA : n ∈ A
  · rw [ind_true hA]
    by_cases hG : n ∈ G1
    · rw [ind_true hG]; linarith
    · have hU : n ∈ U := A_subset_U hA
      have hf : f n = 0 := ind_false fun hB => hB.2 hA
      have : F n = f n := by
        by_contra hne; exact hG ⟨hU, hne⟩
      rw [this, hf]; linarith
  · rw [ind_false hA]; linarith

/-- **`L3_log` in integral form**, with the exceptional set `G1`. -/
theorem L3_int : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ u v : ℝ, x0 ≤ u → u ≤ v →
    α * Real.log (v / u) - 3 ≤
      ∫ x in Real.log u..Real.log v, ((1 - F ⌊Real.exp x⌋₊) + ind (⌊Real.exp x⌋₊ ∈ G1)) := by
  obtain ⟨α, hα, hα1, x0, hx0, h3⟩ := L3_log
  refine ⟨α, hα, hα1, max x0 2, le_trans (by norm_num) (le_max_right _ _), fun u v hu huv => ?_⟩
  have hu2 : (2 : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hux : x0 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hlb := h3 u v hux huv
  set φ : ℕ → ℝ := fun n => (1 - F n) + ind (n ∈ G1) with hφ
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => by
    have := F_le_one n; have := ind_nonneg (n ∈ G1); simp only [hφ]; linarith
  have hφ2 : ∀ n, φ n ≤ 2 := fun n => by
    have := F_nonneg n; have := ind_le_one (n ∈ G1); simp only [hφ]; linarith
  set m := ⌊u⌋₊ + 1 with hm
  set M := ⌊v⌋₊ + 1 with hM
  have hum : u < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one u
  have hvM : v < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one v
  have hMv : (M : ℝ) ≤ v + 1 := by
    rw [hM]; push_cast; linarith [Nat.floor_le hv0.le]
  have hm3 : (3 : ℝ) ≤ m := by
    have : (2 : ℝ) ≤ ⌊u⌋₊ := by
      have := Nat.le_floor hu2; exact_mod_cast this
    rw [hm]; push_cast; linarith
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ M := by
    rw [hm, hM]; exact Nat.succ_le_succ (Nat.floor_mono huv)
  have hsum : (Win.mk u v).sum (fun n => ind (n ∈ A)) = ∑ n ∈ Ico m M, ind (n ∈ A) / n := by
    show ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ind (n ∈ A) / n = _
    have : Ioc ⌊u⌋₊ ⌊v⌋₊ = Ico m M := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico, hm, hM]; omega
    rw [this]
  have hle1 : ∑ n ∈ Ico m M, ind (n ∈ A) / n ≤ ∑ n ∈ Ico m M, φ n / n :=
    Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (ind_A_le n) (Nat.cast_nonneg n)
  have hle2 := sum_le_int hφ0 hφ2 hm1 hmM
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => φ ⌊Real.exp x⌋₊) volume a b := fun a b =>
    Sm35.integrable_floor_exp (B := 2) (fun n => by rw [abs_of_nonneg (hφ0 n)]; exact hφ2 n) a b
  have hlu : Real.log u ≤ Real.log m := Real.log_le_log hu0 hum.le
  have hlv : Real.log v ≤ Real.log M := Real.log_le_log hv0 hvM.le
  have hmM' : Real.log m ≤ Real.log M := Real.log_le_log (by linarith) (by exact_mod_cast hmM)
  have hI1 : ∫ x in Real.log m..Real.log M, φ ⌊Real.exp x⌋₊ ≤
      ∫ x in Real.log u..Real.log M, φ ⌊Real.exp x⌋₊ :=
    intervalIntegral.integral_mono_interval hlu hmM' le_rfl
      (Filter.Eventually.of_forall fun x => hφ0 _) (hint _ _)
  have hI2 := intervalIntegral.integral_add_adjacent_intervals (hint (Real.log u) (Real.log v))
    (hint (Real.log v) (Real.log M))
  have hI3 : ∫ x in Real.log v..Real.log M, φ ⌊Real.exp x⌋₊ ≤ 2 * (Real.log M - Real.log v) := by
    have := intervalIntegral.integral_mono_on hlv (hint _ _) (intervalIntegrable_const (c := (2 : ℝ)))
      (fun x _ => hφ2 _)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hI4 : Real.log M - Real.log v ≤ 1 / 2 := by
    rw [← Real.log_div (by linarith) hv0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
    linarith
  have hlogd : Real.log (v / u) = Real.log v - Real.log u := Real.log_div hv0.ne' hu0.ne'
  have h2m : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hM0 : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
  rw [hsum] at hlb
  linarith

/-- The integers of a window as an `Ico`. -/
theorem pts_eq_Ico (W : Win) : W.pts = Ico (⌊W.lo⌋₊ + 1) (⌊W.hi⌋₊ + 1) := by
  ext n; simp only [Win.pts, Finset.mem_Ioc, Finset.mem_Ico]; omega

/-- The sum over a window is at most the integral over a subinterval plus edges. -/
theorem win_sum_le {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) {W : Win}
    (hlt : W.lo < W.hi) {a b : ℝ}
    (ha : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a) (hb : b ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ)) :
    W.sum g ≤ (∫ x in a..b, g ⌊Real.exp x⌋₊) + (a - Real.log (⌊W.lo⌋₊ + 1 : ℕ)) +
      (Real.log (⌊W.hi⌋₊ + 1 : ℕ) - b) + 1 := by
  have hm1 : 1 ≤ ⌊W.lo⌋₊ + 1 := by omega
  have hmM : ⌊W.lo⌋₊ + 1 ≤ ⌊W.hi⌋₊ + 1 := Nat.succ_le_succ (Nat.floor_mono hlt.le)
  have hs := sum_le_int h0 h1 hm1 hmM
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := 1)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact h1 n) u v
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (Real.log (⌊W.lo⌋₊ + 1 : ℕ)) a) (hi a b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hi (Real.log (⌊W.lo⌋₊ + 1 : ℕ)) b) (hi b (Real.log (⌊W.hi⌋₊ + 1 : ℕ)))
  have e1 : ∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..a, g ⌊Real.exp x⌋₊ ≤ a - Real.log (⌊W.lo⌋₊ + 1 : ℕ) := by
    have := intervalIntegral.integral_mono_on ha (hi _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => h1 _)
    simpa using this
  have e2 : ∫ x in b..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊ ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ) - b := by
    have := intervalIntegral.integral_mono_on hb (hi _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => h1 _)
    simpa using this
  have hmpos : (0 : ℝ) < ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hMpos : (0 : ℝ) ≤ 1 / ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hmle : 1 / ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]; exact_mod_cast hm1
  rw [Win.sum, pts_eq_Ico]
  have e3 : (1 : ℝ) / ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) - 1 / ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) ≤ 1 := by linarith
  have e4 : (∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊) =
      (∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..a, g ⌊Real.exp x⌋₊) + (∫ x in a..b, g ⌊Real.exp x⌋₊) +
      ∫ x in b..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊ := by
    linarith
  simp only [one_div] at e3 hs
  linarith

/-- An integral over a subinterval is at most the sum over the window. -/
theorem win_int_le {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) {W : Win}
    (hlt : W.lo < W.hi) {a b : ℝ}
    (ha : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a) (hab : a ≤ b) (hb : b ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ)) :
    (∫ x in a..b, g ⌊Real.exp x⌋₊) ≤ W.sum g := by
  have hm1 : 1 ≤ ⌊W.lo⌋₊ + 1 := by omega
  have hmM : ⌊W.lo⌋₊ + 1 ≤ ⌊W.hi⌋₊ + 1 := Nat.succ_le_succ (Nat.floor_mono hlt.le)
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := 1)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact h1 n) u v
  rw [Win.sum, pts_eq_Ico]
  refine le_trans ?_ (Sm35.int_floor h0 h1 hm1 hmM)
  exact intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun x => h0 _) (hi _ _)

/-- Cauchy-Schwarz in the form `∫ |u| ≤ λ D` when `∫ u² ≤ λ² D` and `q - p ≤ D`. -/
theorem l1_le {u : ℝ → ℝ} {p q lam D : ℝ} (hpq : p ≤ q) (hlam : 0 < lam) (hD : q - p ≤ D)
    (h1 : IntervalIntegrable (fun x => |u x|) volume p q)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume p q)
    (hsq : ∫ x in p..q, u x ^ 2 ≤ lam ^ 2 * D) :
    ∫ x in p..q, |u x| ≤ lam * D := by
  have hpt : ∀ x ∈ Set.Icc p q, |u x| ≤ lam / 2 + u x ^ 2 / (2 * lam) := by
    intro x _
    rw [← sub_nonneg]
    have : lam / 2 + u x ^ 2 / (2 * lam) - |u x| = (|u x| - lam) ^ 2 / (2 * lam) := by
      have : u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
      rw [this]; field_simp; ring
    rw [this]; positivity
  have h3 := intervalIntegral.integral_mono_on hpq h1
    ((intervalIntegrable_const (c := lam / 2)).add (h2.div_const (2 * lam))) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.div_const (2 * lam))] at h3
  have h5 : ∫ x in p..q, u x ^ 2 / (2 * lam) = (∫ x in p..q, u x ^ 2) / (2 * lam) :=
    intervalIntegral.integral_div _ _
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
  rw [h5] at h3
  have h4 : (∫ x in p..q, u x ^ 2) / (2 * lam) ≤ lam / 2 * D := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

end E424
