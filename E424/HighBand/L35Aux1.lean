module

public import E424.DirichletError.Basic
public import E424.Tools.T4
public import E424.Tools.T11

@[expose] public section

/-!
# Lemma 35, part 1: the triangle kernel, Riemann sums over `log n`, bounds for `F̄`
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424.Sm35

/- ## The triangle kernel -/

theorem tri_nonneg {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : 0 ≤ tri r u :=
  mul_nonneg hr (le_max_left _ _)

theorem tri_le {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : tri r u ≤ r := by
  unfold tri
  have : max 0 (1 - r * |u|) ≤ 1 := max_le zero_le_one (by nlinarith [abs_nonneg u])
  nlinarith

theorem tri_eq_zero {r u : ℝ} (hr : 0 < r) (h : 1 / r ≤ |u|) : tri r u = 0 := by
  rw [div_le_iff₀ hr] at h
  unfold tri
  rw [max_eq_left (by linarith), mul_zero]

theorem lt_of_tri_ne_zero {r u : ℝ} (hr : 0 < r) (h : tri r u ≠ 0) : |u| < 1 / r := by
  by_contra hc
  exact h (tri_eq_zero hr (not_lt.mp hc))

theorem tri_lip {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) : |tri r u - tri r v| ≤ r ^ 2 * |u - v| := by
  unfold tri
  rw [← mul_sub, abs_mul, abs_of_nonneg hr, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have h1 : |max 0 (1 - r * |u|) - max 0 (1 - r * |v|)| ≤ |(1 - r * |u|) - (1 - r * |v|)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs (1 - r * |u|) (1 - r * |v|) 0
  refine h1.trans ?_
  have : (1 - r * |u|) - (1 - r * |v|) = r * (|v| - |u|) := by ring
  rw [this, abs_mul, abs_of_nonneg hr, abs_sub_comm u v]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le v u) hr

theorem continuous_tri (r : ℝ) : Continuous (tri r) := by
  unfold tri; fun_prop

theorem integral_tri {r : ℝ} (hr : 0 < r) : ∫ u, tri r u = 1 := by
  have h := T11_fourier_tri r 0 hr
  simp only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, zero_div,
    Real.sinc_zero, one_pow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/- ## Counting -/

theorem card_le {M : ℕ} {a b : ℝ} (h : a ≤ b) :
    (((Icc 1 M).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b).card : ℝ) ≤ b - a + 1 := by
  by_cases hb : 0 ≤ b
  · have hsub : ((Icc 1 M).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b) ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_Icc]
      exact ⟨Nat.ceil_le.mpr hn.2.1, Nat.le_floor hn.2.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : ((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) ≤ b - a + 1 := by
      rcases le_total ⌈a⌉₊ (⌊b⌋₊ + 1) with h3 | h3
      · rw [Nat.cast_sub h3]
        push_cast
        have := Nat.floor_le hb
        have := Nat.le_ceil a
        linarith
      · rw [Nat.sub_eq_zero_of_le h3]; push_cast; linarith
    exact le_trans (by exact_mod_cast h1) h2
  · rw [filter_false_of_mem]
    · simp; linarith
    · rintro n _ ⟨_, h2⟩
      exact hb ((Nat.cast_nonneg n).trans h2)

/-- `e^δ ≤ 1 + δ + δ²`. -/
theorem exp_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.mp this).2
  linarith

/-- The `n` with `|x - log n| ≤ δ`. -/
theorem near {x δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n) (h : |x - Real.log n| ≤ δ) :
    Real.exp x * (1 - δ) ≤ n ∧ (n : ℝ) ≤ Real.exp x * (1 + 2 * δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at h
  have e : (n : ℝ) = Real.exp x * Real.exp (Real.log n - x) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log hn0]
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
    have := Real.add_one_le_exp (Real.log n - x)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
    calc Real.exp (Real.log n - x) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + δ + δ ^ 2 := exp_le h0 h1
      _ ≤ 1 + 2 * δ := by nlinarith

/- ## Riemann sum -/

theorem cell {r : ℝ} (hr : 1 ≤ r) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - tri r (x - Real.log n) / n| ≤
      2 * r ^ 2 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set d := Real.log (n + 1 : ℕ) - Real.log n with hd
  have hd' : d = Real.log (1 + 1 / n) := by
    rw [hd, ← Real.log_div (by positivity) hn0.ne']; push_cast; congr 1; field_simp
  have hd1 : d ≤ 1 / n := by
    rw [hd']; have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity); linarith
  have hd0 : 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2 ≤ d := by
    rw [hd']
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    refine le_trans ?_ this
    rw [← sub_nonneg]
    have : 1 - (1 + 1 / (n : ℝ))⁻¹ - (1 / n - 1 / (n : ℝ) ^ 2) = 1 / ((n : ℝ) ^ 2 * (n + 1)) := by
      field_simp; ring
    rw [this]; positivity
  have hdpos : 0 ≤ d := by
    rw [hd']; exact Real.log_nonneg (by linarith [show 0 < 1 / (n : ℝ) by positivity])
  have hle : Real.log n ≤ Real.log (n + 1 : ℕ) := by linarith
  have e1 : (∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - d * tri r (x - Real.log n) =
      ∫ u in Real.log n..Real.log (n + 1 : ℕ), (tri r (x - u) - tri r (x - Real.log n)) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul]
    · exact ((continuous_tri r).comp (by fun_prop)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  have h1 : |(∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - d * tri r (x - Real.log n)| ≤
      r ^ 2 * (1 / n) * (1 / n) := by
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.log n)
      (b := Real.log (n + 1 : ℕ)) (C := r ^ 2 * (1 / n))
      (f := fun u => tri r (x - u) - tri r (x - Real.log n)) (fun u hu => by
        rw [Set.uIoc_of_le hle] at hu
        rw [Real.norm_eq_abs]
        refine (tri_lip (by linarith) _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2])
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg hdpos]; exact hd1
  have h2 : |d * tri r (x - Real.log n) - tri r (x - Real.log n) / n| ≤ r * (1 / (n : ℝ) ^ 2) := by
    have : d * tri r (x - Real.log n) - tri r (x - Real.log n) / n =
      tri r (x - Real.log n) * (d - 1 / n) := by ring
    rw [this, abs_mul, abs_of_nonneg (tri_nonneg (by linarith) _)]
    refine mul_le_mul (tri_le (by linarith) _) ?_ (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> [linarith; linarith [show 0 < 1 / (n : ℝ) ^ 2 by positivity]]
  have h3 := abs_sub_le (∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u))
    (d * tri r (x - Real.log n)) (tri r (x - Real.log n) / n)
  refine h3.trans ((add_le_add h1 h2).trans ?_)
  have : r ^ 2 * (1 / n) * (1 / n) + r * (1 / (n : ℝ) ^ 2) = (r ^ 2 + r) / (n : ℝ) ^ 2 := by
    field_simp
  rw [this]
  gcongr
  nlinarith

/-- `∑ tri_r(x - log n) / n = 1 + O(r e^{-x})`. -/
theorem riemann {r : ℝ} (hr : 10 ≤ r) {x : ℝ} (hx : r ≤ Real.exp x) {M : ℕ}
    (hM : Real.exp (x + 1) ≤ M) :
    |(∑ n ∈ Icc 1 M, tri r (x - Real.log n) / n) - 1| ≤ 40 * r / Real.exp x := by
  have hr0 : 0 < r := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  have hδ0 : 0 < 1 / r := by positivity
  have hxlog : Real.log r ≤ x := by
    rw [← Real.log_exp x]; exact Real.log_le_log hr0 hx
  have hx1 : 1 ≤ x := by
    refine le_trans ?_ hxlog
    rw [Real.le_log_iff_exp_le hr0]; linarith [Real.exp_one_lt_d9]
  have hM0 : 0 < (M : ℝ) := (Real.exp_pos _).trans_le hM
  have hMlog : x + 1 ≤ Real.log (M + 1 : ℕ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; push_cast; linarith
  -- the integral as a sum over cells
  have h1 : ∫ u in Real.log (1 : ℕ)..Real.log (M + 1 : ℕ), tri r (x - u) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · rw [integral_sub_left_eq_self (tri r) volume x, integral_tri hr0]
    · intro u hu
      have := abs_lt.mp (lt_of_tri_ne_zero hr0 hu)
      simp only [Nat.cast_one, Real.log_one, Set.mem_Ioc]
      constructor <;> linarith
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := fun u => tri r (x - u))
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := 1) (n := M + 1) (by omega)
    (fun k _ => ((continuous_tri r).comp (by fun_prop)).intervalIntegrable _ _)
  rw [h1] at h2
  have hIco : Ico 1 (M + 1) = Icc 1 M := by ext; simp
  rw [hIco] at h2
  rw [← h2, ← sum_sub_distrib]
  set S := (Icc 1 M).filter fun n : ℕ => X * (1 - 1 / r) - 1 ≤ n ∧ (n : ℝ) ≤ X * (1 + 2 * (1 / r))
    with hS
  have h3 : ∀ n ∈ Icc 1 M, |tri r (x - Real.log n) / n -
      ∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)| ≤
      if X * (1 - 1 / r) - 1 ≤ n ∧ (n : ℝ) ≤ X * (1 + 2 * (1 / r)) then 8 * r ^ 2 / X ^ 2 else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    split_ifs with hc
    · rw [abs_sub_comm]
      refine (cell (by linarith) x hn1).trans ?_
      have : X / 2 ≤ n := by
        have : X * (1 / r) ≤ X * (1 / 10) := by gcongr
        nlinarith [hc.1]
      calc 2 * r ^ 2 / (n : ℝ) ^ 2 ≤ 2 * r ^ 2 / (X / 2) ^ 2 := by gcongr
        _ = 8 * r ^ 2 / X ^ 2 := by field_simp; ring
    · rw [not_and_or, not_le, not_le] at hc
      have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
      have hz : ∀ u ∈ Set.Icc (Real.log n) (Real.log (n + 1 : ℕ)), tri r (x - u) = 0 := by
        intro u hu
        by_contra hne
        have hlt := abs_lt.mp (lt_of_tri_ne_zero hr0 hne)
        rcases hc with hc | hc
        · have h4 : Real.exp u ≤ n + 1 := by
            have := Real.exp_le_exp.mpr hu.2
            rwa [Real.exp_log (by positivity), Nat.cast_add, Nat.cast_one] at this
          have h5 : X * (1 - 1 / r) ≤ Real.exp u := by
            have e : Real.exp u = X * Real.exp (u - x) := by rw [hX, ← Real.exp_add]; ring_nf
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ hX0.le
            have := Real.add_one_le_exp (u - x)
            linarith
          linarith
        · have h4 : (n : ℝ) ≤ Real.exp u := by
            have := Real.exp_le_exp.mpr hu.1
            rwa [Real.exp_log hn0] at this
          have h5 : Real.exp u ≤ X * (1 + 2 * (1 / r)) := by
            have e : Real.exp u = X * Real.exp (u - x) := by rw [hX, ← Real.exp_add]; ring_nf
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ hX0.le
            calc Real.exp (u - x) ≤ Real.exp (1 / r) := Real.exp_le_exp.mpr (by linarith)
              _ ≤ 1 + 1 / r + (1 / r) ^ 2 := exp_le hδ0.le (by linarith)
              _ ≤ _ := by nlinarith
          linarith
      rw [hz _ ⟨le_rfl, hlog⟩]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun u hu => by
        rw [Set.uIcc_of_le hlog] at hu; exact hz u hu)]
      simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard := card_le (M := M) (a := X * (1 - 1 / r) - 1) (b := X * (1 + 2 * (1 / r))) (by
    have : 0 ≤ X * (1 / r) := by positivity
    nlinarith)
  have hXr : 1 ≤ X * (1 / r) := by rw [mul_one_div, le_div_iff₀ hr0]; linarith
  calc _ ≤ (X * (1 + 2 * (1 / r)) - (X * (1 - 1 / r) - 1) + 1) * (8 * r ^ 2 / X ^ 2) := by gcongr
    _ ≤ (5 * (X * (1 / r))) * (8 * r ^ 2 / X ^ 2) := by gcongr; nlinarith
    _ = 40 * r / X := by field_simp; ring

/- ## `F̄` -/

theorem Fb_eq {Q x : ℝ} (hQ : 1 ≤ Q) {M : ℕ} (hM : Real.exp (x + 1) ≤ M) :
    Fb Q x = ∑ n ∈ Icc 1 M, F n / n * tri Q (x - Real.log n) := by
  unfold Fb
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_of_le hM)) fun n hn hn' => ?_
  rw [mem_Icc] at hn hn'
  have h1 : ⌊Real.exp (x + 1)⌋₊ < n := by
    by_contra hc; exact hn' ⟨hn.1, not_lt.mp hc⟩
  have h2 := (Nat.floor_lt (Real.exp_pos _).le).mp h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h3 : x + 1 < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr h2
  rw [tri_eq_zero (by linarith), mul_zero]
  have : 1 / Q ≤ 1 := (div_le_one (by linarith)).mpr hQ
  rw [abs_sub_comm]
  exact this.trans ((by linarith : 1 ≤ Real.log n - x).trans (le_abs_self _))

theorem Fb_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (x : ℝ) : 0 ≤ Fb Q x :=
  sum_nonneg fun n _ => mul_nonneg (div_nonneg (F_nonneg n) n.cast_nonneg) (tri_nonneg hQ _)

theorem Fb_le {Q x : ℝ} (hQ : 10 ≤ Q) (hx : Q ≤ Real.exp x) : Fb Q x ≤ 1 + 40 * Q / Real.exp x := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (x + 1))
  rw [Fb_eq (by linarith) hM]
  have h := (abs_le.mp (riemann hQ hx hM)).2
  have : ∑ n ∈ Icc 1 M, F n / n * tri Q (x - Real.log n) ≤
      ∑ n ∈ Icc 1 M, tri Q (x - Real.log n) / n := by
    refine sum_le_sum fun n _ => ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    have := tri_nonneg (r := Q) (by linarith) (x - Real.log n)
    nlinarith [F_le_one n]
  linarith

theorem Fb_lip_near {Q x x' : ℝ} (hQ : 100 ≤ Q) (hx : 10 * Q ≤ Real.exp x) (hle : x ≤ x')
    (h : x' - x ≤ 1 / (2 * Q)) : |Fb Q x - Fb Q x'| ≤ 4 * Q * |x - x'| := by
  have hQ0 : 0 < Q := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  obtain ⟨M, hM⟩ := exists_nat_ge (max (Real.exp (x + 1)) (Real.exp (x' + 1)))
  rw [Fb_eq (by linarith) ((le_max_left _ _).trans hM), Fb_eq (by linarith) ((le_max_right _ _).trans hM),
    ← sum_sub_distrib]
  set δ := 1 / Q with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; gcongr
  have hhalf : 1 / (2 * Q) = δ / 2 := by rw [hδ]; field_simp
  rw [hhalf] at h
  have h3 : ∀ n ∈ Icc 1 M, |F n / n * tri Q (x - Real.log n) - F n / n * tri Q (x' - Real.log n)| ≤
      if X * (1 - δ) ≤ n ∧ (n : ℝ) ≤ X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2) then
        1 / (X * (1 - δ)) * (Q ^ 2 * |x - x'|) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : (n : ℝ) = X * Real.exp (Real.log n - x) := by
      rw [hX, ← Real.exp_add, add_sub_cancel, Real.exp_log hn0]
    split_ifs with hc
    · rw [← mul_sub, abs_mul]
      have hX1 : 0 < X * (1 - δ) := mul_pos hX0 (by linarith)
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_of_nonneg (div_nonneg (F_nonneg n) hn0.le)]
        calc F n / n ≤ 1 / n := by gcongr; exact F_le_one n
          _ ≤ _ := one_div_le_one_div_of_le hX1 hc.1
      · refine (tri_lip hQ0.le _ _).trans (le_of_eq ?_)
        rw [sub_sub_sub_cancel_right]
    · have hz : ∀ y, x ≤ y → y ≤ x' → tri Q (y - Real.log n) = 0 := by
        intro y hy1 hy2
        by_contra hne
        have hlt := abs_lt.mp (lt_of_tri_ne_zero hQ0 hne)
        refine hc ⟨?_, ?_⟩
        · rw [e]
          refine mul_le_mul_of_nonneg_left ?_ hX0.le
          have := Real.add_one_le_exp (Real.log n - x)
          linarith
        · rw [e]
          refine mul_le_mul_of_nonneg_left ?_ hX0.le
          calc Real.exp (Real.log n - x) ≤ Real.exp (3 / 2 * δ) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1 + 3 / 2 * δ + (3 / 2 * δ) ^ 2 := exp_le (by positivity) (by linarith)
            _ ≤ _ := by nlinarith
      rw [hz x le_rfl hle, hz x' hle le_rfl]; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard := card_le (M := M) (a := X * (1 - δ)) (b := X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2)) (by
    refine mul_le_mul_of_nonneg_left ?_ hX0.le
    nlinarith)
  have hX1 : 0 < 1 - δ := by linarith
  have hXr : 1 ≤ X * δ / 10 := by
    rw [hδ, mul_one_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hc2 : X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2) - X * (1 - δ) + 1 ≤ 3 * (X * δ) := by
    have : X * δ * δ ≤ X * δ * (1 / 100) := by gcongr
    nlinarith
  calc _ ≤ 3 * (X * δ) * (1 / (X * (1 - δ)) * (Q ^ 2 * |x - x'|)) := by gcongr; linarith
    _ = 3 * δ / (1 - δ) * (Q ^ 2 * |x - x'|) := by field_simp
    _ ≤ 4 * δ * (Q ^ 2 * |x - x'|) := by
        gcongr
        rw [div_le_iff₀ hX1]; nlinarith
    _ = 4 * Q * |x - x'| := by rw [hδ]; field_simp

theorem Fb_lip {Q x x' : ℝ} (hQ : 100 ≤ Q) (hx : 40 * Q ≤ Real.exp x) (hx' : 40 * Q ≤ Real.exp x') :
    |Fb Q x - Fb Q x'| ≤ 4 * Q * |x - x'| := by
  have hQ0 : 0 < Q := by linarith
  wlog hle : x ≤ x' generalizing x x'
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hx' hx (le_of_not_ge hle)
  by_cases h : x' - x ≤ 1 / (2 * Q)
  · exact Fb_lip_near hQ (by linarith) hle h
  · have b : ∀ y, 40 * Q ≤ Real.exp y → 0 ≤ Fb Q y ∧ Fb Q y ≤ 2 := by
      intro y hy
      refine ⟨Fb_nonneg hQ0.le y, (Fb_le (by linarith) (by linarith)).trans ?_⟩
      have : 40 * Q / Real.exp y ≤ 1 := (div_le_one (Real.exp_pos y)).mpr hy
      linarith
    have h1 := b x hx
    have h2 := b x' hx'
    have h3 : |Fb Q x - Fb Q x'| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    refine h3.trans ?_
    rw [not_le] at h
    have h4 : 1 / (2 * Q) ≤ |x - x'| := by rw [abs_sub_comm]; exact h.le.trans (le_abs_self _)
    calc (2 : ℝ) = 4 * Q * (1 / (2 * Q)) := by field_simp; norm_num
      _ ≤ _ := by gcongr

/-- Bounds for `F̄` in the range of Lemma 35. -/
theorem bounds : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ x, Real.log lo + 1 ≤ x →
    0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 1 + lo ^ (-(0.4 : ℝ)) ∧
    ∀ x', Real.log lo + 1 ≤ x' → |Fb (Qs lo) x - Fb (Qs lo) x'| ≤ 4 * Qs lo * |x - x'| := by
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, 100 ≤ lo ^ (0.59 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, 40 ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N0, h⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (Filter.eventually_ge_atTop 1)))
  refine ⟨N0, fun lo hlo x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h lo hlo
  have hlo0 : 0 < lo := by linarith
  have hQ : 100 ≤ Qs lo := h1
  have key : 40 * Qs lo ≤ lo * lo ^ (-(0.4 : ℝ)) := by
    calc 40 * Qs lo ≤ lo ^ (0.01 : ℝ) * lo ^ (0.59 : ℝ) := by unfold Qs; gcongr
      _ = lo ^ (1 : ℝ) * lo ^ (-(0.4 : ℝ)) := by
          rw [← Real.rpow_add hlo0, ← Real.rpow_add hlo0]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have hle1 : lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)
  have hexp : ∀ y, Real.log lo + 1 ≤ y → lo ≤ Real.exp y := by
    intro y hy
    rw [← Real.log_le_iff_le_exp hlo0]; linarith
  have hQ' : ∀ y, Real.log lo + 1 ≤ y → 40 * Qs lo ≤ Real.exp y := by
    intro y hy
    refine key.trans (le_trans ?_ (hexp y hy))
    nlinarith
  refine ⟨Fb_nonneg (by linarith) x, ?_, fun x' hx' => Fb_lip hQ (hQ' x hx) (hQ' x' hx')⟩
  refine (Fb_le (by linarith) (by linarith [hQ' x hx])).trans ?_
  have : 40 * Qs lo / Real.exp x ≤ lo ^ (-(0.4 : ℝ)) := by
    rw [div_le_iff₀ (Real.exp_pos x)]
    refine key.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp x hx) (by positivity)
  linarith

end E424.Sm35
