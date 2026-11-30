module

public import E424.Rigidity.Core

@[expose] public section

/-!
# Section 5: auxiliary lemmas for L25 and Proposition D (iii)

Weighted Hölder (4/3, 4), the shift argument of Lemma 25 for one divisor family, and asymptotics.
-/

set_option linter.style.header false
open Finset Filter

namespace E424

/-- Hölder with exponents 4/3 and 4 for the window average, first factor with values in `[0,1]`. -/
theorem E_holder {W : Win} (hL : 0 < W.len) {g h : ℕ → ℝ} {y V : ℝ} (hg : ∀ n, 0 ≤ g n)
    (hg1 : ∀ n, g n ≤ 1) (hy : W.E g ≤ y) (hV : W.E (fun n => h n ^ 4) ≤ V) :
    W.E (fun n => g n * |h n|) ≤ y ^ (3 / 4 : ℝ) * V ^ (1 / 4 : ℝ) := by
  have hw : ∀ n, 0 ≤ g n / n / W.len := fun n => by have := hg n; positivity
  have key := Real.inner_le_weight_mul_Lp_of_nonneg W.pts (p := 4) (by norm_num)
    (fun n => g n / n / W.len) (fun n => |h n|) hw (fun n => abs_nonneg _)
  have e1 : W.E (fun n => g n * |h n|) = ∑ n ∈ W.pts, g n / n / W.len * |h n| := by
    unfold Win.E Win.sum; rw [sum_div]; exact sum_congr rfl fun n _ => by ring
  have e2 : W.E g = ∑ n ∈ W.pts, g n / n / W.len := by
    unfold Win.E Win.sum; rw [sum_div]
  have e3 : ∑ n ∈ W.pts, g n / n / W.len * |h n| ^ (4 : ℝ) ≤ V := by
    refine le_trans ?_ hV
    unfold Win.E Win.sum; rw [sum_div]
    refine sum_le_sum fun n _ => ?_
    have h4 : |h n| ^ (4 : ℝ) = h n ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (by decide : Even 4).pow_abs _
    rw [h4]
    have : g n / n / W.len * h n ^ 4 = g n * (h n ^ 4 / n / W.len) := by ring
    rw [this]
    have h0 : 0 ≤ h n ^ 4 / n / W.len := by positivity
    exact mul_le_of_le_one_left h0 (hg1 n)
  have h3 : 0 ≤ ∑ n ∈ W.pts, g n / n / W.len * |h n| ^ (4 : ℝ) :=
    sum_nonneg fun n _ => mul_nonneg (hw n) (by positivity)
  rw [e1]
  refine key.trans ?_
  rw [← e2, show (1 - (4 : ℝ)⁻¹) = 3 / 4 by norm_num, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hE0 : 0 ≤ W.E g := by rw [e2]; exact sum_nonneg fun n _ => hw n
  have hy0 := hE0.trans hy
  exact mul_le_mul (Real.rpow_le_rpow hE0 hy (by norm_num))
    (Real.rpow_le_rpow h3 e3 (by norm_num)) (by positivity) (by positivity)

theorem rpow34_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)

theorem abs_E_le {W : Win} (hL : 0 < W.len) {g h : ℕ → ℝ} (hgh : ∀ n ∈ W.pts, |g n| ≤ h n) :
    |W.E g| ≤ W.E h := by
  unfold Win.E
  rw [abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (Win.abs_sum_le.trans (Win.sum_mono hgh)) hL.le

theorem rc_le_card (T : Finset ℕ) (n : ℕ) : rc T n ≤ T.card := by
  unfold rc; exact_mod_cast card_filter_le _ _

/-- The shift argument of Lemma 25 for a divisor family `T` and a 54-periodic weight `c`. -/
theorem shift_core {η N0 : ℝ} (hη : 0 < η) {W : Win} (hW : W.Adm η N0) (T : Finset ℕ) {H : ℕ}
    (hH : 1 ≤ H) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1)
    (hcp : ∀ n i, c (n + 54 * i) = c n) {y V v e t : ℝ} (ht : 0 < t)
    (he : e = 4 / (W.lo * W.len)) (hD : ∀ i ∈ Icc 1 H, W.D (54 * i) ≤ y) (hG : W.mu G1 ≤ y)
    (h4 : W.E (fun n => (rc T n - ms T) ^ 4) ≤ V)
    (h2 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤ v) :
    |W.E fun n => c n * f (n - 1) * (ms T - rc T n)| ≤
      2 * ((y + e) ^ (3 / 4 : ℝ) * (V + 54 * H * (ms T + T.card) ^ 4 * e) ^ (1 / 4 : ℝ)) +
        54 * H * (ms T + T.card) * e + (t * v + (1 + e) / t) := by
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have he0 : 0 < e := by rw [he]; positivity
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set M := ms T with hM
  set b : ℝ := M + T.card with hb
  have hM0 : 0 ≤ M := ms_nonneg T
  have hb0 : 0 ≤ b := by positivity
  have hu : ∀ n, |M - rc T n| ≤ b := fun n => by
    have h1 := rc_nonneg T n
    have h2 := rc_le_card T n
    rw [abs_le]; constructor <;> linarith
  set p : ℕ → ℝ := fun n => c n * ind (n % 3 ≠ 2) with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => mul_nonneg (hc0 n) (ind_nonneg _)
  have hp1 : ∀ n, p n ≤ 1 := fun n => mul_le_one₀ (hc1 n) (ind_nonneg _) (ind_le_one _)
  have hpp : ∀ n i, p (n + 54 * i) = p n := fun n i => by
    simp only [hp, hcp]; congr 2; rw [show (n + 54 * i) % 3 = n % 3 by omega]
  have hV : 0 ≤ V := (Win.E_nonneg hL.le fun _ _ => by positivity).trans h4
  have hVe : V ≤ V + 54 * H * b ^ 4 * e := by
    have : 0 ≤ 54 * H * b ^ 4 * e := by positivity
    linarith
  -- step 1: `f(n-1)` to `F(n-1)`
  set X := W.E fun n => p n * F (n - 1) * (M - rc T n) with hX
  set Q := (y + e) ^ (3 / 4 : ℝ) * (V + 54 * H * b ^ 4 * e) ^ (1 / 4 : ℝ) with hQ
  have s1 : |W.E (fun n => c n * f (n - 1) * (M - rc T n)) - X| ≤ Q := by
    rw [hX, ← Win.E_sub]
    have hg : W.E (fun n => ind (n - 1 ∈ G1)) ≤ y + e := by
      have := (abs_le.mp (E_shift_le hη hW 1 (fun n => ind (n - 1 ∈ G1)) 1 fun n => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
      simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
      have h' : W.E (fun n => ind (n ∈ G1)) ≤ y := hG
      linarith
    refine le_trans (abs_E_le hL (h := fun n => ind (n - 1 ∈ G1) * |M - rc T n|) ?_)
      (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) hg ?_)
    · intro n hn
      have hn3 : 2 ≤ n := by
        have h1 := Win.lo_lt_of_mem_pts hlo.le hn
        have h2 : (2 : ℝ) < n := by linarith [hW.three_le]
        exact_mod_cast h2.le
      rw [← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simp only [hp]
      by_cases h3 : n % 3 = 2
      · rw [ind_false (p := n % 3 ≠ 2) (by simpa using h3),
          f_eq_zero_of_not_U (n := n - 1) (fun h => h.2 (by omega))]
        simpa using ind_nonneg _
      · rw [ind_true h3, mul_one, ← mul_sub, abs_mul, abs_of_nonneg (hc0 n)]
        by_cases hG1 : n - 1 ∈ G1
        · rw [ind_true hG1]
          have hab : |f (n - 1) - F (n - 1)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [f_nonneg (n - 1), f_le_one (n - 1), F_nonneg (n - 1), F_le_one (n - 1)]
          exact mul_le_one₀ (hc1 n) (abs_nonneg _) hab
        · have : F (n - 1) = f (n - 1) := by
            by_contra h
            exact hG1 ⟨⟨by omega, by omega⟩, h⟩
          rw [this, sub_self, abs_zero, mul_zero]; exact ind_nonneg _
    · refine le_trans (le_of_eq ?_) (h4.trans hVe)
      congr 1; funext n; ring
  -- step 2: shift by `54 i`
  set q : ℕ → ℝ := fun i => W.E fun n => p n * F (n - 1) * (M - rc T (n + 54 * i)) with hq
  have s2 : ∀ i ∈ Icc 1 H, |X - q i| ≤ 54 * H * b * e + Q := by
    intro i hi
    have hiH : (i : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hi).2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have a1 := E_shift_le hη hW (54 * i) (fun n => p n * F (n - 1) * (M - rc T n)) b fun n => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 n) (F_nonneg _))]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (hu n)
      exact mul_le_one₀ (hp1 n) (F_nonneg _) (F_le_one _)
    rw [← he] at a1
    have a2 : ((54 * i : ℕ) : ℝ) * b * e ≤ 54 * H * b * e := by
      push_cast; gcongr
    have a3 : |W.E (fun n => p (n + 54 * i) * F (n + 54 * i - 1) * (M - rc T (n + 54 * i))) - q i| ≤ Q := by
      rw [hq, ← Win.E_sub]
      have hg : W.E (fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1))) ≤ y + e := by
        have := (abs_le.mp (E_shift_le hη hW 1 (fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1))) 1
          fun n => by rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
        simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
        have h' : W.E (fun n => ind (F (n + 54 * i) ≠ F n)) ≤ y := hD i hi
        linarith
      refine le_trans (abs_E_le hL
        (h := fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1)) * |M - rc T (n + 54 * i)|) ?_)
        (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) hg ?_)
      · intro n hn
        have hn1 := one_le_of_mem_pts hW hn
        rw [hpp, ← sub_mul, abs_mul, ← mul_sub, abs_mul, abs_of_nonneg (hp0 n),
          show n + 54 * i - 1 = n - 1 + 54 * i by omega]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hp1 n)) ?_
        by_cases h : F (n - 1 + 54 * i) = F (n - 1)
        · rw [h, sub_self, abs_zero]; exact ind_nonneg _
        · rw [ind_true h, abs_le]
          constructor <;> linarith [F_nonneg (n - 1), F_le_one (n - 1), F_nonneg (n - 1 + 54 * i),
            F_le_one (n - 1 + 54 * i)]
      · have a4 := (abs_le.mp (E_shift_le hη hW (54 * i) (fun n => (M - rc T n) ^ 4) (b ^ 4) fun n => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu n) 4)).2
        rw [← he] at a4
        have a5 : ((54 * i : ℕ) : ℝ) * b ^ 4 * e ≤ 54 * H * b ^ 4 * e := by
          push_cast; gcongr
        have a6 : W.E (fun n => (M - rc T n) ^ 4) ≤ V := by
          refine le_trans (le_of_eq ?_) h4
          congr 1; funext n; ring
        linarith
    rw [abs_le] at a1 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
  -- step 3: average over `i`
  have s3 : |X - (∑ i ∈ Icc 1 H, q i) / H| ≤ 54 * H * b * e + Q := by
    have e1 : X - (∑ i ∈ Icc 1 H, q i) / H = (∑ i ∈ Icc 1 H, (X - q i)) / H := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    rw [e1, abs_div, abs_of_pos hH0, div_le_iff₀ hH0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum s2).trans (le_of_eq ?_))
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have s4 : |(∑ i ∈ Icc 1 H, q i) / H| ≤ t * v + (1 + e) / t := by
    have e1 : (∑ i ∈ Icc 1 H, q i) / H =
        W.E fun n => p n * F (n - 1) * (M - (∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H) := by
      have e2 : ∑ i ∈ Icc 1 H, q i =
          W.E fun n => ∑ i ∈ Icc 1 H, p n * F (n - 1) * (M - rc T (n + 54 * i)) := by
        simp only [hq]; unfold Win.E; rw [Win.sum_finset_sum, sum_div]
      rw [e2, div_eq_inv_mul, ← Win.E_const_mul]
      congr 1; funext n
      rw [← mul_sum, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    rw [e1]
    refine (abs_E_le hL (h := fun n =>
      t * ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - M) ^ 2 + 1 / t * 1) fun n _ => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 n) (F_nonneg _))]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ (hp1 n) (F_nonneg _) (F_le_one _))) ?_
      rw [abs_sub_comm]
      set z := (∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / (H : ℝ) - M with hz
      rw [← sq_abs z, mul_one]
      have hz0 := abs_nonneg z
      have : t * (t * |z| ^ 2 + 1 / t - |z|) = (t * |z| - 1) ^ 2 + t * |z| := by
        field_simp; ring
      have h3 : 0 ≤ t * (t * |z| ^ 2 + 1 / t - |z|) := by rw [this]; positivity
      linarith [nonneg_of_mul_nonneg_right h3 ht]
    · rw [Win.E_add, Win.E_const_mul, Win.E_const_mul]
      have h1 : W.E (fun _ => (1 : ℝ)) ≤ 1 + e := by
        refine (E_le_const hη hW (c := 1) zero_le_one fun _ _ => le_rfl).trans ?_
        rw [one_mul, he, mul_comm W.len]
        gcongr; norm_num
      have : 1 / t * W.E (fun _ => (1 : ℝ)) ≤ (1 + e) / t := by
        rw [one_div, inv_mul_eq_div]; gcongr
      gcongr
  rw [abs_le] at s1 s3 s4 ⊢
  constructor <;> linarith [s1.1, s1.2, s3.1, s3.2, s4.1, s4.2]

/-- Powers of `log lo` are small against `lo^0.01`. -/
theorem log_pow_small (a : ℝ) (k : ℕ) : ∃ N0 : ℝ, ∀ lo ≥ N0, 1 ≤ lo →
    a * Real.log lo ^ k * lo ^ (-(0.01 : ℝ)) ≤ 1 := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h.bound (show 0 < 1 / (|a| + 1) by positivity))
  refine ⟨N0, fun lo hlo h1 => ?_⟩
  have hb := hN0 lo hlo
  have hl : 0 ≤ Real.log lo := Real.log_nonneg h1
  have hlo0 : 0 < lo := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hb
  rw [Real.rpow_neg hlo0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
  have hk : 0 ≤ Real.log lo ^ k := by positivity
  calc a * Real.log lo ^ k ≤ (|a| + 1) * (1 / (|a| + 1) * lo ^ (0.01 : ℝ)) := by
        refine mul_le_mul (by linarith [le_abs_self a]) hb hk (by positivity)
    _ = _ := by field_simp

/-- All error terms with the factor `4 / (lo len)` are tiny. -/
theorem tiny_le (η : ℝ) (hη : 0 < η) (a : ℝ) (k : ℕ) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    a * Real.log W.lo ^ k * Real.exp (Real.sqrt (Real.log W.lo)) ^ 4 * (4 / (W.lo * W.len)) ≤
      W.lo ^ (-(0.01 : ℝ)) := by
  obtain ⟨N1, h1⟩ := log_pow_small (|a| * (4 / η)) k
  refine ⟨max N1 (Real.exp 256), fun W hW => ?_⟩
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hL := hW.len_pos hη
  have hs := h1 W.lo ((le_max_left _ _).trans hW.le_lo) (by linarith [hW.three_le])
  have hl2 : 256 ≤ Real.log W.lo := by
    rw [Real.le_log_iff_exp_le hlo]; exact (le_max_right _ _).trans hW.le_lo
  set l := Real.log W.lo with hldef
  have e1 : Real.exp (Real.sqrt l) ^ 4 ≤ W.lo ^ (1 / 4 : ℝ) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hlo, ← hldef, Real.exp_le_exp]
    have h16 : 16 ≤ Real.sqrt l := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have := Real.sq_sqrt (show 0 ≤ l by linarith)
    push_cast; nlinarith
  have e2 : 4 / (W.lo * W.len) ≤ 4 / η * W.lo ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
    have : η ≤ W.len := by have := hW.le_len; nlinarith
    rw [mul_comm η]
    gcongr
  have hlk : 0 ≤ l ^ k := by positivity
  calc a * l ^ k * Real.exp (Real.sqrt l) ^ 4 * (4 / (W.lo * W.len))
      ≤ |a| * l ^ k * W.lo ^ (1 / 4 : ℝ) * (4 / η * W.lo ^ (-1 : ℝ)) := by
        gcongr; exact le_abs_self a
    _ = (|a| * (4 / η) * l ^ k * W.lo ^ (-(0.01 : ℝ))) * W.lo ^ (-0.74 : ℝ) := by
        have : W.lo ^ (1 / 4 : ℝ) * W.lo ^ (-1 : ℝ) = W.lo ^ (-(0.01 : ℝ)) * W.lo ^ (-0.74 : ℝ) := by
          rw [← Real.rpow_add hlo, ← Real.rpow_add hlo]; norm_num
        linear_combination (|a| * (4 / η) * l ^ k) * this
    _ ≤ 1 * W.lo ^ (-0.74 : ℝ) := by gcongr
    _ ≤ W.lo ^ (-(0.01 : ℝ)) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [hW.three_le]) (by norm_num)

/-- `lo^{-0.01} ≤ (log lo)^{-k}/a` for large `lo`. -/
theorem lo_rpow_le (η a : ℝ) (k : ℕ) (ha : 0 < a) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    W.lo ^ (-(0.01 : ℝ)) ≤ 1 / (a * Real.log W.lo ^ k) := by
  obtain ⟨N1, h1⟩ := log_pow_small a k
  refine ⟨N1, fun W hW => ?_⟩
  have hs := h1 W.lo hW.le_lo (by linarith [hW.three_le])
  have hl := hW.one_lt_log
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem inv_log_le_edge {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) : 1 / Real.log W.lo ≤ W.edge ^ 2 := by
  have hl := hW.one_lt_log
  rw [one_div, ← Real.rpow_neg_one, Win.edge, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

theorem edge_le_one {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) : W.edge ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hW.one_lt_log.le (by norm_num)

/-- `a ≤ log lo` and `x ≤ a / log lo` with `x^{3/4}`: `(a / log lo)^{3/4} ≤ C edge`. -/
theorem rpow34_le_edge {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : x ≤ a * (1 / Real.log W.lo)) : x ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) * W.edge := by
  have hl := hW.one_lt_log
  refine (Real.rpow_le_rpow hx h (by norm_num)).trans ?_
  rw [Real.mul_rpow ha (by positivity)]
  gcongr
  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by linarith), Win.edge]
  exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

/-- A finite set of positive integers up to `E` has at most `E` elements. -/
theorem card_le_of_le {T : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ s ∈ T, 1 ≤ s ∧ (s : ℝ) ≤ x) :
    (T.card : ℝ) ≤ x := by
  have : T ⊆ Icc 1 ⌊x⌋₊ := fun s hs => mem_Icc.mpr ⟨(h s hs).1, Nat.le_floor (h s hs).2⟩
  have h1 := card_le_card this
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le hx)

end E424
