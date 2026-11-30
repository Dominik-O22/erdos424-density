module

public import E424.DirichletError.L29AuxC
public import E424.Tools.T4

@[expose] public section

/-!
# L29, step 4: summation over the dyadic scales of a window, and `e_2` by the mean value theorem
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

theorem dy_spec {W : Win} {k : ℕ} (hk : k ∈ W.dy) : 4 * W.lo ≤ 2 ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi :=
  (mem_filter.mp hk).2

/-- The dyadic pieces overlap at most twice. -/
theorem dy_overlap (W : Win) (hlo : 0 < W.lo) (s : ℕ → Finset ℕ)
    (hs : ∀ k ∈ W.dy, ∀ p ∈ s k, (2 : ℝ) ^ k < p ∧ (p : ℝ) < 4 * 2 ^ k) (G : ℕ → ℝ)
    (hG : ∀ n, 0 ≤ G n) : ∑ k ∈ W.dy, ∑ p ∈ s k, G p / p ≤ 2 * W.sum G := by
  have hG' : ∀ p : ℕ, 0 ≤ G p / p := fun p => div_nonneg (hG p) (Nat.cast_nonneg p)
  have h1 : ∀ k ∈ W.dy, ∑ p ∈ s k, G p / p ≤
      ∑ p ∈ W.pts, if 2 ^ k < p ∧ p < 2 ^ (k + 2) then G p / p else 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := dy_spec hk
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hG' p
    obtain ⟨h2, h3⟩ := hs k hk p hp
    rw [mem_filter, Win.mem_pts hlo.le (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, by exact_mod_cast h2, ?_⟩
    have : (p : ℝ) < 2 ^ (k + 2) := by rw [pow_add]; linarith
    exact_mod_cast this
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, Win.sum, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG' p)
  have hsub : (W.dy.filter fun k => 2 ^ k < p ∧ p < 2 ^ (k + 2)) ⊆
      Icc (Nat.log 2 p - 1) (Nat.log 2 p) := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := mem_filter.mp hk
    have hp : p ≠ 0 := by rintro rfl; exact absurd h2 (Nat.not_lt_zero _)
    have h4 := Nat.le_log_of_pow_le (by norm_num) h2.le
    have h5 := Nat.log_lt_of_lt_pow hp h3
    rw [mem_Icc]; omega
  have := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : _ ≤ 2)
  exact_mod_cast this

theorem dy_card (W : Win) (hlo : 0 < W.lo) (hlen : 0 ≤ W.len) : (W.dy.card : ℝ) ≤ 2 * W.len := by
  rcases W.dy.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty]; push_cast; linarith
  · obtain ⟨k0, hk0⟩ := hne
    obtain ⟨h1, h2⟩ := dy_spec hk0
    have hp : (0 : ℝ) < 2 ^ k0 := by positivity
    have hhi : 0 < W.hi := by linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2' : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    set a := W.dy.min' ⟨k0, hk0⟩ with ha
    set b := W.dy.max' ⟨k0, hk0⟩ with hb
    have hab : a ≤ b := min'_le_max' _ _
    obtain ⟨ha1, -⟩ := dy_spec (W.dy.min'_mem ⟨k0, hk0⟩)
    obtain ⟨-, hb2⟩ := dy_spec (W.dy.max'_mem ⟨k0, hk0⟩)
    rw [← ha] at ha1
    rw [← hb] at hb2
    have hcard : W.dy.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      exact card_le_card fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
    have hcard' : (W.dy.card : ℝ) ≤ b + 1 - a := by
      refine (Nat.cast_le.mpr hcard).trans (le_of_eq ?_)
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (2 : ℝ) ^ b * 64 ≤ W.hi / W.lo * 2 ^ a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
      have : (0 : ℝ) < 2 ^ b := by positivity
      nlinarith [mul_le_mul hb2 ha1 (by positivity) hhi.le]
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow] at h4
    change _ ≤ W.len + _ at h4
    push_cast at h4
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith

/-- Cauchy-Schwarz for window averages of `ind * u²`. -/
theorem window_cs (W : Win) (hlen : 0 < W.len) (q : ℕ → Prop) (u : ℕ → ℝ) {y V : ℝ}
    (hy : W.E (fun n => ind (q n)) ≤ y) (hV : W.E (fun n => u n ^ 4) ≤ V) :
    W.sum (fun n => ind (q n) * u n ^ 2) ≤ W.len * Real.sqrt (y * V) := by
  have hy0 : 0 ≤ W.E (fun n => ind (q n)) := Win.E_nonneg hlen.le fun _ _ => ind_nonneg _
  have hV0 : 0 ≤ W.E (fun n => u n ^ 4) := Win.E_nonneg hlen.le fun _ _ => by positivity
  have hind : ∀ n, ind (q n) ^ 2 = ind (q n) := fun n => by unfold ind; split_ifs <;> norm_num
  have h := Real.sum_mul_le_sqrt_mul_sqrt W.pts (fun n => ind (q n) / Real.sqrt n)
    (fun n => u n ^ 2 / Real.sqrt n)
  have e1 : ∀ n ∈ W.pts, ind (q n) / Real.sqrt n * (u n ^ 2 / Real.sqrt n) =
      ind (q n) * u n ^ 2 / n := fun n _ => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have e2 : ∀ n ∈ W.pts, (ind (q n) / Real.sqrt n) ^ 2 = ind (q n) / n := fun n _ => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), hind]
  have e3 : ∀ n ∈ W.pts, (u n ^ 2 / Real.sqrt n) ^ 2 = u n ^ 4 / n := fun n _ => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  change W.sum (fun n => ind (q n) * u n ^ 2) ≤ Real.sqrt (W.sum fun n => ind (q n)) *
    Real.sqrt (W.sum fun n => u n ^ 4) at h
  refine h.trans ?_
  rw [Win.sum_eq_E_mul hlen, Win.sum_eq_E_mul hlen, ← Real.sqrt_mul (by positivity)]
  have e4 : W.len * Real.sqrt (y * V) = Real.sqrt (W.len ^ 2 * (y * V)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlen.le]
  rw [e4]
  refine Real.sqrt_le_sqrt ?_
  calc _ = W.len ^ 2 * (W.E (fun n => ind (q n)) * W.E (fun n => u n ^ 4)) := by ring
    _ ≤ _ := by gcongr; exact hy0.trans hy

/-- Sum of `Dsum` over the dyadic scales. -/
theorem Dsum_total (W : Win) (hlo : 0 < W.lo) (hlen : 0 < W.len) (S : Finset ℕ) {H y V : ℝ} (hH : 1 ≤ H)
    (hy : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ y)
    (hV : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ V) :
    ∑ k ∈ W.dy, Dsum S (2 ^ k) H ≤ 16 * H * W.len * Real.sqrt (y * V) := by
  unfold Dsum
  rw [sum_comm]
  have h1 : ∀ h ∈ Icc 1 ⌊8 * H⌋₊, ∑ k ∈ W.dy, ∑ p ∈ Icc ⌈(2 : ℝ) ^ k / 2⌉₊ ⌊4 * (2 : ℝ) ^ k⌋₊ with
      (2 : ℝ) ^ k < (p : ℕ) ∧ (p : ℝ) < 4 * 2 ^ k,
      ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p ≤ 2 * (W.len * Real.sqrt (y * V)) := by
    intro h hh
    have hh' : (h : ℝ) ≤ 8 * H := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hh).2
    refine (dy_overlap W hlo _ (fun k _ p hp => (mem_filter.mp hp).2)
      (fun p => ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2)
      fun p => mul_nonneg (ind_nonneg _) (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (window_cs W hlen (fun n => F (n + h) ≠ F n)
      (fun n => ms S - rc S (n + h)) (hy h hh') (hV h hh')) (by norm_num)
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : (⌊8 * H⌋₊ : ℝ) ≤ 8 * H := Nat.floor_le (by linarith)
  have : 0 ≤ W.len * Real.sqrt (y * V) := by positivity
  nlinarith

/-- `∑_{s ∣ n} (F n - F (n/s))`. -/
noncomputable def e2 (S : Finset ℕ) (n : ℕ) : ℝ := ∑ s ∈ S with s ∣ n, (F n - F (n / s))

theorem e2_sq_le (S : Finset ℕ) (n : ℕ) : e2 S n ^ 2 ≤ rc S n * badCount S n := by
  have h1 : |e2 S n| ≤ badCount S n := by
    rw [badCount_eq]; exact abs_sum_le_sum_abs _ _
  have h2 : badCount S n ≤ rc S n := by
    rw [rc_eq_sum']; exact sum_le_sum fun s _ => ind_le_one _
  have h3 := abs_nonneg (e2 S n)
  rw [← sq_abs]
  nlinarith

/-- `e_2` on one scale. -/
theorem e2_step : ∃ C > 0, ∀ (S : Finset ℕ) (N H : ℝ), 1 ≤ H → 40 * H ≤ N →
    ∫ t in (-(N / H))..(N / H), ‖∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t‖ ^ 2 ≤
      C * ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n := by
  obtain ⟨C, hC, h4⟩ := T4_mean_value
  refine ⟨2 * C, by positivity, fun S N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hT : 0 ≤ N / H := by positivity
  set s := (Icc 1 ⌊4 * N⌋₊).filter fun n : ℕ => N < (n : ℕ) ∧ (n : ℝ) < 4 * N with hs
  have e : ∀ t, ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t =
      ∑ n ∈ s, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t := by
    intro t
    refine (sum_subset (filter_subset _ _) fun n hn hns => ?_).symm
    have : wt N n = 0 := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn, wt_supp hN0 h⟩)
    rw [this]; simp
  simp only [e]
  refine (h4 N (N / H) (by linarith) hT s (fun n => ((wt N n * e2 S n : ℝ) : ℂ)) fun n hn => ?_).trans ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hn
    constructor <;> linarith
  · have hTN : N / H + N ≤ 2 * N := by
      have : N / H ≤ N := div_le_self hN0.le hH
      linarith
    have hterm : ∀ n ∈ s, ‖((wt N n * e2 S n : ℝ) : ℂ)‖ ^ 2 ≤ 1 / N * (rc S n * badCount S n / n) := by
      intro n hn
      obtain ⟨-, h1, -⟩ := mem_filter.mp hn
      have hn0 : (0 : ℝ) < n := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have h3 : wt N n ≤ 1 / n := by
        unfold wt; exact div_le_div_of_nonneg_right (gw_le_one _) hn0.le
      have h5 : wt N n ^ 2 ≤ 1 / N * (1 / n) := by
        rw [sq]; exact mul_le_mul (wt_le hN0 n) h3 (wt_nonneg N n) (by positivity)
      calc wt N n ^ 2 * e2 S n ^ 2 ≤ 1 / N * (1 / n) * (rc S n * badCount S n) :=
            mul_le_mul h5 (e2_sq_le S n) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hnn : 0 ≤ ∑ n ∈ s, rc S n * badCount S n / n := sum_nonneg fun n _ =>
      div_nonneg ((sq_nonneg _).trans (e2_sq_le S n)) (Nat.cast_nonneg n)
    calc C * (N / H + N) * ∑ n ∈ s, ‖((wt N n * e2 S n : ℝ) : ℂ)‖ ^ 2
        ≤ C * (2 * N) * ∑ n ∈ s, 1 / N * (rc S n * badCount S n / n) := by
          gcongr with n hn
          exact hterm n hn
      _ = _ := by rw [← mul_sum]; field_simp

end E424
