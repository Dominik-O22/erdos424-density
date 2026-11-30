module

public import E424.Calc

@[expose] public section

/-!
# Section 6: the shift argument of Lemma 27 (b)

`F_rc_ge`: `E_W[F r_T] ≥ m_T E_W F - error`, for a single family `T`, by shifting `n` by `h ≤ H` and
Lemma 15. The constant `C` is absolute.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Lemma 27 (step (b)): `E_W[F r_T] ≥ m_T E_W F - error`, the error coming from `D_W(h)` for
`h ≤ H` (shifts by `h`) and Lemma 15 for the averaged `r_T`. `B` bounds `r_T` on `[1, hi + H]`. -/
theorem F_rc_ge : ∃ C > 0, ∀ (W : Win) (T : Finset ℕ), IsBlocks 1 T → 1 ≤ W.lo → W.lo ≤ W.hi →
    1 ≤ W.len → ∀ H : ℕ, 1 ≤ H → ∀ B : ℝ, 0 ≤ B →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rc T n ≤ B) →
    ∀ M : ℝ, (∀ h : ℕ, 1 ≤ h → h ≤ H → W.D h ≤ M) →
    ms T * W.E F - C * (1 / Real.sqrt H + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) ≤ W.E (fun n => F n * rc T n) := by
  obtain ⟨C1, hC1, hL15⟩ := L15
  refine ⟨4 + C1, by positivity, fun W T hT hlo hhi hL H hH B hB0 hB M hM => ?_⟩
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 ≤ W.hi := by linarith
  have hL0 : 0 < W.len := by linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set s0 := Real.sqrt H with hs0
  have hs0pos : 0 < s0 := Real.sqrt_pos.mpr hH0
  have hs0sq : s0 ^ 2 = H := Real.sq_sqrt hH0.le
  set rb : ℕ → ℝ := fun n => min (rc T n) B with hrb
  have rb0 : ∀ n, 0 ≤ rb n := fun n => le_min (rc_nonneg T n) hB0
  have rbB : ∀ n, rb n ≤ B := fun n => min_le_right _ _
  have rb_eq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rb n = rc T n :=
    fun n h1 h2 => min_eq_left (hB n h1 h2)
  have hpts : ∀ n ∈ W.pts, 1 ≤ n ∧ (n : ℝ) ≤ W.hi := fun n hn => by
    rw [Win.mem_pts hlo0.le hhi0] at hn
    refine ⟨?_, hn.2⟩
    have : (0 : ℝ) < n := by linarith [hn.1]
    exact_mod_cast this
  have hM0 : 0 ≤ M := (Win.E_nonneg hL0.le fun _ _ => ind_nonneg _ : 0 ≤ W.D 1).trans (hM 1 le_rfl hH)
  -- one shift
  have hstep : ∀ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h)) ≤
      W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo) := by
    intro h hh
    rw [mem_Icc] at hh
    have a1 : W.sum (fun n => F n * rb (n + h)) ≤
        W.sum (fun n => F (n + h) * rb (n + h)) + B * W.sum (fun n => ind (F (n + h) ≠ F n)) := by
      rw [← Win.sum_const_mul, ← Win.sum_add]
      refine Win.sum_mono fun n _ => ?_
      by_cases hq : F (n + h) = F n
      · rw [hq, ind_false (by simp), mul_zero, add_zero]
      · rw [ind_true hq, mul_one]
        nlinarith [F_nonneg n, F_le_one n, F_nonneg (n + h), rb0 (n + h), rbB (n + h),
          mul_nonneg (F_nonneg (n + h)) (rb0 (n + h)), mul_nonneg (F_nonneg n) (rb0 (n + h)),
          mul_le_mul_of_nonneg_right (F_le_one n) (rb0 (n + h))]
    have a2 := L17_shift W hlo hhi h (fun n => F n * rb n) B fun n => by
      rw [abs_of_nonneg (mul_nonneg (F_nonneg n) (rb0 n))]
      exact (mul_le_of_le_one_left (rb0 n) (F_le_one n)).trans (rbB n)
    have a3 : W.sum (fun n => ind (F (n + h) ≠ F n)) = W.D h * W.len := Win.sum_eq_E_mul hL0
    have a4 : W.D h ≤ M := hM h hh.1 hh.2
    rw [abs_le] at a2
    have a5 : B * (W.D h * W.len) ≤ B * M * W.len := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a4 hB0) hL0.le
    have a6 : 4 * (h : ℝ) * B / W.lo ≤ 4 * H * B / W.lo := by
      have : (h : ℝ) ≤ H := by exact_mod_cast hh.2
      gcongr
    rw [a3] at a1
    linarith [a2.2]
  -- average over `h`
  have hsum : ∑ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h)) ≤
      H * (W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo)) := by
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  set avg : ℕ → ℝ := fun n => (∑ h ∈ Icc 1 H, rb (n + h)) / H with havg
  have hFavg : W.sum (fun n => F n * avg n) = (∑ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h))) / H := by
    have : (fun n => F n * avg n) = fun n => (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, F n * rb (n + h) := by
      funext n; simp only [havg]; rw [← Finset.mul_sum]; ring
    rw [this, Win.sum_const_mul, Win.sum_finset_sum]; ring
  -- Lemma 15
  set δ : ℕ → ℝ := fun n => (∑ i ∈ Icc 1 H, rc T (n + 1 * i)) / H - ms T with hδ
  have hPδ := hL15 1 T hT W hlo hhi H hH 1 (Or.inl rfl)
  simp only [Nat.cast_one, mul_one] at hPδ
  have hQ : W.sum (fun _ => (1 : ℝ)) ≤ 2 * W.len := by
    have := (abs_le.mp (sum_one_le W hlo0 hhi)).2
    have h1 : 1 / W.lo ≤ 1 := by rw [div_le_one hlo0]; exact hlo
    linarith
  -- pointwise
  have hpt : ∀ n ∈ W.pts, ms T * F n - s0 / 2 * δ n ^ 2 - 1 / (2 * s0) * (fun _ : ℕ => (1 : ℝ)) n ≤
      F n * avg n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := hpts n hn
    have hav : avg n = ms T + δ n := by
      simp only [havg, hδ]
      have : ∑ h ∈ Icc 1 H, rb (n + h) = ∑ i ∈ Icc 1 H, rc T (n + i) := by
        refine sum_congr rfl fun i hi => rb_eq _ (by omega) ?_
        rw [mem_Icc] at hi
        push_cast
        have : (i : ℝ) ≤ H := by exact_mod_cast hi.2
        linarith
      rw [this]; try simp only [one_mul]
      ring
    rw [hav]
    have h1 : |δ n| ≤ s0 / 2 * δ n ^ 2 + 1 / (2 * s0) := by
      have : 0 ≤ (s0 * |δ n| - 1) ^ 2 := sq_nonneg _
      have hsq : |δ n| ^ 2 = δ n ^ 2 := sq_abs _
      have : |δ n| ≤ (s0 * δ n ^ 2 + 1 / s0) / 2 := by
        rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
        have : s0 * δ n ^ 2 + 1 / s0 - |δ n| * 2 = (s0 * |δ n| - 1) ^ 2 / s0 := by
          field_simp; rw [← hsq]; ring
        rw [this]; positivity
      calc |δ n| ≤ _ := this
        _ = _ := by field_simp
    have h2 : -(F n * |δ n|) ≤ F n * δ n :=
      by nlinarith [(mul_nonneg (F_nonneg n) (by linarith [neg_abs_le (δ n)] : 0 ≤ |δ n| + δ n) : 0 ≤ F n * (|δ n| + δ n))]
    have h3 : F n * |δ n| ≤ |δ n| := mul_le_of_le_one_left (abs_nonneg _) (F_le_one n)
    simp only [mul_one]
    nlinarith
  have hsumpt := Win.sum_mono hpt
  rw [Win.sum_sub, Win.sum_sub, Win.sum_const_mul, Win.sum_const_mul, Win.sum_const_mul] at hsumpt
  have hP : W.sum (fun n => δ n ^ 2) ≤ C1 / H * W.len + 4 * (T.card : ℝ) ^ 2 / W.lo := hPδ
  have hrcrb : W.sum (fun n => F n * rc T n) = W.sum (fun n => F n * rb n) :=
    Win.sum_congr fun n hn => by
      obtain ⟨hn1, hn2⟩ := hpts n hn
      rw [rb_eq n hn1 (by linarith)]
  have hFa : W.sum (fun n => F n * avg n) ≤
      W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo) := by
    rw [hFavg, div_le_iff₀ hH0]; linarith
  -- atoms
  have a1 : 0 ≤ W.len / s0 := by positivity
  have a2 : 0 ≤ (T.card : ℝ) ^ 2 * s0 / W.lo := by positivity
  have a3 : 0 ≤ B * M * W.len := by positivity
  have a4 : 0 ≤ B * H / W.lo := by positivity
  have e1 : s0 / 2 * (C1 / H * W.len) = C1 / 2 * (W.len / s0) := by
    rw [← hs0sq]; field_simp
  have e2 : s0 / 2 * (4 * (T.card : ℝ) ^ 2 / W.lo) = 2 * ((T.card : ℝ) ^ 2 * s0 / W.lo) := by
    field_simp; ring
  have e3 : 1 / (2 * s0) * (2 * W.len) = W.len / s0 := by field_simp
  have e4 : 4 * (H : ℝ) * B / W.lo = 4 * (B * H / W.lo) := by ring
  have hQ' : 1 / (2 * s0) * W.sum (fun _ : ℕ => (1 : ℝ)) ≤ W.len / s0 := by
    rw [← e3]; gcongr
  have hP' : s0 / 2 * W.sum (fun n => δ n ^ 2) ≤ C1 / 2 * (W.len / s0) + 2 * ((T.card : ℝ) ^ 2 * s0 / W.lo) := by
    rw [← e1, ← e2, ← mul_add]; gcongr
  have hrhs : (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) =
      (4 + C1) * (W.len / s0 + B * M * W.len + B * H / W.lo + (T.card : ℝ) ^ 2 * s0 / W.lo) := by
    field_simp
  have key : ms T * W.sum F - (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) ≤ W.sum (fun n => F n * rc T n) := by
    rw [hrhs, hrcrb]
    rw [e4] at hFa
    linarith [mul_nonneg hC1.le a1, mul_nonneg hC1.le a2, mul_nonneg hC1.le a3, mul_nonneg hC1.le a4]
  unfold Win.E
  rw [show ms T * (W.sum F / W.len) - (4 + C1) * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) =
      (ms T * W.sum F - (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len))) / W.len by field_simp]
  exact div_le_div_of_nonneg_right key hL0.le

end E424
