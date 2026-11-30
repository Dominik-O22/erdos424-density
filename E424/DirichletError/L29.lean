module

public import E424.DirichletError.L28
public import E424.DivisorMoments
public import E424.Tools.T4
public import E424.Tools.T6
public import E424.DirichletError.L29AuxD

@[expose] public section

/-!
# Section 7 of the outline: L29
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `Err = m⁻¹ (e_1-part + e_2-part)`. -/
theorem Err_split (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (hm : 0 < ms S) (N t : ℝ) (hN : 0 < N) :
    Err S N t = (((ms S)⁻¹ : ℝ) : ℂ) *
      (∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * (F n * (ms S - rc S n)) : ℝ) : ℂ) * nit n t +
        ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t) := by
  rw [L28 S hS N t hN, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← add_mul, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 2
  have : e2 S n = rc S n * F n - ∑ s ∈ S with s ∣ n, F (n / s) := by
    unfold e2; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; rfl
  rw [this]; unfold wt
  field_simp
  ring

/-- One dyadic scale, before normalisation. -/
theorem L29_scale : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → 0 < ms S →
    ∀ N H : ℝ, 1 ≤ H → 40 * H ≤ N →
    ∫ t in (-(N / H))..(N / H), ‖Err S N t‖ ^ 2 ≤ C / ms S ^ 2 *
      (1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H +
        ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n) := by
  obtain ⟨C1, hC1, h1⟩ := gallagher_disc
  obtain ⟨C2, hC2, h2⟩ := e1_step
  obtain ⟨C3, hC3, h3⟩ := e2_step
  refine ⟨2 * (C1 * C2 + C3), by positivity, fun z S hz hS hm N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ hH0]; linarith
  have hS1 : ∀ s ∈ S, 1 ≤ s := fun s hs => by
    have : (1 : ℝ) < s := by linarith [(hS s hs).1]
    exact_mod_cast this.le
  set T := N / H with hTdef
  set P1 : ℝ → ℂ := fun t =>
    ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * (F n * (ms S - rc S n)) : ℝ) : ℂ) * nit n t with hP1
  set P2 : ℝ → ℂ := fun t =>
    ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t with hP2
  have c1 : Continuous P1 := continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)
  have c2 : Continuous P2 := continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)
  have hpt : ∀ t, ‖Err S N t‖ ^ 2 ≤ 2 / ms S ^ 2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2) := by
    intro t
    rw [Err_split S hS1 hm N t hN0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow]
    have h4 : ‖P1 t + P2 t‖ ^ 2 ≤ 2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2) := by
      have h5 := norm_add_le (P1 t) (P2 t)
      nlinarith [norm_nonneg (P1 t + P2 t), sq_nonneg (‖P1 t‖ - ‖P2 t‖)]
    calc (ms S)⁻¹ ^ 2 * ‖P1 t + P2 t‖ ^ 2 ≤ (ms S)⁻¹ ^ 2 * (2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2)) := by gcongr
      _ = _ := by field_simp
  have i1 : IntervalIntegrable (fun t => ‖P1 t‖ ^ 2) volume (-T) T :=
    (c1.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖P2 t‖ ^ 2) volume (-T) T :=
    (c2.norm.pow 2).intervalIntegrable _ _
  have hint : ∫ t in (-T)..T, ‖Err S N t‖ ^ 2 ≤
      2 / ms S ^ 2 * ((∫ t in (-T)..T, ‖P1 t‖ ^ 2) + ∫ t in (-T)..T, ‖P2 t‖ ^ 2) := by
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((continuous_Err S N).norm.pow 2).intervalIntegrable _ _) ((i1.add i2).const_mul _)
      fun t _ => hpt t
  have j1 : ∫ t in (-T)..T, ‖P1 t‖ ^ 2 ≤
      C1 * C2 * (1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H) := by
    refine (h1 N T (by linarith) hT (fun n => wt N n * (F n * (ms S - rc S n)))
      fun n hn => wt_supp hN0 (left_ne_zero_of_mul hn)).trans ?_
    calc _ ≤ C1 * T ^ 2 * (C2 / N ^ 2 * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N + H * Dsum S N H)) :=
          mul_le_mul_of_nonneg_left (h2 z S hz hS N H hH hN) (by positivity)
      _ = _ := by rw [hTdef]; field_simp
  have j2 := h3 S N H hH hN
  change ∫ t in (-T)..T, ‖P2 t‖ ^ 2 ≤ _ at j2
  set B := ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n with hB
  have hB0 : 0 ≤ B := sum_nonneg fun n _ =>
      div_nonneg ((sq_nonneg _).trans (e2_sq_le S n)) (Nat.cast_nonneg n)
  have hD0 : 0 ≤ Dsum S N H := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  set X := 1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H with hX
  have hX0 : 0 ≤ X := by positivity
  refine hint.trans ?_
  calc _ ≤ 2 / ms S ^ 2 * (C1 * C2 * X + C3 * B) := by gcongr
    _ ≤ 2 / ms S ^ 2 * ((C1 * C2 + C3) * (X + B)) := by
      gcongr
      nlinarith [mul_nonneg (mul_nonneg hC1.le hC2.le) hB0, mul_nonneg hC3.le hX0]
    _ = _ := by ring

/-- **Lemma 29**, error bound, for a θ-family of elements `≤ lo^0.49`. `V` bounds the shifted fourth
moments, `y` the discrepancies `D_W h`, `b` the last bracket of the outline. -/
theorem L29 : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, 3 ≤ W.lo → N0 ≤ W.lo → 1 ≤ W.len →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.49 : ℝ)) → 0 < ms S →
    ∀ H : ℝ, 1 ≤ H → H ≤ W.lo ^ (0.001 : ℝ) → ∀ y V b : ℝ,
    (∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ y) →
    (∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ V) →
    W.E (fun n => rc S n * badCount S n) ≤ b →
    ∑ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 ≤
      C * W.len / ms S ^ 2 * (1 / H + W.lo ^ (-(0.01 : ℝ)) + Real.sqrt (y * V) + b) := by
  obtain ⟨C, hC, hscale⟩ := L29_scale
  refine ⟨16 * C, by positivity, 100, fun W hlo3 hlo hlen z S hz hS hSle hm H hH hHle y V b hy hV hb => ?_⟩
  have hlo0 : 0 < W.lo := by linarith
  have hlen0 : 0 < W.len := by linarith
  have hH0 : 0 < H := by linarith
  have hH10 : 10 * H ≤ W.lo := by
    have h1 : H ≤ W.lo ^ (1 / 2 : ℝ) :=
      hHle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : 10 ≤ Real.sqrt W.lo := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt hlo0.le]
  have hcard : (S.card : ℝ) ≤ W.lo ^ (0.49 : ℝ) := by
    have hp : 0 ≤ W.lo ^ (0.49 : ℝ) := by positivity
    have hsub : S ⊆ Icc 1 ⌊W.lo ^ (0.49 : ℝ)⌋₊ := fun s hs => by
      rw [mem_Icc, Nat.le_floor_iff hp]
      refine ⟨?_, hSle s hs⟩
      have : (1 : ℝ) < s := by linarith [(hS s hs).1]
      exact_mod_cast this.le
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hp)
  have hX : ∀ k ∈ W.dy, H * (S.card : ℝ) ^ 2 / 2 ^ k ≤ W.lo ^ (-(0.01 : ℝ)) := by
    intro k hk
    obtain ⟨hk1, -⟩ := dy_spec hk
    have hk' : W.lo ≤ 2 ^ k := by linarith
    calc H * (S.card : ℝ) ^ 2 / 2 ^ k ≤ W.lo ^ (0.001 : ℝ) * (W.lo ^ (0.49 : ℝ)) ^ 2 / W.lo := by gcongr
      _ = W.lo ^ (-(0.019 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlo0.le, ← Real.rpow_add hlo0,
          ← Real.rpow_sub_one hlo0.ne']
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set r := W.lo ^ (-(0.01 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hb0 : 0 ≤ b := (Win.E_nonneg hlen0.le fun n _ => (sq_nonneg _).trans (e2_sq_le S n)).trans hb
  have hterm : ∀ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 ≤
      C / ms S ^ 2 * ((1 / H + r) + 1 / H * Dsum S (2 ^ k) H +
        ∑ n ∈ Icc 1 ⌊4 * (2 : ℝ) ^ k⌋₊ with (2 : ℝ) ^ k < (n : ℕ) ∧ (n : ℝ) < 4 * 2 ^ k,
          rc S n * badCount S n / n) := by
    intro k hk
    obtain ⟨hk1, -⟩ := dy_spec hk
    refine (hscale z S hz hS hm (2 ^ k) H hH (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hX k hk
    rw [div_eq_mul_one_div (Dsum S (2 ^ k) H), mul_comm (Dsum S (2 ^ k) H)]
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have k1 : (W.dy.card : ℝ) * (1 / H + r) ≤ 2 * W.len * (1 / H + r) :=
    mul_le_mul_of_nonneg_right (dy_card W hlo0 hlen0.le) (by positivity)
  have k2 : 1 / H * ∑ k ∈ W.dy, Dsum S (2 ^ k) H ≤ 16 * W.len * Real.sqrt (y * V) := by
    calc _ ≤ 1 / H * (16 * H * W.len * Real.sqrt (y * V)) :=
          mul_le_mul_of_nonneg_left (Dsum_total W hlo0 hlen0 S hH hy hV) (by positivity)
      _ = _ := by field_simp
  have k3 : ∑ k ∈ W.dy, ∑ n ∈ Icc 1 ⌊4 * (2 : ℝ) ^ k⌋₊ with (2 : ℝ) ^ k < (n : ℕ) ∧ (n : ℝ) < 4 * 2 ^ k,
      rc S n * badCount S n / n ≤ 2 * (b * W.len) := by
    refine (dy_overlap W hlo0 _ (fun k _ p hp => (mem_filter.mp hp).2)
      (fun n => rc S n * badCount S n) fun n => (sq_nonneg _).trans (e2_sq_le S n)).trans ?_
    rw [Win.sum_eq_E_mul hlen0]
    gcongr
  have hsq : 0 ≤ Real.sqrt (y * V) := Real.sqrt_nonneg _
  calc _ ≤ C / ms S ^ 2 * (2 * W.len * (1 / H + r) + 16 * W.len * Real.sqrt (y * V) +
        2 * (b * W.len)) := by gcongr
    _ ≤ C / ms S ^ 2 * (16 * W.len * (1 / H + r + Real.sqrt (y * V) + b)) := by
      gcongr
      have : 0 ≤ W.len * (1 / H + r) := by positivity
      have : 0 ≤ W.len * b := by positivity
      nlinarith
    _ = _ := by ring

end E424
