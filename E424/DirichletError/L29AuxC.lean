module

public import E424.DirichletError.L29AuxB

@[expose] public section

/-!
# L29, step 3: freezing the weight, splitting off `F p`, one dyadic scale of `e_1`
-/

set_option linter.style.header false
open Finset

namespace E424

theorem gw_lipschitz : ∃ K > 0, ∀ x y : ℝ, |gw x - gw y| ≤ K * |x - y| := by
  have hc : HasCompactSupport gw := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 4)) fun x hx => gw_eq_zero ?_
    rw [Set.mem_Icc, not_and_or] at hx
    rcases hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc gw_contDiff (by norm_num)
  refine ⟨K + 1, by positivity, fun x y => ?_⟩
  have := hK.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  nlinarith [abs_nonneg (x - y)]

/-- The weight `gw(n/N)/n`. -/
noncomputable def wt (N : ℝ) (n : ℕ) : ℝ := gw (n / N) / n

theorem wt_nonneg (N : ℝ) (n : ℕ) : 0 ≤ wt N n := div_nonneg (gw_nonneg _) (Nat.cast_nonneg n)

theorem wt_supp {N : ℝ} (hN : 0 < N) {n : ℕ} (h : wt N n ≠ 0) : N < n ∧ (n : ℝ) < 4 * N := by
  by_contra hc
  refine h ?_
  rw [wt, gw_eq_zero, zero_div]
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · exact Or.inl ((div_le_one hN).mpr hc)
  · exact Or.inr ((le_div_iff₀ hN).mpr hc)

theorem wt_le {N : ℝ} (hN : 0 < N) (n : ℕ) : wt N n ≤ 1 / N := by
  by_cases h : wt N n = 0
  · rw [h]; positivity
  · have := (wt_supp hN h).1
    unfold wt
    exact div_le_div₀ zero_le_one (gw_le_one _) hN this.le

theorem wt_lip : ∃ K > 0, ∀ N : ℝ, 0 < N → ∀ p h : ℕ, N / 2 ≤ p →
    |wt N (p + h) - wt N p| ≤ K * h / N ^ 2 := by
  obtain ⟨K, hK, hg⟩ := gw_lipschitz
  refine ⟨2 * K + 4, by positivity, fun N hN p h hp => ?_⟩
  have hp0 : (0 : ℝ) < p := by linarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have e : wt N (p + h) - wt N p =
      (gw (((p + h : ℕ) : ℝ) / N) - gw (p / N)) / p - gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h))) := by
    unfold wt; push_cast; field_simp; ring
  rw [e]
  have h1 : |(gw (((p + h : ℕ) : ℝ) / N) - gw (p / N)) / p| ≤ 2 * K * h / N ^ 2 := by
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    refine (hg _ _).trans ?_
    have : ((p + h : ℕ) : ℝ) / N - p / N = h / N := by push_cast; ring
    rw [this, abs_of_nonneg (by positivity)]
    calc K * (h / N) = 2 * K * h / N ^ 2 * (N / 2) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : |gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h)))| ≤ 4 * h / N ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (gw_nonneg _) (by positivity))]
    calc gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h))) ≤ 1 * (h / (N / 2 * (N / 2))) := by
          gcongr
          · exact gw_le_one _
          · linarith
      _ = 4 * h / N ^ 2 := by field_simp; ring
  calc _ ≤ 2 * K * h / N ^ 2 + 4 * h / N ^ 2 := (abs_sub _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

theorem Sh_freeze (w E : ℕ → ℝ) (p l : ℕ) (κ R : ℝ) (hκ : 0 ≤ κ)
    (hw : ∀ h ∈ Icc 1 l, |w (p + h) - w p| ≤ κ) (hE : ∀ n, |E n| ≤ R) :
    Sh (fun n => w n * E n) p l ^ 2 ≤ 2 * (w p * Sh E p l) ^ 2 + 2 * (l * (κ * R)) ^ 2 := by
  have e : Sh (fun n => w n * E n) p l =
      w p * Sh E p l + ∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h) := by
    unfold Sh; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  have h1 : |∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h)| ≤ l * (κ * R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ h ∈ Icc 1 l, κ * R := sum_le_sum fun h hh => by
          rw [abs_mul]; exact mul_le_mul (hw h hh) (hE _) (abs_nonneg _) hκ
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  rw [e]
  nlinarith [sq_nonneg (w p * Sh E p l - ∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h))]

theorem F_sub_sq_le (a b : ℕ) : (F a - F b) ^ 2 ≤ ind (F a ≠ F b) := by
  by_cases h : F a = F b
  · rw [h]; simp [ind]
  · rw [ind_true h]
    have := F_nonneg a; have := F_nonneg b; have := F_le_one a; have := F_le_one b
    nlinarith

theorem Sh_split (g : ℕ → ℝ) (p l : ℕ) :
    Sh (fun n => F n * g n) p l ^ 2 ≤ 2 * Sh g p l ^ 2 +
      2 * (l * ∑ h ∈ Icc 1 l, ind (F (p + h) ≠ F p) * g (p + h) ^ 2) := by
  have e : Sh (fun n => F n * g n) p l =
      F p * Sh g p l + ∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h) := by
    unfold Sh; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  have h1 : (∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h)) ^ 2 ≤
      l * ∑ h ∈ Icc 1 l, ind (F (p + h) ≠ F p) * g (p + h) ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => ?_) (Nat.cast_nonneg l)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (F_sub_sq_le _ _) (sq_nonneg _)
  have h2 : (F p * Sh g p l) ^ 2 ≤ Sh g p l ^ 2 := by
    rw [mul_pow]
    have := F_nonneg p; have := F_le_one p
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [e]
  nlinarith [sq_nonneg (F p * Sh g p l - ∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h))]

theorem abs_ms_sub_rc_le (S : Finset ℕ) (n : ℕ) : |ms S - rc S n| ≤ S.card := by
  have h1 : ms S ≤ S.card := by
    unfold ms
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans (by simp)
    rcases Nat.eq_zero_or_pos s with h | h
    · simp [h]
    · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
  have h2 : rc S n ≤ S.card := by
    unfold rc; exact_mod_cast card_filter_le _ _
  rw [abs_le]
  constructor <;> linarith [ms_nonneg S, rc_nonneg S n]

/-- The part of the main term that needs `D_W`: `∑_{h ≤ 8H} ∑_{N<p<4N} 1(F(p+h) ≠ F p)(m - r(p+h))²/p`. -/
noncomputable def Dsum (S : Finset ℕ) (N H : ℝ) : ℝ :=
  ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
    ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p

theorem step_bound {N H K : ℝ} (hK : 0 < K) (S : Finset ℕ)
    (hlip : ∀ p h : ℕ, N / 2 ≤ p → |wt N (p + h) - wt N p| ≤ K * h / N ^ 2)
    (hH : 1 ≤ H) (hN : 40 * H ≤ N) (p : ℕ) (hp : p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊) :
    stepC (N / H) (fun n => wt N n * (F n * (ms S - rc S n))) p ≤
      (if N < (p : ℕ) ∧ (p : ℝ) < 4 * N then 4 / N ^ 2 * (stepC (N / H) (fun n => ms S - rc S n) p +
        32 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p) else 0) +
      16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N := by
  have hN0 : 0 < N := by linarith
  rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ (by linarith)]; linarith
  set δ := Real.exp (1 / (N / H)) - 1 with hδ
  set g : ℕ → ℝ := fun n => ms S - rc S n with hg
  set Z := (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hd1 : 1 / (N / H) < δ := (exp_inv_bounds hT).1
  have hd2 : δ ≤ 1 / (N / H) + (1 / (N / H)) ^ 2 := (exp_inv_bounds hT).2.1
  have hd : 0 < δ := lt_trans (by positivity) hd1
  have hL : (Lp δ p : ℝ) + 3 ≤ 8 * H := by
    have h1 := (Lp_spec (mul_pos hd hp0)).1
    rw [one_div_div] at hd2
    have h4 : δ * N ≤ 41 / 40 * H := by
      have : (H / N) ≤ 1 / 40 := by rw [div_le_iff₀ hN0]; linarith
      calc δ * N ≤ (H / N + (H / N) ^ 2) * N := by gcongr
        _ = H * (1 + H / N) := by field_simp
        _ ≤ _ := by nlinarith
    nlinarith
  have hj : ∀ j ∈ range 4, ((Lp δ p + j : ℕ) : ℝ) ≤ 8 * H := fun j hj => by
    have : (j : ℝ) ≤ 3 := by
      have := mem_range.mp hj
      exact_mod_cast (by omega : j ≤ 3)
    push_cast; linarith
  have hfr : ∀ j ∈ range 4, Sh (fun n => wt N n * (F n * g n)) p (Lp δ p + j) ^ 2 ≤
      2 * (wt N p * Sh (fun n => F n * g n) p (Lp δ p + j)) ^ 2 + 2 * Z := by
    intro j hj'
    have hl := hj j hj'
    refine (Sh_freeze (wt N) (fun n => F n * g n) p _ (K * (8 * H) / N ^ 2) S.card (by positivity)
      ?_ ?_).trans ?_
    · intro h hh
      refine (hlip p h hp.1).trans ?_
      have : (h : ℝ) ≤ ((Lp δ p + j : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.mp hh).2
      gcongr; linarith
    · intro n
      rw [abs_mul, abs_of_nonneg (F_nonneg n)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (F_le_one n)).trans (abs_ms_sub_rc_le S n)
    · rw [hZ]
      gcongr
  have hdiv : 8 * Z / p ≤ 16 * Z / N := by
    rw [div_le_div_iff₀ hp0 hN0]; nlinarith
  unfold stepC
  rw [← hδ]
  split_ifs with hc
  · have hmain : ∀ j ∈ range 4, Sh (fun n => wt N n * (F n * g n)) p (Lp δ p + j) ^ 2 ≤
        4 / N ^ 2 * (Sh g p (Lp δ p + j) ^ 2 + 8 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊,
          ind (F (p + h) ≠ F p) * g (p + h) ^ 2) + 2 * Z := by
      intro j hj'
      refine (hfr j hj').trans (add_le_add_left ?_ _)
      have h1 := Sh_split g p (Lp δ p + j)
      have h2 : ∑ h ∈ Icc 1 (Lp δ p + j), ind (F (p + h) ≠ F p) * g (p + h) ^ 2 ≤
          ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ind (F (p + h) ≠ F p) * g (p + h) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right ((Nat.le_floor_iff (by linarith)).mpr (hj j hj')))
          fun _ _ _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∑ h ∈ Icc 1 (Lp δ p + j), ind (F (p + h) ≠ F p) * g (p + h) ^ 2 :=
        sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)
      have h4 := mul_le_mul (hj j hj') h2 h3 (by linarith)
      have h5 : wt N p ^ 2 ≤ 1 / N ^ 2 := by
        rw [← one_div_pow]; exact pow_le_pow_left₀ (wt_nonneg N p) (wt_le hN0 p) 2
      rw [mul_pow]
      calc 2 * (wt N p ^ 2 * Sh (fun n => F n * g n) p (Lp δ p + j) ^ 2)
          ≤ 2 * (1 / N ^ 2 * (2 * Sh g p (Lp δ p + j) ^ 2 + 2 * (8 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊,
          ind (F (p + h) ≠ F p) * g (p + h) ^ 2))) := by gcongr; linarith
        _ = _ := by ring
    have h6 := sum_le_sum hmain
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul] at h6
    have h7 := div_le_div_of_nonneg_right h6 hp0.le
    refine h7.trans ?_
    rw [← sum_div]
    refine le_trans (le_of_eq ?_) (add_le_add_right hdiv _)
    push_cast; ring
  · have hw : wt N p = 0 := by
      by_contra h; exact hc (wt_supp hN0 h)
    have h6 := sum_le_sum hfr
    simp only [hw, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, sum_const, card_range, nsmul_eq_mul] at h6
    have h7 := div_le_div_of_nonneg_right h6 hp0.le
    rw [zero_add]
    refine h7.trans (le_trans (le_of_eq ?_) hdiv)
    push_cast; ring

/-- All of `e_1` on one scale. -/
theorem e1_step : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → ∀ N H : ℝ, 1 ≤ H →
    40 * H ≤ N → ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊,
      stepC (N / H) (fun n => wt N n * (F n * (ms S - rc S n))) p ≤
    C / N ^ 2 * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N + H * Dsum S N H) := by
  obtain ⟨K, hK, hlip⟩ := wt_lip
  obtain ⟨C, hC, hvar⟩ := variance_sum
  refine ⟨4 * C + 128 + 262144 * K ^ 2, by positivity, fun z S hz hS N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have h1 := hvar z S hz hS N H hH hN
  refine (sum_le_sum fun p hp => step_bound hK S (hlip N hN0) hH hN p hp).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const,
    nsmul_eq_mul]
  change 4 / N ^ 2 * (_ + 32 * H * Dsum S N H) + _ ≤ _
  set D := Dsum S N H with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  set X := H ^ 3 * (S.card : ℝ) ^ 2 / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hcard : ((Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).card : ℝ) ≤ 4 * N := by
    rw [Nat.card_Icc]
    have h2 : 1 ≤ ⌈N / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have h3 : ⌊4 * N⌋₊ + 1 - ⌈N / 2⌉₊ ≤ ⌊4 * N⌋₊ := by omega
    exact (Nat.cast_le.mpr h3).trans (Nat.floor_le (by linarith))
  have h4 : ((Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).card : ℝ) *
      (16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N) ≤ 262144 * K ^ 2 / N ^ 2 * X := by
    calc _ ≤ 4 * N * (16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N) := by gcongr
      _ = 262144 * K ^ 2 / N ^ 2 * (H ^ 4 * (S.card : ℝ) ^ 2 / N ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        rw [hX]
        calc H ^ 4 * (S.card : ℝ) ^ 2 / N ^ 2 = H ^ 3 * (S.card : ℝ) ^ 2 / N * (H / N) := by field_simp
          _ ≤ H ^ 3 * (S.card : ℝ) ^ 2 / N * 1 := by
            gcongr; rw [div_le_one hN0]; linarith
          _ = _ := mul_one _
  have h5 : 4 / N ^ 2 * (∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
      stepC (N / H) (fun n => ms S - rc S n) p + 32 * H * D) ≤
      4 / N ^ 2 * (C * (H + X) + 32 * H * D) := by gcongr
  refine (add_le_add h5 h4).trans ?_
  have h6 : 4 / N ^ 2 * (C * (H + X) + 32 * H * D) + 262144 * K ^ 2 / N ^ 2 * X =
      1 / N ^ 2 * (4 * C * (H + X) + 128 * (H * D) + 262144 * K ^ 2 * X) := by ring
  have h7 : (4 * C + 128 + 262144 * K ^ 2) / N ^ 2 * (H + X + H * D) =
      1 / N ^ 2 * ((4 * C + 128 + 262144 * K ^ 2) * (H + X + H * D)) := by ring
  rw [h6, h7]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ H * D := mul_nonneg (by linarith) hD0
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  nlinarith [mul_nonneg hK2 this, mul_nonneg hC.le this, mul_nonneg hK2 (by linarith : (0:ℝ) ≤ H)]

end E424
