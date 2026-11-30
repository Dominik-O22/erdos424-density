module

public import E424.HighBand.L35Aux3

@[expose] public section

/-!
# Lemma 35, part 4: shift sums, overlap, and assembly
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424.Sm35

theorem measurable_floor_exp (g : ℕ → ℝ) : Measurable fun x : ℝ => g ⌊Real.exp x⌋₊ :=
  (measurable_from_nat (f := g)).comp (Nat.measurable_floor.comp Real.measurable_exp)

theorem integrable_floor_exp {g : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |g n| ≤ B) (a b : ℝ) :
    IntervalIntegrable (fun x => g ⌊Real.exp x⌋₊) volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun (measurable_floor_exp g).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change |g ⌊Real.exp x⌋₊| ≤ |B|
  exact (hB _).trans (le_abs_self B)

theorem int_floor {g : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ g n) (hB : ∀ n, g n ≤ B) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    ∫ x in Real.log a..Real.log b, g ⌊Real.exp x⌋₊ ≤ ∑ n ∈ Ico a b, g n / n := by
  have hi := fun u v => integrable_floor_exp (g := g) (B := B)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact hB n) u v
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := fun x => g ⌊Real.exp x⌋₊)
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := a) (n := b) hab (fun k _ => hi _ _)
  rw [← h2]
  refine sum_le_sum fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by
    have := (mem_Ico.mp hn).1
    exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => g n) hlog]
  · rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 n)
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  · intro x hx
    have h1 : (n : ℝ) ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hn0).mp hx.1).le
    have h3 : Real.exp x < n + 1 := by
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx.2
      push_cast at this; exact this
    have : ⌊Real.exp x⌋₊ = n := (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨h1, h3⟩
    simp only [this]

theorem abs_F_eq (a b : ℕ) : |F a - F b| ≤ ind (F a ≠ F b) := by
  by_cases h : F a = F b
  · rw [h, sub_self, abs_zero]; exact ind_nonneg _
  · rw [ind_true h]; exact abs_F_sub_le a b

/-- `∫ Kf ≤ 2 M · max_h (shift sum)`. -/
theorem int_Kf (W : Win) (hlo : 1 ≤ W.lo) (hlt : W.lo < W.hi) (hlen : 6 ≤ W.len) (M : ℕ) (hM : (M : ℝ) ≤ W.lo) (D : ℝ)
    (hD : ∀ h : ℕ, 1 ≤ h → h ≤ M → W.sum (fun n => ind (F (n + h) ≠ F n)) ≤ D) :
    ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊ ≤ 2 * M * D := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  set E := Real.exp 3 with hE
  have hE4 : 4 ≤ E := by have := Real.add_one_le_exp (3 : ℝ); linarith
  have hE0 : 0 < E := by linarith
  set a := ⌊E * W.lo⌋₊ with ha
  set b := ⌈W.hi / E⌉₊ with hb
  have ha1 : W.lo + M < a := by
    have := Nat.lt_floor_add_one (E * W.lo)
    rw [← ha] at this
    nlinarith
  have ha0 : 1 ≤ a := by
    have : (0 : ℝ) < a := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hla : Real.log a ≤ Real.log W.lo + 3 := by
    rw [Real.log_le_iff_le_exp ha0', Real.exp_add, Real.exp_log hlo0, mul_comm]
    exact Nat.floor_le (by positivity)
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) (Nat.le_ceil (W.hi / E))
  have hlb : Real.log W.hi - 3 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hb0, Real.exp_sub, Real.exp_log hhi0]
    exact Nat.le_ceil _
  have hab : a ≤ b := by
    have : Real.log a ≤ Real.log b := by linarith
    exact_mod_cast (Real.log_le_log_iff ha0' hb0).mp this
  have hhiE : W.lo * E ≤ W.hi / E := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hlo0.ne' hE0.ne',
      Real.log_div hhi0.ne' hE0.ne', hE, Real.log_exp]
    linarith
  have hpts : ∀ n : ℕ, W.lo < n → n < b → n ∈ W.pts := by
    intro n h1 h2
    rw [Win.mem_pts hlo0.le hhi0.le]
    refine ⟨h1, ?_⟩
    have h3 : (n : ℝ) < W.hi / E := Nat.lt_ceil.mp h2
    exact h3.le.trans (div_le_self hhi0.le (by linarith))
  have hKB : ∀ n, |Kf M n| ≤ 2 * M := fun n => by
    rw [abs_of_nonneg (Kf_nonneg M n)]; exact Kf_le M n
  have h1 : ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊ ≤
      ∫ x in Real.log a..Real.log b, Kf M ⌊Real.exp x⌋₊ :=
    intervalIntegral.integral_mono_interval hla (by linarith) hlb
      (Filter.Eventually.of_forall fun x => Kf_nonneg _ _) (integrable_floor_exp hKB _ _)
  refine h1.trans ((int_floor (Kf_nonneg M) (Kf_le M) ha0 hab).trans ?_)
  unfold Kf
  simp_rw [sum_div, add_div]
  rw [sum_comm]
  have key : ∀ h ∈ Icc 1 M, ∑ n ∈ Ico a b, (|F (n + h) - F n| / n + |F (n - h) - F n| / n) ≤ 2 * D := by
    intro h hh
    obtain ⟨hh1, hhM⟩ := mem_Icc.mp hh
    have hhM' : (h : ℝ) ≤ M := by exact_mod_cast hhM
    have hDh := hD h hh1 hhM
    have hnn : ∀ n ∈ W.pts, 0 ≤ ind (F (n + h) ≠ F n) / (n : ℝ) :=
      fun n _ => div_nonneg (ind_nonneg _) n.cast_nonneg
    have hle : ∀ n ∈ Ico a b, W.lo + M < n := by
      intro n hn
      have : (a : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      linarith
    rw [sum_add_distrib]
    have s1 : ∑ n ∈ Ico a b, |F (n + h) - F n| / n ≤ D := by
      refine le_trans ?_ hDh
      refine (sum_le_sum (g := fun n : ℕ => ind (F (n + h) ≠ F n) / (n : ℝ)) fun n _ =>
        div_le_div_of_nonneg_right (abs_F_eq _ _) n.cast_nonneg).trans ?_
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n hn _ => hnn n hn
      exact hpts n (by linarith [hle n hn, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (mem_Ico.mp hn).2
    have s2 : ∑ n ∈ Ico a b, |F (n - h) - F n| / n ≤ D := by
      refine le_trans ?_ hDh
      have hhn : ∀ n ∈ Ico a b, h ≤ n ∧ W.lo < ((n - h : ℕ) : ℝ) := by
        intro n hn
        have h3 := hle n hn
        have h4 : h ≤ n := by
          have : (h : ℝ) ≤ n := by linarith
          exact_mod_cast this
        refine ⟨h4, ?_⟩
        rw [Nat.cast_sub h4]; linarith
      refine (sum_le_sum (g := fun n : ℕ => ind (F ((n - h) + h) ≠ F (n - h)) / ((n - h : ℕ) : ℝ))
        fun n hn => ?_).trans ?_
      · obtain ⟨h4, h5⟩ := hhn n hn
        rw [Nat.sub_add_cancel h4, abs_sub_comm]
        refine div_le_div₀ (ind_nonneg _) (abs_F_eq _ _) (by linarith) ?_
        exact_mod_cast Nat.sub_le n h
      · rw [← sum_image (f := fun m : ℕ => ind (F (m + h) ≠ F m) / (m : ℝ)) (g := fun n => n - h)
          (s := Ico a b)]
        · refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun n hn _ => hnn n hn
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
          exact hpts _ (hhn n hn).2 (lt_of_le_of_lt (Nat.sub_le n h) (mem_Ico.mp hn).2)
        · intro n hn n' hn' heq
          have := (hhn n hn).1
          have := (hhn n' hn').1
          simp only at heq
          omega
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp; linarith

/- ## Overlap -/

theorem card_overlap (s : Finset ℕ) (X : ℝ) :
    (s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card ≤ 4 := by
  set t := s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X with ht
  rcases t.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set k0 := t.min' h with hk0
    have h0 := (mem_filter.mp (t.min'_mem h)).2
    have hsub : t ⊆ Icc k0 (k0 + 3) := by
      intro k hk
      rw [mem_Icc]
      refine ⟨t.min'_le k hk, ?_⟩
      have h1 := (mem_filter.mp hk).2
      have h2 : (2 : ℝ) ^ k < 2 ^ (k0 + 4) := by
        rw [pow_add]; have := h0.1; rw [← hk0] at this; linarith [h1.2]
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
      omega
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega

theorem sq_sum_overlap (s : Finset ℕ) (X : ℝ) (y : ℕ → ℝ)
    (hy : ∀ k ∈ s, ¬(X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X) → y k = 0) :
    (∑ k ∈ s, y k) ^ 2 ≤ 4 * ∑ k ∈ s, y k ^ 2 := by
  have h1 : ∑ k ∈ s, y k = ∑ k ∈ s.filter (fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X), y k :=
    (sum_filter_of_ne fun k hk hne => by_contra fun hc => hne (hy k hk hc)).symm
  rw [h1]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h2 : ((s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card : ℝ) ≤ 4 := by
    exact_mod_cast card_overlap s X
  refine mul_le_mul h2 ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- The partition of unity along `𝒩(W)`. -/
theorem sum_gw (W : Win) (hlo : 0 < W.lo) {y : ℝ} (h1 : 16 * W.lo ≤ y) (h2 : 16 * y ≤ W.hi)
    (hy : 4 ≤ y) : ∑ k ∈ W.dy, gw (y / 2 ^ k) = 1 := by
  have hn : y ≤ 2 ^ (⌈W.hi⌉₊ + 1) := by
    have a1 : W.hi ≤ ⌈W.hi⌉₊ := Nat.le_ceil _
    have a2 : ((⌈W.hi⌉₊ + 1 : ℕ) : ℝ) ≤ 2 ^ (⌈W.hi⌉₊ + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at a2
    linarith
  rw [← gw_sum y _ hy hn]
  unfold Win.dy
  refine sum_subset (filter_subset _ _) fun k hk hk' => gw_eq_zero ?_
  have h3 : ¬(4 * W.lo ≤ (2 : ℝ) ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi) := fun hc =>
    hk' (mem_filter.mpr ⟨hk, hc⟩)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [not_and_or, not_le, not_le] at h3
  rcases h3 with h3 | h3
  · right; rw [le_div_iff₀ hp]; linarith
  · left; rw [div_le_one hp]; linarith

theorem card_dy (W : Win) (hlo : 1 ≤ W.lo) (hlo' : W.lo < W.hi) (hlen : 6 ≤ W.len) :
    (W.dy.card : ℝ) ≤ 2 * W.len := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  set a := Real.log (4 * W.lo) / Real.log 2
  set b := Real.log (W.hi / 16) / Real.log 2
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]; norm_num
  have e16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hba : b - a = W.len / Real.log 2 - 6 := by
    simp only [a, b]
    rw [Real.log_mul (by norm_num) hlo0.ne', Real.log_div hhi0.ne' (by norm_num), e4, e16, hlen']
    field_simp; ring
  have hq : W.len / Real.log 2 ≤ 2 * W.len := by
    rw [div_le_iff₀ hl20]; nlinarith
  have hq' : 6 ≤ W.len / Real.log 2 := by
    rw [le_div_iff₀ hl20]; nlinarith
  have hsub : W.dy ⊆ (Icc 1 ⌈W.hi⌉₊).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b := by
    intro k hk
    obtain ⟨hk1, hk2, hk3⟩ := mem_filter.mp hk
    have hk0 : 1 ≤ k := by
      by_contra hc
      have : k = 0 := by omega
      rw [this] at hk2; norm_num at hk2; linarith
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0, by have := mem_range.mp hk1; omega⟩, ?_, ?_⟩
    · simp only [a]
      rw [div_le_iff₀ hl20, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hk2
    · simp only [b]
      rw [le_div_iff₀ hl20, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by linarith)
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ((card_le (by linarith)).trans (by linarith))

end E424.Sm35
