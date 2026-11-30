module

public import E424.HighBand.L35Aux2

@[expose] public section

/-!
# Lemma 35, part 3: pointwise comparison of the fine smoothing with `F`, and shift sums
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424.Sm35

theorem gw_lip : ∃ C > 0, ∀ x y : ℝ, |gw x - gw y| ≤ C * |x - y| := by
  have hs : HasCompactSupport gw := by
    refine HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => gw_eq_zero ?_
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hx ⟨hc.1.le, hc.2.le⟩
  obtain ⟨C, hC⟩ := gw_contDiff.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  refine ⟨C + 1, by positivity, fun x y => ?_⟩
  have := hC.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  nlinarith [abs_nonneg (x - y)]

/-- `∑_{1 ≤ h ≤ M} (|F(m+h) - F m| + |F(m-h) - F m|)`. -/
noncomputable def Kf (M m : ℕ) : ℝ := ∑ h ∈ Icc 1 M, (|F (m + h) - F m| + |F (m - h) - F m|)

theorem Kf_nonneg (M m : ℕ) : 0 ≤ Kf M m := sum_nonneg fun _ _ => by positivity

theorem abs_F_sub_le (a b : ℕ) : |F a - F b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [F_nonneg a, F_nonneg b, F_le_one a, F_le_one b]

theorem Kf_le (M m : ℕ) : Kf M m ≤ 2 * M := by
  unfold Kf
  refine (sum_le_sum (g := fun _ => (2 : ℝ)) fun h _ => ?_).trans ?_
  · linarith [abs_F_sub_le (m + h) m, abs_F_sub_le (m - h) m]
  · rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; linarith

theorem sum_le_Kf (M m : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ m + M ∧ m ≤ n + M) :
    ∑ n ∈ s, |F n - F m| ≤ Kf M m := by
  have h1 : ∀ n ∈ s, |F n - F m| ≤ ∑ h ∈ Icc 1 M, ((if n = m + h then |F (m + h) - F m| else 0) +
      if n = m - h then |F (m - h) - F m| else 0) := by
    intro n hn
    obtain ⟨ha, hb⟩ := hs n hn
    have hnn : ∀ h ∈ Icc 1 M, 0 ≤ (if n = m + h then |F (m + h) - F m| else 0) +
        if n = m - h then |F (m - h) - F m| else 0 := by
      intro h _
      split_ifs <;> positivity
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have h3 := single_le_sum hnn (mem_Icc.mpr ⟨(by omega : 1 ≤ m - n), (by omega : m - n ≤ M)⟩)
      refine le_trans ?_ h3
      rw [if_pos (by omega : n = m - (m - n)), ← (by omega : n = m - (m - n))]
      have : 0 ≤ if n = m + (m - n) then |F (m + (m - n)) - F m| else 0 := by
        split_ifs <;> positivity
      linarith
    · have e0 : |F n - F m| = 0 := by rw [heq, sub_self, abs_zero]
      rw [e0]
      exact sum_nonneg hnn
    · have h3 := single_le_sum hnn (mem_Icc.mpr ⟨(by omega : 1 ≤ n - m), (by omega : n - m ≤ M)⟩)
      refine le_trans ?_ h3
      rw [if_pos (by omega : n = m + (n - m)), ← (by omega : n = m + (n - m))]
      have : 0 ≤ if n = m - (n - m) then |F (m - (n - m)) - F m| else 0 := by
        split_ifs <;> positivity
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  unfold Kf
  refine sum_le_sum fun h _ => ?_
  rw [sum_add_distrib]
  simp only [sum_ite_eq']
  refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity

/-- Outside `N/2 < e^x < 8N` the smoothing vanishes. -/
theorem Sm_eq_zero {N r x : ℝ} (hN : 0 < N) (hr : 10 ≤ r) (h : Real.exp x ≤ N / 2 ∨ 8 * N ≤ Real.exp x) :
    Sm N r x = 0 := by
  unfold Sm
  refine sum_eq_zero fun n hn => ?_
  by_contra hne
  have hr0 : 0 < r := by linarith
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  have hX := Real.exp_pos x
  have h1 := lt_of_tri_ne_zero hr0 (right_ne_zero_of_mul hne)
  have h2 := near (by norm_num) (by norm_num) (mem_Icc.mp hn).1 (h1.le.trans hδ)
  have h3 : ¬((n : ℝ) ≤ N ∨ 4 * N ≤ n) := fun hc => left_ne_zero_of_mul hne (cf_eq_zero hN hc)
  rw [not_or, not_le, not_le] at h3
  rcases h with h | h <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem gw_exp_eq_zero {N x : ℝ} (hN : 0 < N) (h : Real.exp x ≤ N / 2 ∨ 8 * N ≤ Real.exp x) :
    gw (Real.exp x / N) = 0 := by
  refine gw_eq_zero ?_
  rcases h with h | h
  · exact Or.inl ((div_le_one hN).mpr (by linarith))
  · exact Or.inr ((le_div_iff₀ hN).mpr (by linarith))

theorem Sm_extend {N r x : ℝ} (hN : 0 < N) {M : ℕ} (hM : 4 * N ≤ M) :
    Sm N r x = ∑ n ∈ Icc 1 M, cf N n * tri r (x - Real.log n) := by
  unfold Sm
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_of_le hM)) fun n hn hn' => ?_
  rw [mem_Icc] at hn hn'
  have h1 : ⌊4 * N⌋₊ < n := by
    by_contra hc; exact hn' ⟨hn.1, not_lt.mp hc⟩
  have h2 := (Nat.floor_lt (by positivity)).mp h1
  rw [cf_eq_zero hN (Or.inr h2.le), zero_mul]

/-- **Lemma 35, step (1)**, corrected, for one `N`. -/
theorem step1 : ∃ C > 0, ∀ (N H x : ℝ) (M : ℕ), 2 ≤ H → 20 * H ^ 2 ≤ N → 20 * H ≤ M →
    |Sm N (N / H) x - gw (Real.exp x / N) * F ⌊Real.exp x⌋₊| ≤ C / H * (1 + Kf M ⌊Real.exp x⌋₊) := by
  obtain ⟨Lg, hLg, hlip⟩ := gw_lip
  refine ⟨16 * 81 * Lg + 83, by positivity, fun N H x M hH hN hM => ?_⟩
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by nlinarith
  have hNH : 20 * H ≤ N := by nlinarith
  set r := N / H with hr
  have hr10 : 10 ≤ r := by rw [hr, le_div_iff₀ hH0]; linarith
  have hr0 : 0 < r := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  set m := ⌊X⌋₊ with hm
  have hK0 := Kf_nonneg M m
  have hC0 : 0 ≤ (16 * 81 * Lg + 83) / H := by positivity
  by_cases hout : X ≤ N / 2 ∨ 8 * N ≤ X
  · rw [Sm_eq_zero hN0 hr10 hout, gw_exp_eq_zero hN0 hout]
    simp only [zero_mul, sub_self, abs_zero]
    positivity
  rw [not_or, not_le, not_le] at hout
  obtain ⟨hx1, hx2⟩ := hout
  obtain ⟨M', hM'⟩ := exists_nat_ge (max (Real.exp (x + 1)) (4 * N))
  have hM1 := (le_max_left _ _).trans hM'
  have hM2 := (le_max_right _ _).trans hM'
  have hrX : r ≤ X := by
    rw [hr, div_le_iff₀ hH0]; nlinarith
  have hrie := riemann hr10 hrX hM1
  have hrXH : 40 * r / X ≤ 80 / H := by
    rw [div_le_div_iff₀ hX0 hH0, hr]
    have : N / H * H = N := div_mul_cancel₀ _ hH0.ne'
    nlinarith
  set T := ∑ n ∈ Icc 1 M', tri r (x - Real.log n) / n with hT
  have hT81 : T ≤ 41 := by
    have := (abs_le.mp hrie).2
    have : 80 / H ≤ 40 := by rw [div_le_iff₀ hH0]; linarith
    linarith
  have hδ0 : 0 < 1 / r := by positivity
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  -- the relevant `n`
  have hnear : ∀ n ∈ Icc 1 M', tri r (x - Real.log n) ≠ 0 →
      |(n : ℝ) - X| ≤ 16 * H ∧ X * (9 / 10) ≤ n := by
    intro n hn hne
    have h2 := near hδ0.le (by linarith) (mem_Icc.mp hn).1 (lt_of_tri_ne_zero hr0 hne).le
    have h3 : X * (1 / r) ≤ 8 * H := by
      rw [hr, one_div_div, mul_div_assoc', div_le_iff₀ hN0]; nlinarith
    have h4 : X * (1 / r) ≤ X * (1 / 10) := by gcongr
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [h2.1, h2.2]
  -- the three parts
  have hdecomp : Sm N r x - gw (X / N) * F m =
      (∑ n ∈ Icc 1 M', gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)) +
      F m * ((∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)) +
        gw (X / N) * (T - 1)) := by
    rw [Sm_extend hN0 hM2, hT, mul_sub, mul_sum, ← add_sub_assoc, ← sum_add_distrib, mul_sub, mul_sum,
      ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      unfold cf; ring
    · ring
  have p1 : |∑ n ∈ Icc 1 M', gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)| ≤
      3 / H * Kf M m := by
    have hterm : ∀ n ∈ Icc 1 M', |gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)| ≤
        if n ≤ m + M ∧ m ≤ n + M then 3 / H * |F n - F m| else 0 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases hz : tri r (x - Real.log n) = 0
      · rw [hz]
        simp only [mul_zero, zero_mul, abs_zero]
        split_ifs <;> positivity
      obtain ⟨h1, h2⟩ := hnear n hn hz
      rw [abs_le] at h1
      have hfl := Nat.floor_le hX0.le
      have hlt := Nat.lt_floor_add_one X
      have c : n ≤ m + M ∧ m ≤ n + M := by
        constructor
        · have : (n : ℝ) ≤ m + M := by rw [hm]; linarith
          exact_mod_cast this
        · have : (m : ℝ) ≤ n + M := by rw [hm]; linarith
          exact_mod_cast this
      rw [if_pos c, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (gw_nonneg _) hn0.le) (tri_nonneg hr0.le _))]
      calc gw (n / N) / n * tri r (x - Real.log n) ≤ 1 / n * r := by
            gcongr
            · exact tri_nonneg hr0.le _
            · exact gw_le_one _
            · exact tri_le hr0.le _
        _ ≤ 1 / (N * (9 / 20)) * r := by gcongr; linarith
        _ = 20 / 9 / H := by rw [hr]; field_simp
        _ ≤ 3 / H := by gcongr; norm_num
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_Kf M m _ fun n hn => (mem_filter.mp hn).2
  have p2 : |∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)| ≤
      16 * 81 * Lg / H := by
    have hterm : ∀ n ∈ Icc 1 M', |(gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)| ≤
        Lg * (16 * H / N) * (tri r (x - Real.log n) / n) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases hz : tri r (x - Real.log n) = 0
      · rw [hz]; simp
      obtain ⟨h1, _⟩ := hnear n hn hz
      rw [abs_mul, abs_of_nonneg (div_nonneg (tri_nonneg hr0.le _) hn0.le)]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (tri_nonneg hr0.le _) hn0.le)
      refine (hlip _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hN0]
      gcongr
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← mul_sum, ← hT]
    have hT0 : 0 ≤ T := sum_nonneg fun n _ => div_nonneg (tri_nonneg hr0.le _) n.cast_nonneg
    calc Lg * (16 * H / N) * T ≤ Lg * (16 * H / (20 * H ^ 2)) * 81 := by
          gcongr; linarith
      _ ≤ _ := by
          have : Lg * (16 * H / (20 * H ^ 2)) * 81 = 16 * 81 * Lg / H / 20 := by field_simp
          rw [this]
          have : 0 ≤ 16 * 81 * Lg / H := by positivity
          linarith
  have p3 : |gw (X / N) * (T - 1)| ≤ 80 / H := by
    rw [abs_mul, abs_of_nonneg (gw_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gw_le_one _)).trans (hrie.trans hrXH)
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (F_nonneg m)]
  have p5 : F m * |(∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)) +
      gw (X / N) * (T - 1)| ≤ 16 * 81 * Lg / H + 80 / H :=
    (mul_le_of_le_one_left (abs_nonneg _) (F_le_one m)).trans
      ((abs_add_le _ _).trans (add_le_add p2 p3))
  have e : (16 * 81 * Lg + 83) / H * (1 + Kf M m) = 16 * 81 * Lg / H + 80 / H + 3 / H * Kf M m +
      3 / H + (16 * 81 * Lg + 80) / H * Kf M m := by field_simp; ring
  rw [e]
  have : 0 ≤ 3 / H := by positivity
  have : 0 ≤ (16 * 81 * Lg + 80) / H * Kf M m := by positivity
  linarith

end E424.Sm35
