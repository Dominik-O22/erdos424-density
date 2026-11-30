module

public import E424.Rigidity.Setup

@[expose] public section

/-!
# Section 5: Lemmas 18-24 (all proved, from section 4)
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Summand of the defect of `(s, n)`: nonnegative on windows with `lo ≥ s²`. -/
theorem defect_nonneg {s n : ℕ} (hs : s ∈ A) (hs3 : s % 3 = 2) (hn : 1 ≤ n) (hsn : s ∣ n)
    (hne : s * s ≠ n) : 0 ≤ f (n / s) - f (n - 1) := by
  obtain ⟨y, rfl⟩ := hsn
  have hs1 : 0 < s := by omega
  have hy1 : 1 ≤ y := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left y hs1]
  by_cases hyU : y ∈ U
  · linarith [L4 hs hyU (fun h => hne (by rw [← h]))]
  · rw [f_eq_zero_of_not_U hyU, f_eq_zero_of_not_U fun h => hyU ((mem_U_iff_of_mod hs3 hy1).mp h)]
    simp

/-- For large `lo`, `s² < lo` for all `s ≤ exp √(log lo)`. -/
theorem exp_sq_lt : ∃ N0 : ℝ, ∀ lo ≥ N0, Real.exp (Real.sqrt (Real.log lo)) ^ 2 < lo := by
  refine ⟨Real.exp 9, fun lo hlo => ?_⟩
  have h0 : 0 < lo := (Real.exp_pos 9).trans_le hlo
  have hl : 9 ≤ Real.log lo := by rwa [Real.le_log_iff_exp_le h0]
  rw [← Real.exp_nat_mul]
  conv_rhs => rw [← Real.exp_log h0]
  rw [Real.exp_lt_exp]
  have h1 := Real.sq_sqrt (show 0 ≤ Real.log lo by linarith)
  have h2 : 3 ≤ Real.sqrt (Real.log lo) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  push_cast
  nlinarith

/-- **Lemma 18**, class by class: `|δ_a - (b(r) - b(ρr-1))| ≤ x + 2 edge`, `a = ρ r`. -/
theorem L18_aux (K η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ r < 54,
      |W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1))) -
        ms (T ρ) * (bcl W r - bcl W ((ρ * r + 53) % 54))| ≤ ms (T ρ) * (x + 2 * W.edge) := by
  obtain ⟨N1, hfam⟩ := E_family_le η hη
  refine ⟨max N1 (4 / η), fun W J T x hS ρ hρ r hr => ?_⟩
  have hL := hS.adm.len_pos hη
  have hR := hS.rig ρ hρ
  have hsm := small_le_edge hη (hS.adm.mono (le_max_right _ _)) le_rfl
  set M := ms (T ρ) with hM
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hM0 : 0 < M := by
    rcases (ms_nonneg (T ρ)).lt_or_eq with h | h
    · exact h
    · exfalso; have := hR.le_ms; rw [← h] at this; linarith
  set a := ρ * r % 54 with ha
  -- first part
  have h1 := hfam W (hS.adm.mono (le_max_left _ _)) (T ρ)
    (fun s hs => ⟨by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩)
    (fun y => ind (y % 54 = r) * f y) (fun y => mul_nonneg (ind_nonneg _) (f_nonneg _))
    (fun y => mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _))
  -- second part
  have h2 : |W.E (fun n => ind (n % 54 = a) * f (n - 1) * (M - rc (T ρ) n))| ≤ x * M := by
    have := hS.bound ρ hρ a (Nat.mod_lt _ (by norm_num))
    unfold Dl at this
    rwa [div_le_iff₀ hM0] at this
  have h3 := E_shift_le hη hS.adm 1 (fun n => ind (n % 54 = a) * f (n - 1)) 1 (fun n => by
    rw [abs_of_nonneg (mul_nonneg (ind_nonneg _) (f_nonneg _))]
    exact mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _))
  have h4 : W.E (fun n => ind ((n + 1) % 54 = a) * f (n + 1 - 1)) = bcl W ((ρ * r + 53) % 54) := by
    unfold bcl
    congr 1
    funext n
    have : (n + 1) % 54 = a ↔ n % 54 = (ρ * r + 53) % 54 := by omega
    rw [Nat.add_sub_cancel, ind_congr this]
  beta_reduce at h3
  rw [h4] at h3
  have h5 : W.E (fun n => ind (n % 54 = a) * f (n - 1) * (M - rc (T ρ) n)) =
      M * W.E (fun n => ind (n % 54 = a) * f (n - 1)) -
        W.E (fun n => ind (n % 54 = a) * f (n - 1) * rc (T ρ) n) := by
    rw [← Win.E_const_mul, ← Win.E_sub]
    congr 1; funext n; ring
  have h6 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = a) * (f (n / s) - f (n - 1))) =
      W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n / s % 54 = r) * f (n / s)) -
        W.E (fun n => ind (n % 54 = a) * f (n - 1) * rc (T ρ) n) := by
    rw [← Win.E_sub]
    congr 1; funext n
    rw [rc_eq_sum', mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_filter] at hs
    obtain ⟨hsT, y, rfl⟩ := hs
    have hsρ := (hR.mem s hsT).2.1
    have hs0 : 0 < s := by rcases hρ with rfl | rfl <;> omega
    rw [Nat.mul_div_cancel_left y hs0]
    have hiff : s * y % 54 = a ↔ y % 54 = r := by
      rw [Nat.mul_mod, hsρ, ha]
      have hy := Nat.mod_lt y (show 0 < 54 by norm_num)
      generalize y % 54 = y' at hy
      rcases hρ with rfl | rfl <;> omega
    rw [ind_congr hiff]
    ring
  rw [h6]
  have hb : W.E (fun y => ind (y % 54 = r) * f y) = bcl W r := rfl
  beta_reduce at h1
  rw [hb] at h1
  rw [h5] at h2
  rw [abs_le] at *
  have h7 : 1 * (4 / (W.lo * W.len)) ≤ W.edge := by linarith
  push_cast at h3
  have h8 : -W.edge ≤ bcl W ((ρ * r + 53) % 54) - W.E (fun n => ind (n % 54 = a) * f (n - 1)) := by linarith [h3.1]
  have h9 : bcl W ((ρ * r + 53) % 54) - W.E (fun n => ind (n % 54 = a) * f (n - 1)) ≤ W.edge := by linarith [h3.2]
  have h10 := mul_le_mul_of_nonneg_left h8 hM0.le
  have h11 := mul_le_mul_of_nonneg_left h9 hM0.le
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma 18.** The total defect and the class identity. -/
theorem L18 (K η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) / ms (T ρ) ≤
        54 * (x + 2 * W.edge) ∧
      ∀ r < 54, |bcl W r - bcl W ((ρ * r + 53) % 54)| ≤ 55 * (x + 2 * W.edge) := by
  obtain ⟨N1, haux⟩ := L18_aux K η hη
  obtain ⟨N2, hexp⟩ := exp_sq_lt
  refine ⟨max N1 N2, fun W J T x hS ρ hρ => ?_⟩
  have hL := hS.adm.len_pos hη
  have hR := hS.rig ρ hρ
  have hsq := hexp W.lo ((le_max_right _ _).trans hS.adm.le_lo)
  set M := ms (T ρ) with hM
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hM0 : 0 < M := by
    rcases (ms_nonneg (T ρ)).lt_or_eq with h | h
    · exact h
    · exfalso; have := hR.le_ms; rw [← h] at this; linarith
  set d : ℕ → ℝ := fun r =>
    W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1))) with hd
  have hb : ∀ r < 54, |d r - M * (bcl W r - bcl W ((ρ * r + 53) % 54))| ≤ M * (x + 2 * W.edge) :=
    fun r hr => haux W J T x (hS.mono (le_max_left _ _)) ρ hρ r hr
  have hd0 : ∀ r, 0 ≤ d r := fun r => by
    refine Win.E_nonneg hL.le fun n hn => sum_nonneg fun s hs => mul_nonneg (ind_nonneg _) ?_
    rw [mem_filter] at hs
    have hmem := hR.mem s hs.1
    have hn1 := one_le_of_mem_pts hS.adm hn
    refine defect_nonneg hmem.1 (by omega) hn1 hs.2 fun h => ?_
    have h1 := Win.lo_lt_of_mem_pts hS.adm.lo_pos.le hn
    have h2 : (n : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  have htot : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) = ∑ r ∈ range 54, d r := by
    have : (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) = fun n =>
        ∑ r ∈ range 54, ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1)) := by
      funext n
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_mul]
      have : ∑ r ∈ range 54, ind (n % 54 = ρ * r % 54) = 1 := by
        have hn := Nat.mod_lt n (show 0 < 54 by norm_num)
        generalize n % 54 = m at hn
        have hex : ∃ r ∈ range 54, m = ρ * r % 54 ∧ ∀ r' ∈ range 54, m = ρ * r' % 54 → r' = r := by
          rcases hρ with rfl | rfl
          · exact ⟨53 * m % 54, mem_range.mpr (Nat.mod_lt _ (by norm_num)), by omega, fun r' h' h => by
              rw [mem_range] at h'; omega⟩
          · exact ⟨47 * m % 54, mem_range.mpr (Nat.mod_lt _ (by norm_num)), by omega, fun r' h' h => by
              rw [mem_range] at h'; omega⟩
        obtain ⟨r, hr, hm, huniq⟩ := hex
        rw [sum_eq_single_of_mem r hr fun r' h' hne => ind_false fun h => hne (huniq r' h' h)]
        exact ind_true hm
      rw [this, one_mul]
    rw [this]
    unfold Win.E
    rw [Win.sum_finset_sum, sum_div]
    rfl
  have hperm : ∑ r ∈ range 54, bcl W ((ρ * r + 53) % 54) = ∑ r ∈ range 54, bcl W r := by
    generalize bcl W = β
    rcases hρ with rfl | rfl <;> · simp [sum_range_succ]; ring
  have hsumd : ∑ r ∈ range 54, d r ≤ 54 * (M * (x + 2 * W.edge)) := by
    have h1 : ∑ r ∈ range 54, d r ≤
        ∑ r ∈ range 54, (M * (bcl W r - bcl W ((ρ * r + 53) % 54)) + M * (x + 2 * W.edge)) :=
      sum_le_sum fun r hr => by linarith [(abs_le.mp (hb r (mem_range.mp hr))).2]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hperm, sub_self, mul_zero, zero_add, sum_const,
      card_range, nsmul_eq_mul] at h1
    exact_mod_cast h1
  refine ⟨?_, fun r hr => ?_⟩
  · rw [htot, div_le_iff₀ hM0]; linarith
  · have h1 := abs_le.mp (hb r hr)
    have h2 : d r ≤ 54 * (M * (x + 2 * W.edge)) :=
      (single_le_sum (fun i _ => hd0 i) (mem_range.mpr hr)).trans hsumd
    have h3 := hd0 r
    have hM' : M * |bcl W r - bcl W ((ρ * r + 53) % 54)| ≤ M * (55 * (x + 2 * W.edge)) := by
      rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0, abs_le]
      constructor <;> linarith
    exact le_of_mul_le_mul_left hM' hM0

/-- **Lemma 19** in the form used: if `β` is nearly invariant under `r ↦ 53 r - 1` and `r ↦ 23 r - 1` mod 54,
it is nearly constant on the two orbits `{0,5} mod 6` and `{2,3} mod 6` of `U` mod 54. -/
theorem L19 (β : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ r < 54, |β r - β ((ρ * r + 53) % 54)| ≤ c) :
    ∀ r < 54, r % 3 ≠ 1 → |β r - β (if r % 6 = 0 ∨ r % 6 = 5 then 0 else 2)| ≤ 36 * c := by
  have e53 := h 53 (Or.inl rfl)
  have e23 := h 23 (Or.inr rfl)
  have h0 : |β 0 - β 0| ≤ 0 * c := by simp
  have h2 : |β 2 - β 2| ≤ 0 * c := by simp
  have h53 : |β 53 - β 0| ≤ 1 * c := by
    have := e53 0 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h0.1, h0.2, this.1, this.2]
  have h47 : |β 47 - β 0| ≤ 1 * c := by
    have := e23 47 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h0.1, h0.2, this.1, this.2]
  have h30 : |β 30 - β 0| ≤ 2 * c := by
    have := e23 53 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h53.1, h53.2, this.1, this.2]
  have h6 : |β 6 - β 0| ≤ 2 * c := by
    have := e53 6 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h47.1, h47.2, this.1, this.2]
  have h42 : |β 42 - β 0| ≤ 2 * c := by
    have := e23 42 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h47.1, h47.2, this.1, this.2]
  have h23 : |β 23 - β 0| ≤ 3 * c := by
    have := e53 23 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h30.1, h30.2, this.1, this.2]
  have h41 : |β 41 - β 0| ≤ 3 * c := by
    have := e23 30 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h30.1, h30.2, this.1, this.2]
  have h5 : |β 5 - β 0| ≤ 3 * c := by
    have := e23 5 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h6.1, h6.2, this.1, this.2]
  have h29 : |β 29 - β 0| ≤ 3 * c := by
    have := e23 6 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h6.1, h6.2, this.1, this.2]
  have h11 : |β 11 - β 0| ≤ 3 * c := by
    have := e53 11 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h42.1, h42.2, this.1, this.2]
  have h48 : |β 48 - β 0| ≤ 4 * c := by
    have := e23 48 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h23.1, h23.2, this.1, this.2]
  have h12 : |β 12 - β 0| ≤ 4 * c := by
    have := e53 12 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h41.1, h41.2, this.1, this.2]
  have h24 : |β 24 - β 0| ≤ 4 * c := by
    have := e23 41 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h41.1, h41.2, this.1, this.2]
  have h18 : |β 18 - β 0| ≤ 4 * c := by
    have := e23 29 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h29.1, h29.2, this.1, this.2]
  have h36 : |β 36 - β 0| ≤ 4 * c := by
    have := e23 11 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h11.1, h11.2, this.1, this.2]
  have h35 : |β 35 - β 0| ≤ 5 * c := by
    have := e23 35 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h48.1, h48.2, this.1, this.2]
  have h17 : |β 17 - β 0| ≤ 5 * c := by
    have := e23 17 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h12.1, h12.2, this.1, this.2]
  have h51 : |β 51 - β 2| ≤ 1 * c := by
    have := e53 2 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h45 : |β 45 - β 2| ≤ 1 * c := by
    have := e23 2 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h33 : |β 33 - β 2| ≤ 1 * c := by
    have := e23 33 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h14 : |β 14 - β 2| ≤ 2 * c := by
    have := e23 14 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h51.1, h51.2, this.1, this.2]
  have h38 : |β 38 - β 2| ≤ 2 * c := by
    have := e23 51 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h51.1, h51.2, this.1, this.2]
  have h8 : |β 8 - β 2| ≤ 2 * c := by
    have := e53 8 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h45.1, h45.2, this.1, this.2]
  have h20 : |β 20 - β 2| ≤ 2 * c := by
    have := e53 20 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h33.1, h33.2, this.1, this.2]
  have h32 : |β 32 - β 2| ≤ 2 * c := by
    have := e23 32 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h33.1, h33.2, this.1, this.2]
  have h3 : |β 3 - β 2| ≤ 3 * c := by
    have := e23 3 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h14.1, h14.2, this.1, this.2]
  have h39 : |β 39 - β 2| ≤ 3 * c := by
    have := e53 14 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h14.1, h14.2, this.1, this.2]
  have h15 : |β 15 - β 2| ≤ 3 * c := by
    have := e53 15 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h38.1, h38.2, this.1, this.2]
  have h9 : |β 9 - β 2| ≤ 3 * c := by
    have := e23 38 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h38.1, h38.2, this.1, this.2]
  have h21 : |β 21 - β 2| ≤ 3 * c := by
    have := e23 8 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h8.1, h8.2, this.1, this.2]
  have h27 : |β 27 - β 2| ≤ 3 * c := by
    have := e23 20 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h20.1, h20.2, this.1, this.2]
  have h50 : |β 50 - β 2| ≤ 4 * c := by
    have := e53 3 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, this.1, this.2]
  have h26 : |β 26 - β 2| ≤ 4 * c := by
    have := e23 26 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, this.1, this.2]
  have h44 : |β 44 - β 2| ≤ 4 * c := by
    have := e23 44 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h39.1, h39.2, this.1, this.2]
  intro r hr hr3
  interval_cases r <;> first | (exact absurd rfl hr3) | (norm_num; linarith)

/-- The classes mod 54 of `T_s(U) = {s u - 1 : u ∈ U}`. -/
def Tcl (s : ℕ) : Finset ℕ := (range 54).filter fun c => s ∣ c + 1 ∧ (c + 1) / s % 3 ≠ 1

theorem sum_cl (W : Win) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n ↔ P (n % 54)) :
    W.E (fun n => ind (P n) * f n) = ∑ c ∈ range 54 with P c, bcl W c := by
  have : (fun n => ind (P n) * f n) = fun n => ∑ c ∈ range 54 with P c, ind (n % 54 = c) * f n := by
    funext n
    rw [← sum_mul]
    congr 1
    have hn : n % 54 ∈ range 54 := mem_range.mpr (Nat.mod_lt _ (by norm_num))
    by_cases h : P n
    · rw [ind_true h, sum_eq_single_of_mem (n % 54) (mem_filter.mpr ⟨hn, (hP n).mp h⟩)
        fun c _ hne => ind_false fun h => hne h.symm]
      exact (ind_true rfl).symm
    · rw [ind_false h]
      refine (sum_eq_zero fun c hc => ind_false fun hcn => h ?_).symm
      rw [hP, hcn]; exact (mem_filter.mp hc).2
  rw [this]
  unfold Win.E bcl Win.E
  rw [Win.sum_finset_sum, sum_div]

/-- Exact dilation read backwards: `∑_{y ∈ W} G(y)/y` as a sum over multiples of `s` in `sW`. -/
theorem E_dilate_lower (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ s : ℕ, 1 ≤ s →
    (s : ℝ) ≤ 9 → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    s * (W.E (fun n => if s ∣ n then G (n / s) else 0) - W.edge) ≤ W.E G := by
  obtain ⟨N0, hd⟩ := dilate_le_edge η hη
  obtain ⟨N1, hexp⟩ := const_le_exp 9
  refine ⟨max N0 N1, fun W hW s hs hs9 G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set W' : Win := ⟨s * W.lo, s * W.hi⟩ with hW'
  have hdiv : W'.div s = W := by
    simp only [hW', Win.div]
    rw [mul_div_cancel_left₀ _ hs0.ne', mul_div_cancel_left₀ _ hs0.ne']
  have hlo' : 0 < W'.lo := by change 0 < s * W.lo; positivity
  have hhi' : W'.lo ≤ W'.hi := mul_le_mul_of_nonneg_left hW.lo_lt.le hs0.le
  have e1 := L17_dilate W' hlo'.le hhi' hs G
  rw [hdiv] at e1
  have e2 := L17_div W' hlo' hhi' s hs1 (fun n => if s ∣ n then G (n / s) else 0)
    (fun n => by split_ifs <;> simp [h0]) (fun n => by split_ifs <;> simp [h1])
  rw [hdiv, e1] at e2
  have e3 := hd W (hW.mono (le_max_left _ _)) s hs1
    (hs9.trans (hexp W.lo ((le_max_right _ _).trans hW.le_lo)))
  rw [div_le_iff₀ hL] at e3
  have e4 : (s : ℝ) / W'.lo ≤ s / W.lo := by
    change (s : ℝ) / (s * W.lo) ≤ _
    gcongr
    nlinarith
  have e5 := (abs_le.mp e2).2
  have e6 : W.sum (fun n => if s ∣ n then G (n / s) else 0) - W.edge * W.len ≤ W.sum G / s := by linarith
  rw [le_div_iff₀ hs0] at e6
  unfold Win.E
  rw [le_div_iff₀ hL]
  calc s * (W.sum (fun n => if s ∣ n then G (n / s) else 0) / W.len - W.edge) * W.len
      = (W.sum (fun n => if s ∣ n then G (n / s) else 0) - W.edge * W.len) * s := by
        field_simp
    _ ≤ _ := e6

/-- **Lemma 20.** -/
theorem L20 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ s : ℕ, s = 2 ∨ s = 3 ∨ s = 9 → W.mu (Es s) ≤ C * dp W J x := by
  classical
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨N2, hdil⟩ := E_dilate_lower η hη
  refine ⟨72 * 36 * 55 * 3 + 18, by norm_num, max (max N1 N2) (max 9 (4 / η)), fun W J T x hS s hs => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hlo9 : 9 ≤ W.lo := le_trans (by simp) hA.le_lo
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have hedge := edge_pos hA
  set c := 55 * (x + 2 * W.edge) with hc
  have hc0 : 0 ≤ c := by have := hS.x_nonneg; positivity
  have hs1 : 1 ≤ s := by omega
  have hs9 : (s : ℝ) ≤ 9 := by exact_mod_cast (by omega : s ≤ 9)
  have hsA : s ∈ A := by rcases hs with rfl | rfl | rfl; exacts [two_mem, three_mem, nine_mem]
  -- near constancy on the two orbits
  have hnear := L19 (bcl W) c hc0 fun ρ hρ r hr => (h18 W J T x (hS.mono (by simp)) ρ hρ).2 r hr
  -- upper bound by the difference of averages
  set G : ℕ → ℝ := fun y => ind (y ∈ U) * f (s * y - 1) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (ind_nonneg _) (f_nonneg _)
  have hG1 : ∀ y, G y ≤ 1 := fun y => mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _)
  have hmu : W.mu (Es s) ≤ W.E f - W.E G := by
    rw [← Win.E_sub]
    refine Win.E_mono hL.le fun y hy => ?_
    have hy9 : (9 : ℝ) < y := hlo9.trans_lt (Win.lo_lt_of_mem_pts hA.lo_pos.le hy)
    have hne : s ≠ y := fun h => by rw [h] at hs9; linarith
    by_cases hU : y ∈ U
    · have h4 := L4 hsA hU hne
      simp only [hG]
      rw [ind_true hU, one_mul]
      by_cases he : f y = f (s * y - 1)
      · rw [ind_false fun h => h.2 he]; linarith
      · rw [ind_true (show y ∈ Es s from ⟨hU, he⟩)]
        rcases f_eq_zero_or_one y with h | h <;> rcases f_eq_zero_or_one (s * y - 1) with h' | h' <;>
          rw [h, h'] at h4 he ⊢ <;> first | linarith | exact absurd rfl he
    · simp only [hG]
      rw [ind_false hU, ind_false fun h => hU h.1, f_eq_zero_of_not_U hU]; simp
  -- the dilated average in classes
  set H : ℕ → ℝ := fun n => if s ∣ n then G (n / s) else 0 with hH
  have hH0 : ∀ n, 0 ≤ H n := fun n => by simp only [hH]; split_ifs <;> simp [hG0]
  have hH1 : ∀ n, H n ≤ 1 := fun n => by simp only [hH]; split_ifs <;> simp [hG1]
  have hlow := hdil W (hA.mono (by simp)) s hs1 hs9 G hG0 hG1
  have hsh := E_shift_le hη hA 1 H 1 fun n => by rw [abs_of_nonneg (hH0 n)]; exact hH1 n
  have hcl : W.E (fun n => H (n + 1)) = ∑ a ∈ Tcl s, bcl W a := by
    unfold Tcl
    rw [← sum_cl W (fun n => s ∣ n + 1 ∧ (n + 1) / s % 3 ≠ 1) (fun n => by
      rcases hs with rfl | rfl | rfl <;> omega)]
    congr 1
    funext n
    simp only [hH, hG]
    by_cases hd : s ∣ n + 1
    · rw [if_pos hd]
      obtain ⟨y, hy⟩ := hd
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero fun h => by rw [h] at hy; omega
      rw [hy, Nat.mul_div_cancel_left y hs1, show s * y - 1 = n by omega]
      congr 1
      refine ind_congr ⟨fun h => ⟨dvd_mul_right s y, h.2⟩, fun h => ⟨hy1, h.2⟩⟩
    · rw [if_neg hd, ind_false fun h => hd h.1, zero_mul]
  rw [hcl] at hsh
  have hsh' := (abs_le.mp hsh).2
  -- total average in classes
  have hf : W.E f = ∑ a ∈ range 54 with a % 3 ≠ 1, bcl W a := by
    rw [← sum_cl W (fun n => n % 3 ≠ 1) (fun n => by omega)]
    congr 1; funext n
    by_cases h : n % 3 ≠ 1
    · rw [ind_true h, one_mul]
    · rw [ind_false h, zero_mul, f_eq_zero_of_not_U fun hU => h hU.2]
  set b : ℕ → ℝ := fun a => bcl W (if a % 6 = 0 ∨ a % 6 = 5 then 0 else 2) with hb
  have hup : W.E f ≤ 18 * bcl W 0 + 18 * bcl W 2 + 36 * (36 * c) := by
    have h1 : ∑ a ∈ range 54 with a % 3 ≠ 1, bcl W a ≤
        ∑ a ∈ range 54 with a % 3 ≠ 1, (b a + 36 * c) := sum_le_sum fun a ha => by
      rw [mem_filter, mem_range] at ha
      linarith [(abs_le.mp (hnear a ha.1 ha.2)).2]
    rw [hf]
    refine h1.trans (le_of_eq ?_)
    simp only [sum_filter, sum_range_succ, range_zero, sum_empty, hb]
    norm_num
    ring
  have hdown : 18 * bcl W 0 + 18 * bcl W 2 - 36 * (36 * c) ≤ s * ∑ a ∈ Tcl s, bcl W a := by
    have h1 : ∑ a ∈ Tcl s, (b a - 36 * c) ≤ ∑ a ∈ Tcl s, bcl W a := sum_le_sum fun a ha => by
      rw [Tcl, mem_filter, mem_range] at ha
      have h3 : a % 3 ≠ 1 := by rcases hs with rfl | rfl | rfl <;> omega
      linarith [(abs_le.mp (hnear a ha.1 h3)).1]
    have h2 : (s : ℝ) * ∑ a ∈ Tcl s, (b a - 36 * c) = 18 * bcl W 0 + 18 * bcl W 2 - 36 * (36 * c) := by
      rcases hs with rfl | rfl | rfl
      all_goals
        simp only [Tcl, sum_filter, sum_range_succ, range_zero, sum_empty, hb]
        norm_num
        ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  -- conclusion
  have hdpx : c ≤ 55 * 3 * dp W J x := by
    have h1 : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    have h2 := hS.x_nonneg
    rw [hc]; unfold dp; linarith
  have hed := hS.edge_le_dp
  have h1e : s * (∑ a ∈ Tcl s, bcl W a - 2 * W.edge) ≤ W.E G := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hlow
    push_cast at hsh'
    linarith
  have hs18 : (s : ℝ) * (2 * W.edge) ≤ 18 * W.edge := by nlinarith
  have h1e' : s * ∑ a ∈ Tcl s, bcl W a - 18 * W.edge ≤ W.E G := by
    have : s * (∑ a ∈ Tcl s, bcl W a - 2 * W.edge) = s * ∑ a ∈ Tcl s, bcl W a - s * (2 * W.edge) := by ring
    linarith
  linarith

/-- `G1 ⊂ {3n ∈ E_3} ∪ E_9`, `G3 = {3n ∈ G1}`, `G2 ⊂ {9n ∈ E_2} ∪ {6n ∈ E_3} ∪ G3`. -/
theorem G_subsets {n : ℕ} (hn : 1 ≤ n) :
    (n ∈ G1 → 3 * n ∈ Es 3 ∨ n ∈ Es 9) ∧ (n ∈ G3 → 3 * n ∈ G1) ∧
    (n ∈ G2 → (9 * n ∈ Es 2 ∨ 6 * n ∈ Es 3) ∨ n ∈ G3) := by
  have hU : ∀ m : ℕ, 1 ≤ m → m % 3 = 0 → m ∈ U := fun m h1 h3 => ⟨h1, by omega⟩
  refine ⟨fun ⟨hnU, hne⟩ => ?_, fun h => ⟨hU _ (by omega) (by omega), h⟩, fun h => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    have h1 : f (3 * n) = f (3 * (3 * n) - 1) := by
      by_contra h; exact hcon.1 ⟨hU _ (by omega) (by omega), h⟩
    have h2 : f n = f (9 * n - 1) := by
      by_contra h; exact hcon.2 ⟨hnU, h⟩
    refine hne ?_
    unfold F
    rw [h1, h2, show 3 * (3 * n) - 1 = 9 * n - 1 by omega]
  · by_contra hcon
    rw [not_or, not_or] at hcon
    have h1 : f (9 * n) = f (2 * (9 * n) - 1) := by
      by_contra h; exact hcon.1.1 ⟨hU _ (by omega) (by omega), h⟩
    have h2 : f (6 * n) = f (3 * (6 * n) - 1) := by
      by_contra h; exact hcon.1.2 ⟨hU _ (by omega) (by omega), h⟩
    have h3 : F (3 * n) = F n := by
      by_contra h; exact hcon.2 h
    refine h ?_
    rw [← h3]
    unfold F
    rw [show 3 * (2 * n) = 6 * n by omega, show 3 * (3 * n) = 9 * n by omega, h1, h2,
      show 3 * (6 * n) - 1 = 2 * (9 * n) - 1 by omega]

/-- **Lemma 21.** -/
theorem L21 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.mu G1 ≤ C * dp W J x ∧ W.mu G2 ≤ C * dp W J x ∧ W.mu G3 ≤ C * dp W J x := by
  obtain ⟨C, hC, N1, h20⟩ := L20 K η hη
  obtain ⟨N2, hmul⟩ := mu_mul_le η hη
  obtain ⟨N3, hexp⟩ := const_le_exp 9
  refine ⟨40 * (C + 1), by positivity, max N1 (max N2 N3), fun W J T x hS => ?_⟩
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hL := hS.adm.len_pos hη
  have hlo := hS.adm.lo_pos
  have h9 := hexp W.lo ((le_max_right _ _).trans ((le_max_right _ _).trans hS.adm.le_lo))
  have hA2 : W.Adm η N2 := hS.adm.mono (by simp)
  have hE := h20 W J T x (hS.mono (by simp))
  have e2 := hE 2 (by simp)
  have e3 := hE 3 (by simp)
  have e9 := hE 9 (by simp)
  have m3 := fun S => hmul W hA2 3 (by norm_num) (le_trans (by norm_num) h9) S
  have m6 := fun S => hmul W hA2 6 (by norm_num) (le_trans (by norm_num) h9) S
  have m9 := fun S => hmul W hA2 9 (by norm_num) (le_trans (by norm_num) h9) S
  push_cast at m3 m6 m9
  have hn1 : ∀ n ∈ W.pts, 1 ≤ n := fun n hn => by
    have := Win.lo_lt_of_mem_pts hlo.le hn
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hG1 : W.mu G1 ≤ W.E (fun n => ind (3 * n ∈ Es 3)) + W.mu (Es 9) := by
    unfold Win.mu; rw [← Win.E_add]
    exact Win.E_mono hL.le fun n hn => (ind_mono (G_subsets (hn1 n hn)).1).trans (ind_or_le _ _)
  have hG3 : W.mu G3 ≤ W.E (fun n => ind (3 * n ∈ G1)) :=
    Win.E_mono hL.le fun n hn => ind_mono (G_subsets (hn1 n hn)).2.1
  have hG2 : W.mu G2 ≤ W.E (fun n => ind (9 * n ∈ Es 2)) + W.E (fun n => ind (6 * n ∈ Es 3)) + W.mu G3 := by
    unfold Win.mu; rw [← Win.E_add, ← Win.E_add]
    refine Win.E_mono hL.le fun n hn => (ind_mono (G_subsets (hn1 n hn)).2.2).trans ?_
    refine (ind_or_le _ _).trans ?_
    linarith [ind_or_le (9 * n ∈ Es 2) (6 * n ∈ Es 3)]
  have k1 := m3 (Es 3)
  have k2 := m3 G1
  have k3 := m9 (Es 2)
  have k4 := m6 (Es 3)
  have hCd : 0 ≤ C * dp W J x := by positivity
  have r : 40 * (C + 1) * dp W J x = 40 * (C * dp W J x) + 40 * dp W J x := by ring
  rw [r]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The defect sum `g(m) = ∑_{s ∣ m} (f(m/s) - f(m-1))` sampled at `m = 9n`. -/
theorem defect_nine (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ T : Finset ℕ,
    (∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) →
    W.E (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      9 * W.E (fun n => ∑ s ∈ T with s ∣ n, (f (n / s) - f (n - 1))) + 9 * (ms T * W.edge) := by
  obtain ⟨N1, hd⟩ := dilate_le_edge η hη
  obtain ⟨N2, hexp⟩ := const_le_exp (Real.exp 4)
  obtain ⟨N3, hsq⟩ := exp_sq_lt
  refine ⟨max N1 (max N2 N3), fun W hW T hT => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hhi := hW.hi_pos
  have hlt := hW.lo_lt
  set E := Real.exp (Real.sqrt (Real.log W.lo)) with hE
  have hE2 : E ^ 2 < W.lo := hsq W.lo (le_trans (by simp) hW.le_lo)
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  have hElo : E ≤ W.lo := by nlinarith
  have h4 := hd W (hW.mono (by simp)) (Real.exp 4) (Real.one_le_exp (by norm_num))
    (hexp W.lo (le_trans (by simp) hW.le_lo))
  rw [Real.log_exp, div_le_iff₀ hL] at h4
  have h4' : 4 ≤ W.edge * W.len := by
    have : 0 ≤ Real.exp 4 / W.lo := by positivity
    linarith
  set g : ℕ → ℝ := fun m => ∑ s ∈ T with s ∣ m, (f (m / s) - f (m - 1)) with hg
  have hs1 : ∀ s ∈ T, 1 ≤ s := fun s hs => by have := (hT s hs).2.1; omega
  -- nonnegativity of the summands above `lo`
  have hnn : ∀ m : ℕ, W.lo < m → ∀ s ∈ T, s ∣ m → 0 ≤ f (m / s) - f (m - 1) := by
    intro m hm s hs hsm
    have hmem := hT s hs
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := hlo.trans hm
      exact_mod_cast this
    refine defect_nonneg hmem.1 hmem.2.1 hm1 hsm fun h => ?_
    have h2 : (m : ℝ) ≤ E ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  have hgnn : ∀ m : ℕ, W.lo < m → 0 ≤ g m := fun m hm => sum_nonneg fun s hs => by
    rw [mem_filter] at hs; exact hnn m hm s hs.1 hs.2
  have hgrc : ∀ m, g m ≤ rc T m := fun m => by
    simp only [hg]
    rw [rc_eq_sum']
    exact sum_le_sum fun s _ => by linarith [f_le_one (m / s), f_nonneg (m - 1)]
  -- pointwise
  have hpt : W.sum (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      W.sum (fun n => g (9 * n)) := by
    refine Win.sum_mono fun n hn => ?_
    have hn0 := Win.lo_lt_of_mem_pts hlo.le hn
    have hn9 : W.lo < ((9 * n : ℕ) : ℝ) := by push_cast; linarith
    simp only [hg]
    have hsub : T.filter (· ∣ n) ⊆ T.filter (· ∣ 9 * n) := fun s hs => by
      rw [mem_filter] at *; exact ⟨hs.1, hs.2.mul_left 9⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun s hs _ => ?_)
    · refine sum_congr rfl fun s hs => ?_
      rw [mem_filter] at hs
      rw [Nat.mul_div_assoc 9 hs.2]
    · rw [mem_filter] at hs; exact hnn _ hn9 s hs.1 hs.2
  -- dilation by 9
  set W9 : Win := ⟨9 * W.lo, 9 * W.hi⟩ with hW9
  have hdiv : W9.div (9 : ℕ) = W := by
    simp only [hW9, Win.div]; push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num), mul_div_cancel_left₀ _ (by norm_num)]
  have e1 := L17_dilate W9 (by change 0 ≤ 9 * W.lo; positivity)
    (by change 9 * W.lo ≤ 9 * W.hi; linarith) (s := 9) (by norm_num) fun n => g (9 * n)
  rw [hdiv] at e1
  have e2 : W.sum (fun n => g (9 * n)) ≤ 9 * W9.sum g := by
    have : W9.sum (fun n => if 9 ∣ n then g (9 * (n / 9)) else 0) ≤ W9.sum g := by
      refine Win.sum_mono fun n hn => ?_
      have h9n : W9.lo < n := Win.lo_lt_of_mem_pts (by change 0 ≤ 9 * W.lo; positivity) hn
      change 9 * W.lo < n at h9n
      split_ifs with h
      · rw [Nat.mul_div_cancel' h]
      · exact hgnn n (by linarith)
    rw [e1] at this
    push_cast at this
    linarith
  -- concatenation
  have e3 : W9.sum g ≤ W.sum g + (Win.mk W.hi (9 * W.hi)).sum (rc T) := by
    have h1 := Win.sum_concat (g := g) (show W.lo ≤ W.hi from hlt.le) (show W.hi ≤ 9 * W.hi by linarith)
    have h2 : W9.sum g ≤ (Win.mk W.lo (9 * W.hi)).sum g := by
      unfold Win.sum Win.pts
      refine sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_left (Nat.floor_mono (by change W.lo ≤ 9 * W.lo; linarith))) fun n hn _ => ?_
      rw [mem_Ioc, Nat.floor_lt hlo.le] at hn
      exact div_nonneg (hgnn n hn.1) (Nat.cast_nonneg _)
    have h3 : (Win.mk W.hi (9 * W.hi)).sum g ≤ (Win.mk W.hi (9 * W.hi)).sum (rc T) :=
      Win.sum_mono fun n _ => hgrc n
    have h4 : (Win.mk W.lo W.hi).sum g = W.sum g := rfl
    linarith
  have e4 : (Win.mk W.hi (9 * W.hi)).sum (rc T) ≤ ms T * 4 := by
    have h1 : (Win.mk W.hi (9 * W.hi)).sum (rc T) =
        ∑ s ∈ T, ((Win.mk W.hi (9 * W.hi)).div s).sum (fun _ => 1) / s := by
      rw [← L17_family (Win.mk W.hi (9 * W.hi)) hhi.le (by change W.hi ≤ 9 * W.hi; linarith) T hs1
        fun _ _ => 1]
      exact Win.sum_congr fun n _ => rc_eq_sum' T n
    rw [h1, ms, sum_mul]
    refine sum_le_sum fun s hs => ?_
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1 s hs
    have hsle : (s : ℝ) ≤ W.hi := ((hT s hs).2.2.trans hElo).trans hlt.le
    have h2 := (abs_le.mp (sum_one_le ((Win.mk W.hi (9 * W.hi)).div s)
      (by simp only [Win.div]; positivity)
      (by simp only [Win.div]; gcongr; linarith))).2
    rw [Win.len_div hs0.ne'] at h2
    have h3 : (Win.mk W.hi (9 * W.hi)).len = Real.log 9 := by
      simp only [Win.len]; rw [mul_div_cancel_right₀ _ hhi.ne']
    have h5 : Real.log 9 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h6 : 1 / ((Win.mk W.hi (9 * W.hi)).div s).lo ≤ 1 := by
      simp only [Win.div]
      rw [one_div_div, div_le_one hhi]; exact hsle
    rw [div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hfin : W.sum (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      9 * W.sum g + 9 * (ms T * W.edge) * W.len := by
    have := mul_le_mul_of_nonneg_left h4' (ms_nonneg T)
    nlinarith
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine hfin.trans (le_of_eq ?_)
  field_simp

/-- Chain of Lemma 22: for `n = s z`, `s ≡ 2 mod 3`, `F(n) ≠ F(z)` only if `3n ∈ E_3`, or `(s, 9n)` is a
defect pair, or `z ∈ G3`. -/
theorem bad_le {s n : ℕ} (hn : 1 ≤ n) (hdef : 0 ≤ f (9 * (n / s)) - f (9 * n - 1)) :
    ind (F n ≠ F (n / s)) ≤
      ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3) := by
  by_cases h1 : 3 * n ∈ Es 3
  · rw [ind_true h1]
    linarith [ind_le_one (F n ≠ F (n / s)), ind_nonneg (n / s ∈ G3)]
  by_cases h3 : n / s ∈ G3
  · rw [ind_true h3]
    linarith [ind_le_one (F n ≠ F (n / s)), ind_nonneg (3 * n ∈ Es 3)]
  rw [ind_false h1, ind_false h3]
  have e1 : F n = f (9 * n - 1) := by
    by_contra h
    refine h1 ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show 3 * (3 * n) - 1 = 9 * n - 1 by omega]
    exact h
  have e2 : F (n / s) = f (9 * (n / s)) := by
    have : F (3 * (n / s)) = F (n / s) := by by_contra h; exact h3 h
    rw [← this]; unfold F
    rw [show 3 * (3 * (n / s)) = 9 * (n / s) by ring]
  rw [e1, e2]
  rcases f_eq_zero_or_one (9 * (n / s)) with h | h <;> rcases f_eq_zero_or_one (9 * n - 1) with h' | h' <;>
    first | (rw [h, h'] at hdef; linarith) | simp [ind, h, h']

/-- Consequences of `RigHyp` used repeatedly. -/
theorem RigHyp.ms_pos {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    0 < ms T := by
  have hJ0 : (0 : ℝ) < J := by positivity
  rcases (ms_nonneg T).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; have := h.le_ms; rw [← h1] at this; linarith

theorem RigHyp.K_pos {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    0 < K := by
  have hJ0 : (0 : ℝ) < J := by positivity
  have := h.le_ms
  have := h.ms_pos hJ
  by_contra hK
  nlinarith

/-- `J² / M^4 ≤ K^4 / J²`. -/
theorem RigHyp.ratio {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    (J : ℝ) ^ 2 / ms T ^ 4 ≤ K ^ 4 * (1 / (J : ℝ) ^ 2) := by
  have hJ0 : (0 : ℝ) < J := by positivity
  have hM := h.ms_pos hJ
  have h4 : (J : ℝ) ^ 4 ≤ (K * ms T) ^ 4 := pow_le_pow_left₀ hJ0.le h.le_ms 4
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (J : ℝ) ^ 2 * (J : ℝ) ^ 2 = (J : ℝ) ^ 4 := by ring
    _ ≤ (K * ms T) ^ 4 := h4
    _ = _ := by ring

/-- **Lemma 22.** -/
theorem L22 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → W.E (badCount (T ρ)) / ms (T ρ) ≤ C * dp W J x := by
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨N4, h9⟩ := defect_nine η hη
  obtain ⟨N5, hfam⟩ := E_family_le η hη
  obtain ⟨N6, hmul⟩ := mu_mul_le η hη
  obtain ⟨N7, hexp⟩ := const_le_exp 3
  obtain ⟨N8, hsq⟩ := exp_sq_lt
  refine ⟨6 * (C20 + 1) + 2 * |K| ^ 5 + 2 + 9 * 54 * 3 + 9 + C21 + 1, by positivity,
    max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8)), fun W J T x hS ρ hρ => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hR := hS.rig ρ hρ
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hratio := hR.ratio hS.three_le
  set M := ms (T ρ) with hMdef
  have hsqlt := hsq W.lo (le_trans (by simp) hA.le_lo)
  have hρ3 : ∀ s ∈ T ρ, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hR.mem s hs).1, by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  -- the pointwise bound
  have hpt : W.E (badCount (T ρ)) ≤
      W.E (fun n => (2 * M * ind (3 * n ∈ Es 3) + 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4) +
        ∑ s ∈ T ρ with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1)) +
        ∑ s ∈ T ρ with s ∣ n, ind (n / s ∈ G3)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
    have h1 : badCount (T ρ) n ≤ ∑ s ∈ T ρ with s ∣ n,
        (ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3)) := by
      refine sum_le_sum fun s hs => ?_
      rw [mem_filter] at hs
      have hmem := hρ3 s hs.1
      refine bad_le hn1 ?_
      have h9 : 9 * (n / s) = 9 * n / s := (Nat.mul_div_assoc 9 hs.2).symm
      rw [h9]
      refine defect_nonneg hmem.1 hmem.2.1 (by omega) (hs.2.mul_left 9) fun h => ?_
      have h2 : ((9 * n : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
        rw [← h]; push_cast; rw [sq]
        exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      push_cast at h2
      linarith [hA.lo_pos]
    refine h1.trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have h2 : ∑ s ∈ T ρ with s ∣ n, ind (3 * n ∈ Es 3) = rc (T ρ) n * ind (3 * n ∈ Es 3) := by
      rw [sum_const, nsmul_eq_mul]; rfl
    rw [h2]
    have h3 : rc (T ρ) n * ind (3 * n ∈ Es 3) ≤
        2 * M * ind (3 * n ∈ Es 3) + 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4 := by
      have hr0 := rc_nonneg (T ρ) n
      have hi0 := ind_nonneg (3 * n ∈ Es 3)
      have hi1 := ind_le_one (3 * n ∈ Es 3)
      rcases le_or_gt (rc (T ρ) n) (2 * M) with h | h
      · have : 0 ≤ 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4 := by positivity
        nlinarith
      · set u := rc (T ρ) n - M with hu
        have hu1 : M ≤ u := by linarith
        have h4 : u ≤ 1 / M ^ 3 * u ^ 4 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have : M ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hM.le hu1 3
          nlinarith
        have h5 : 2 / M ^ 3 * u ^ 4 = 2 * (1 / M ^ 3 * u ^ 4) := by ring
        have h6 : rc (T ρ) n * ind (3 * n ∈ Es 3) ≤ rc (T ρ) n := mul_le_of_le_one_right hr0 hi1
        have : 0 ≤ 2 * M * ind (3 * n ∈ Es 3) := by positivity
        linarith
    linarith
  rw [Win.E_add, Win.E_add, Win.E_add, Win.E_const_mul, Win.E_const_mul] at hpt
  have b1 := hmul W (hA.mono (by simp)) 3 (by norm_num)
    (by exact_mod_cast hexp W.lo (le_trans (by simp) hA.le_lo)) (Es 3)
  have b2 := h20 W J T x (hS.mono (by simp)) 3 (by simp)
  have b3 := hR.m4
  have b4 := h9 W (hA.mono (by simp)) (T ρ) hρ3
  have b5 := (h18 W J T x (hS.mono (by simp)) ρ hρ).1
  rw [div_le_iff₀ hM] at b5
  have b6 := (abs_le.mp (hfam W (hA.mono (by simp)) (T ρ)
    (fun s hs => ⟨by have := (hρ3 s hs).2.1; omega, (hρ3 s hs).2.2⟩) (fun z => ind (z ∈ G3))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
  have b7 := (h21 W J T x (hS.mono (by simp))).2.2
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hx0 := hS.x_nonneg
  have hedge := edge_pos hA
  have hJ2 : 1 / (J : ℝ) ^ 2 ≤ dp W J x := by unfold dp; linarith
  have hxd : x + 2 * W.edge ≤ 3 * dp W J x := by
    have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    unfold dp; linarith
  set d := dp W J x with hddef
  -- assemble, dividing by `M`
  rw [div_le_iff₀ hM]
  have t1 : 2 * M * W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 6 * (C20 + 1) * d * M := by
    push_cast at b1
    have : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * (C20 + 1) * d := by nlinarith
    nlinarith
  have t2 : 2 / M ^ 3 * W.E (fun n => (rc (T ρ) n - M) ^ 4) ≤ 2 * |K| ^ 5 * d * M := by
    rw [abs_of_pos hK]
    calc 2 / M ^ 3 * W.E (fun n => (rc (T ρ) n - M) ^ 4) ≤ 2 / M ^ 3 * (K * (J : ℝ) ^ 2) := by
          gcongr
      _ = 2 * K * M * ((J : ℝ) ^ 2 / M ^ 4) := by field_simp
      _ ≤ 2 * K * M * (K ^ 4 * d) := by
          gcongr
          exact hratio.trans (by gcongr)
      _ = _ := by ring
  have t3 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      (9 * 54 * 3 + 9) * d * M := by
    have h1 : 54 * (x + 2 * W.edge) * M ≤ 54 * 3 * d * M := by nlinarith
    have h2 : M * W.edge ≤ M * d := by gcongr
    linarith
  have t4 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n / s ∈ G3)) ≤ (C21 + 1) * d * M := by
    have h1 : M * W.E (fun z => ind (z ∈ G3)) ≤ M * (C21 * d) := by
      have : W.E (fun z => ind (z ∈ G3)) ≤ C21 * d := b7
      gcongr
    have h2 : M * W.edge ≤ M * d := by gcongr
    linarith
  have hdM : 0 ≤ d * M := by positivity
  linarith

/-- **Lemma 23**, the classes `n ≢ 2 mod 3`: `F(n) = F(n-1)` off a small set. -/
theorem L23_aux (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.E (fun n => ind (n % 3 ≠ 2 ∧ F n ≠ F (n - 1))) ≤ C * dp W J x := by
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨C22, hC22, N4, h22⟩ := L22 K η hη
  obtain ⟨N5, hfam⟩ := E_family_le η hη
  obtain ⟨N8, hsq⟩ := exp_sq_lt
  refine ⟨C21 + 1 + 16 * |K| ^ 5 + 2 * (54 * 3) + 2 * (C21 + 1) + 2 * C22, by positivity,
    max (max N1 N3) (max (max N4 N5) (max N8 (4 / η))), fun W J T x hS => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hR := hS.rig 53 (Or.inl rfl)
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hratio := hR.ratio hS.three_le
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  set M := ms (T 53) with hMdef
  have hsqlt := hsq W.lo (le_trans (by simp) hA.le_lo)
  have hρ3 : ∀ s ∈ T 53, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hR.mem s hs).1, by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  have hpt : W.E (fun n => ind (n % 3 ≠ 2 ∧ F n ≠ F (n - 1))) ≤
      W.E (fun n => (ind (n - 1 ∈ G1) + 16 / M ^ 4 * (rc (T 53) n - M) ^ 4) +
        2 / M * ((∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
    have hdef : ∀ s ∈ T 53, s ∣ n → 0 ≤ f (n / s) - f (n - 1) := fun s hs hsn => by
      have hmem := hρ3 s hs
      refine defect_nonneg hmem.1 hmem.2.1 hn1 hsn fun h => ?_
      have h2 : (n : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
        rw [← h]; push_cast; rw [sq]
        exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith
    have hs1 : 0 ≤ ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) := sum_nonneg fun s hs => by
      rw [mem_filter] at hs; exact hdef s hs.1 hs.2
    have hs2 : 0 ≤ ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1) := sum_nonneg fun s _ => ind_nonneg _
    have hs3 : 0 ≤ badCount (T 53) n := sum_nonneg fun s _ => ind_nonneg _
    have hq : 0 ≤ 16 / M ^ 4 * (rc (T 53) n - M) ^ 4 := by positivity
    have hrest : 0 ≤ 2 / M * ((∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n) := by positivity
    by_cases hP : n % 3 ≠ 2 ∧ F n ≠ F (n - 1)
    swap
    · rw [ind_false hP]; linarith [ind_nonneg (n - 1 ∈ G1)]
    rw [ind_true hP]
    by_cases hg : n - 1 ∈ G1
    · rw [ind_true hg]; linarith
    rcases lt_or_ge (rc (T 53) n) (M / 2) with hr | hr
    · have h1 : (M / 2) ^ 4 ≤ (rc (T 53) n - M) ^ 4 := by
        have : (rc (T 53) n - M) ^ 4 = (M - rc (T 53) n) ^ 4 := by ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : 1 ≤ 16 / M ^ 4 * (rc (T 53) n - M) ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith [ind_nonneg (n - 1 ∈ G1)]
    · -- every divisor is bad
      have hn2 : 2 ≤ n := by
        have := hA.three_le
        have : (3 : ℝ) < n := by linarith
        exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
      have hnU : n - 1 ∈ U := ⟨by omega, by omega⟩
      have hFn : F (n - 1) = f (n - 1) := by
        by_contra h; exact hg ⟨hnU, h⟩
      have h1 : rc (T 53) n ≤ (∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n := by
        rw [rc_eq_sum']
        unfold badCount
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun s hs => ?_
        rw [mem_filter] at hs
        obtain ⟨hsT, hsn⟩ := hs
        have hd := hdef s hsT hsn
        by_cases c1 : n / s ∈ G1
        · rw [ind_true c1]; linarith [ind_nonneg (F n ≠ F (n / s))]
        by_cases c2 : F n ≠ F (n / s)
        · rw [ind_true c2]; linarith [ind_nonneg (n / s ∈ G1)]
        rw [ind_false c1, ind_false c2]
        rw [not_not] at c2
        obtain ⟨y, rfl⟩ := hsn
        have hsm3 := (hρ3 s hsT).2.1
        have hs0 : 0 < s := by omega
        have hy1 : 1 ≤ y := Nat.pos_of_mul_pos_left (show 0 < s * y by omega)
        rw [Nat.mul_div_cancel_left y hs0] at *
        have hyU : y ∈ U := (mem_U_iff_of_mod hsm3 hy1).mp hnU
        have hFy : F y = f y := by by_contra h; exact c1 ⟨hyU, h⟩
        have hne : f y ≠ f (s * y - 1) := fun h => hP.2 (by rw [c2, hFy, h, ← hFn])
        rcases f_eq_zero_or_one y with h | h <;> rcases f_eq_zero_or_one (s * y - 1) with h' | h' <;>
          rw [h, h'] at hne hd ⊢ <;> first | exact absurd rfl hne | linarith
      have h2 : 1 ≤ 2 / M * rc (T 53) n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM]; linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / M by positivity)
      linarith [ind_nonneg (n - 1 ∈ G1)]
  rw [Win.E_add, Win.E_add, Win.E_const_mul, Win.E_const_mul, Win.E_add, Win.E_add] at hpt
  have b1 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (n - 1 ∈ G1)) 1 fun n => by
    rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
  simp only [Nat.add_sub_cancel] at b1
  have b1' : W.E (fun n => ind (n ∈ G1)) = W.mu G1 := rfl
  rw [b1'] at b1
  have b2 := h21 W J T x (hS.mono (by simp))
  have b3 := hR.m4
  have b5 := (h18 W J T x (hS.mono (by simp)) 53 (Or.inl rfl)).1
  rw [div_le_iff₀ hM] at b5
  have b6 := (abs_le.mp (hfam W (hA.mono (by simp)) (T 53)
    (fun s hs => ⟨by have := (hρ3 s hs).2.1; omega, (hρ3 s hs).2.2⟩) (fun z => ind (z ∈ G1))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
  have b6' : W.E (fun z => ind (z ∈ G1)) = W.mu G1 := rfl
  rw [b6'] at b6
  have b7 := h22 W J T x (hS.mono (by simp)) 53 (Or.inl rfl)
  rw [div_le_iff₀ hM] at b7
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hx0 := hS.x_nonneg
  have hedge := edge_pos hA
  have hJ2 : 1 / (J : ℝ) ^ 2 ≤ dp W J x := by unfold dp; linarith
  have hxd : x + 2 * W.edge ≤ 3 * dp W J x := by
    have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    unfold dp; linarith
  set d := dp W J x with hddef
  have t1 : W.E (fun n => ind (n - 1 ∈ G1)) ≤ (C21 + 1) * d := by
    push_cast at b1
    linarith [b2.1]
  have t2 : 16 / M ^ 4 * W.E (fun n => (rc (T 53) n - M) ^ 4) ≤ 16 * |K| ^ 5 * d := by
    rw [abs_of_pos hK]
    calc 16 / M ^ 4 * W.E (fun n => (rc (T 53) n - M) ^ 4) ≤ 16 / M ^ 4 * (K * (J : ℝ) ^ 2) := by
          gcongr
      _ = 16 * K * ((J : ℝ) ^ 2 / M ^ 4) := by field_simp
      _ ≤ 16 * K * (K ^ 4 * d) := by
          gcongr
          exact hratio.trans (by gcongr)
      _ = _ := by ring
  have t3 : (W.E (fun n => ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1))) +
      W.E (fun n => ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1))) + W.E (badCount (T 53)) ≤
      (54 * 3 + (C21 + 1) + C22) * d * M := by
    have h1 : 54 * (x + 2 * W.edge) * M ≤ 54 * 3 * d * M := by nlinarith
    have h2 : M * W.edge ≤ M * d := by gcongr
    have h3 : M * W.mu G1 ≤ M * (C21 * d) := by gcongr; exact b2.1
    linarith
  have t4 : 2 / M * ((W.E (fun n => ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1))) +
      W.E (fun n => ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1))) + W.E (badCount (T 53))) ≤
      2 * (54 * 3 + (C21 + 1) + C22) * d := by
    calc _ ≤ 2 / M * ((54 * 3 + (C21 + 1) + C22) * d * M) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **Lemma 23.** -/
theorem L23 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.D 1 ≤ C * dp W J x := by
  obtain ⟨Ca, hCa, N1, haux⟩ := L23_aux K η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨N4, hmul⟩ := E_mul_le η hη
  obtain ⟨N5, hexp⟩ := const_le_exp 2
  refine ⟨Ca + 2 * (Ca + C21 + 3) + C21 * 3 + C20 + 5, by positivity,
    max (max N1 N2) (max (max N3 N4) (max N5 (4 / η))), fun W J T x hS => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have ha := haux W J T x (hS.mono (by simp))
  have hG := h21 W J T x (hS.mono (by simp))
  have hE2 := h20 W J T x (hS.mono (by simp)) 2 (by simp)
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  -- `D(1)` versus the set `F n ≠ F (n - 1)`
  set P : ℕ → Prop := fun n => F n ≠ F (n - 1) with hP
  set Q : ℕ → Prop := fun n => n % 3 ≠ 2 ∧ F n ≠ F (n - 1) with hQ
  have e1 : W.D 1 ≤ W.E (fun n => ind (P n)) + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (P n)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E (fun n => ind (P (n + 1))) = W.D 1 := rfl
    beta_reduce at this
    rw [h2] at this
    push_cast at this
    linarith
  have e2 : W.E (fun n => ind (P n)) ≤ W.E (fun n => ((((ind (Q n) + ind (n - 1 ∈ G2)) +
      ind (Q (2 * n - 1))) + ind (2 * n - 1 ∈ G1)) + ind (n ∈ Es 2)) + ind (n ∈ G1)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    by_contra hcon
    rw [not_le] at hcon
    have i1 := ind_nonneg (Q n)
    have i2 := ind_nonneg (n - 1 ∈ G2)
    have i3 := ind_nonneg (Q (2 * n - 1))
    have i4 := ind_nonneg (2 * n - 1 ∈ G1)
    have i5 := ind_nonneg (n ∈ Es 2)
    have i6 := ind_nonneg (n ∈ G1)
    have hp1 := ind_le_one (P n)
    have hPn : P n := by
      rcases em (P n) with h | h
      · exact h
      · rw [ind_false h] at hcon; linarith
    have nt : ∀ p : Prop, ind p < 1 → ¬ p := fun p h hp => by rw [ind_true hp] at h; linarith
    have k1 := nt _ (show ind (Q n) < 1 by linarith)
    have k2 := nt _ (show ind (n - 1 ∈ G2) < 1 by linarith)
    have k3 := nt _ (show ind (Q (2 * n - 1)) < 1 by linarith)
    have k4 := nt _ (show ind (2 * n - 1 ∈ G1) < 1 by linarith)
    have k5 := nt _ (show ind (n ∈ Es 2) < 1 by linarith)
    have k6 := nt _ (show ind (n ∈ G1) < 1 by linarith)
    have hn3 : n % 3 = 2 := by
      by_contra h; exact k1 ⟨h, hPn⟩
    have hnU : n ∈ U := ⟨hn1, by omega⟩
    have hmU : 2 * n - 1 ∈ U := ⟨by omega, by omega⟩
    have f1 : F (2 * (n - 1)) = F (n - 1) := by by_contra h; exact k2 h
    have f2 : F (2 * n - 1) = F (2 * n - 1 - 1) := by by_contra h; exact k3 ⟨by omega, h⟩
    have f3 : F (2 * n - 1) = f (2 * n - 1) := by by_contra h; exact k4 ⟨hmU, h⟩
    have f4 : f n = f (2 * n - 1) := by by_contra h; exact k5 ⟨hnU, h⟩
    have f5 : F n = f n := by by_contra h; exact k6 ⟨hnU, h⟩
    refine hPn ?_
    rw [f5, f4, ← f3, f2, ← f1, show 2 * n - 1 - 1 = 2 * (n - 1) by omega]
  rw [Win.E_add, Win.E_add, Win.E_add, Win.E_add, Win.E_add] at e2
  -- the two dilated terms
  have dil : ∀ R : ℕ → Prop, W.E (fun n => ind (R (2 * n - 1))) ≤ 2 * (W.E (fun n => ind (R n)) + 2 * W.edge) := by
    intro R
    have h1 := hmul W (hA.mono (by simp)) 2 (by norm_num)
      (by exact_mod_cast hexp W.lo (le_trans (by simp) hA.le_lo)) (fun n => ind (R (n - 1)))
      (fun _ => ind_nonneg _) fun _ => ind_le_one _
    have h2 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (R (n - 1))) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at h2
    push_cast at h1 h2
    linarith
  have d1 := dil Q
  have d2 := dil fun n => n ∈ G1
  have s1 : W.E (fun n => ind (n - 1 ∈ G2)) ≤ W.mu G2 + W.edge := by
    have h2 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (n - 1 ∈ G2)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at h2
    have h3 : W.E (fun n => ind (n ∈ G2)) = W.mu G2 := rfl
    rw [h3] at h2
    push_cast at h2
    linarith
  have m1 : W.E (fun n => ind (n ∈ G1)) = W.mu G1 := rfl
  have m2 : W.E (fun n => ind (n ∈ Es 2)) = W.mu (Es 2) := rfl
  have m3 : W.E (fun n => ind (Q n)) ≤ Ca * dp W J x := ha
  rw [m1] at d2 e2
  rw [m2] at e2
  have hCd : 0 ≤ C21 * dp W J x := by positivity
  linarith [hG.1, hG.2.1]

/-- Shifts by `2h`, `h ≤ lo^0.01`, cost at most `edge`. -/
theorem shift_le_edge (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ,
    (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) → 2 * h * (4 / (W.lo * W.len)) ≤ W.edge := by
  have ev := (tendsto_rpow_atTop (show (0 : ℝ) < 0.98 by norm_num)).eventually_ge_atTop (800 / η)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N0, fun W hW h hle => ?_⟩
  have h1 := hN0 W.lo hW.le_lo
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hL := hW.len_pos hη
  have hlen := hW.le_len
  have hlog : Real.log W.lo ≤ 100 * W.lo ^ (0.01 : ℝ) := by
    have := Real.log_le_rpow_div hlo.le (show (0 : ℝ) < 0.01 by norm_num)
    have e : W.lo ^ (0.01 : ℝ) / 0.01 = 100 * W.lo ^ (0.01 : ℝ) := by norm_num; ring
    linarith
  have hedge : 1 / Real.log W.lo ≤ W.edge := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)
  refine le_trans ?_ hedge
  have e98 : W.lo = W.lo ^ (0.98 : ℝ) * (W.lo ^ (0.01 : ℝ) * W.lo ^ (0.01 : ℝ)) := by
    rw [← Real.rpow_add hlo, ← Real.rpow_add hlo]; norm_num
  set u := W.lo ^ (0.01 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hlo _
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  have h2 : 800 ≤ W.lo ^ (0.98 : ℝ) * η := by rwa [div_le_iff₀ hη] at h1
  have h3 : 800 * (u * u) ≤ W.lo * η := by
    calc 800 * (u * u) ≤ W.lo ^ (0.98 : ℝ) * η * (u * u) := by gcongr
      _ = W.lo ^ (0.98 : ℝ) * (u * u) * η := by ring
      _ = W.lo * η := by rw [← e98]
  have h4 : W.lo * η ≤ W.lo * W.len := by
    gcongr
    nlinarith
  calc 2 * (h : ℝ) * 4 * Real.log W.lo ≤ 2 * u * 4 * (100 * u) := by gcongr
    _ = 800 * (u * u) := by ring
    _ ≤ _ := h3.trans h4

/-- **Lemma 24**, doubling step. -/
theorem L24_double (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) → W.D (2 * h) ≤ W.D h + C * dp W J x := by
  obtain ⟨C23, hC23, N1, h23⟩ := L23 K η hη
  obtain ⟨C21, hC21, N2, h21⟩ := L21 K η hη
  obtain ⟨N3, hdiv⟩ := E_div_le η hη
  obtain ⟨N4, hexp⟩ := const_le_exp 2
  obtain ⟨N5, hshift⟩ := shift_le_edge η hη
  refine ⟨2 * C21 + 2 * C23 + 20, by positivity,
    max (max (max N1 N2) (max N3 N4)) (max N5 (4 / η)), fun W J T x hS h hh hle => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hedge := edge_pos hA
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have hshh := hshift W (hA.mono (by simp)) h hle
  have hD1 := h23 W J T x (hS.mono (by simp))
  have hG2 := (h21 W J T x (hS.mono (by simp))).2.1
  have hed := hS.edge_le_dp
  have hd := hS.dp_pos
  set K1 : ℕ → ℝ := fun m => ind (m ∈ G2) with hK1
  set K2' : ℕ → ℝ := fun m => ind (m + h ∈ G2) with hK2
  set K3 : ℕ → ℝ := fun m => ind (F (m + h) ≠ F m) with hK3
  set ev : (ℕ → ℝ) → ℕ → ℝ := fun G n => if 2 ∣ n then G (n / 2) else 0 with hev
  -- dilation by 2 for each piece
  have dil : ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) → W.E (ev G) ≤ (W.E G + W.edge) / 2 := by
    intro G h0 h1
    have e1 := L17_dilate W hA.lo_pos.le hA.lo_lt.le (s := 2) (by norm_num) G
    have e2 := (abs_le.mp (hdiv W (hA.mono (by simp)) 2 (by norm_num)
      (hexp W.lo (le_trans (by simp) hA.le_lo)) G h0 h1)).2
    have e3 : W.E (ev G) = (W.div 2).E G / 2 := by
      unfold Win.E
      rw [Win.len_div (by norm_num)]
      simp only [hev]
      rw [e1]
      push_cast
      ring
    rw [e3]; linarith
  -- pointwise
  set Kall : ℕ → ℝ := fun n => (ev K1 n + ev K2' n) + ev K3 n with hKall
  have hKall0 : ∀ n, 0 ≤ Kall n := fun n => by
    simp only [hKall, hev, hK1, hK2, hK3]
    split_ifs
    · have := ind_nonneg (n / 2 ∈ G2)
      have := ind_nonneg (n / 2 + h ∈ G2)
      have := ind_nonneg (F (n / 2 + h) ≠ F (n / 2))
      linarith
    · norm_num
  have hKall3 : ∀ n, Kall n ≤ 3 := fun n => by
    simp only [hKall, hev, hK1, hK2, hK3]
    split_ifs
    · have := ind_le_one (n / 2 ∈ G2)
      have := ind_le_one (n / 2 + h ∈ G2)
      have := ind_le_one (F (n / 2 + h) ≠ F (n / 2))
      linarith
    · norm_num
  have heven : ∀ n, 2 ∣ n → ind (F (n + 2 * h) ≠ F n) ≤ Kall n := by
    rintro n ⟨m, rfl⟩
    simp only [hKall, hev, hK1, hK2, hK3, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left m (show 0 < 2 by norm_num)]
    by_cases c1 : m ∈ G2
    · rw [ind_true c1]
      linarith [ind_le_one (F (2 * m + 2 * h) ≠ F (2 * m)), ind_nonneg (m + h ∈ G2),
        ind_nonneg (F (m + h) ≠ F m)]
    by_cases c2 : m + h ∈ G2
    · rw [ind_true c2]
      linarith [ind_le_one (F (2 * m + 2 * h) ≠ F (2 * m)), ind_nonneg (m ∈ G2),
        ind_nonneg (F (m + h) ≠ F m)]
    have e1 : F (2 * m) = F m := by by_contra h; exact c1 h
    have e2 : F (2 * (m + h)) = F (m + h) := by by_contra h; exact c2 h
    rw [show 2 * m + 2 * h = 2 * (m + h) by ring, e1, e2]
    linarith [ind_nonneg (m ∈ G2), ind_nonneg (m + h ∈ G2)]
  set P : ℕ → ℝ := fun n => ind (F (n + 1) ≠ F n) with hP
  have hpt : W.D (2 * h) ≤ W.E (fun n => ((Kall n + Kall (n - 1)) + ind (F n ≠ F (n - 1))) +
      P (n + (2 * h - 1))) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have p0 := hKall0 n
    have p1 := hKall0 (n - 1)
    have p2 := ind_nonneg (F n ≠ F (n - 1))
    have p3 : 0 ≤ P (n + (2 * h - 1)) := ind_nonneg _
    by_cases h2 : 2 ∣ n
    · linarith [heven n h2]
    · have h2' : 2 ∣ n - 1 := by omega
      by_cases c1 : F n ≠ F (n - 1)
      · rw [ind_true c1]; linarith [ind_le_one (F (n + 2 * h) ≠ F n)]
      by_cases c2 : F (n + (2 * h - 1) + 1) ≠ F (n + (2 * h - 1))
      · have : P (n + (2 * h - 1)) = 1 := ind_true c2
        rw [this]; linarith [ind_le_one (F (n + 2 * h) ≠ F n)]
      rw [not_not] at c1 c2
      have e1 : n + (2 * h - 1) + 1 = n + 2 * h := by omega
      have e2 : n + (2 * h - 1) = n - 1 + 2 * h := by omega
      rw [e1, e2] at c2
      have e3 : ind (F (n + 2 * h) ≠ F n) = ind (F (n - 1 + 2 * h) ≠ F (n - 1)) := by rw [c2, c1]
      rw [e3]
      linarith [heven (n - 1) h2']
  rw [Win.E_add, Win.E_add, Win.E_add] at hpt
  -- shifts
  have s1 : W.E (fun n => Kall (n - 1)) ≤ W.E Kall + 3 * W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => Kall (n - 1)) 3 fun n => by
      rw [abs_of_nonneg (hKall0 _)]; exact hKall3 _)).1
    simp only [Nat.add_sub_cancel] at this
    push_cast at this
    linarith
  have s2 : W.E (fun n => ind (F n ≠ F (n - 1))) ≤ W.D 1 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (F n ≠ F (n - 1))) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at this
    have h2 : W.E (fun n => ind (F (n + 1) ≠ F n)) = W.D 1 := rfl
    rw [h2] at this
    push_cast at this
    linarith
  have hfrac : 0 ≤ 4 / (W.lo * W.len) := by have := hA.lo_pos; positivity
  have s3 : W.E (fun n => P (n + (2 * h - 1))) ≤ W.D 1 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA (2 * h - 1) P 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E P = W.D 1 := rfl
    rw [h2] at this
    have h3 : ((2 * h - 1 : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast Nat.sub_le _ _
    have h4 : ((2 * h - 1 : ℕ) : ℝ) * 1 * (4 / (W.lo * W.len)) ≤ 2 * h * (4 / (W.lo * W.len)) := by
      rw [mul_one]; gcongr
    linarith
  have s4 : W.E (fun n => ind (n + h ∈ G2)) ≤ W.mu G2 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA h (fun n => ind (n ∈ G2)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E (fun n => ind (n ∈ G2)) = W.mu G2 := rfl
    rw [h2] at this
    have h4 : (h : ℝ) * 1 * (4 / (W.lo * W.len)) ≤ 2 * h * (4 / (W.lo * W.len)) := by
      rw [mul_one]
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      gcongr
      linarith
    linarith
  have hE : W.E Kall = W.E (ev K1) + W.E (ev K2') + W.E (ev K3) := by
    simp only [hKall]; rw [Win.E_add, Win.E_add]
  have d1 := dil K1 (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have d2 := dil K2' (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have d3 := dil K3 (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have r1 : W.E K1 = W.mu G2 := rfl
  have r3 : W.E K3 = W.D h := rfl
  have r2 : W.E K2' ≤ W.mu G2 + W.edge := s4
  have r4 : W.E (fun n => Kall n) = W.E Kall := rfl
  rw [r1] at d1
  rw [r3] at d3
  rw [r4] at hpt
  linarith

end E424
