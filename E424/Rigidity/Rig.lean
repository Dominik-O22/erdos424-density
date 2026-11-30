import E424.Rigidity.L25Aux

/-!
# Section 5: existence of the block families
-/

set_option linter.style.header false
set_option linter.style.existsImplication false
open Finset Filter

namespace E424

/-- The scales: for `t = log log lo` large, `J = ⌊t/20⌋` blocks fit below `exp √(log lo) = exp(e^{t/2})`. -/
theorem scales_fit : ∃ t0 : ℝ, ∀ t ≥ t0, t ^ 3 * 200 ^ ⌊t / 20⌋₊ ≤ Real.exp (t / 2) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1 / 10) (by norm_num)
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds one_pos))
  refine ⟨max t0 1, fun t ht => ?_⟩
  have h1 := ht0 t ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have e0 : (200 : ℝ) ≤ Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (200 : ℝ) ≤ 2 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := by gcongr
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have e1 : (200 : ℝ) ^ ⌊t / 20⌋₊ ≤ Real.exp (2 * t / 5) := by
    calc (200 : ℝ) ^ ⌊t / 20⌋₊ ≤ Real.exp 8 ^ ⌊t / 20⌋₊ := by gcongr
      _ = Real.exp (⌊t / 20⌋₊ * 8) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have := Nat.floor_le (show 0 ≤ t / 20 by positivity)
        linarith
  have e2 : t ^ 3 ≤ Real.exp (t / 10) := by
    have : t ^ 3 = t ^ 3 * Real.exp (-(1 / 10) * t) * Real.exp (t / 10) := by
      rw [mul_assoc, ← Real.exp_add, show -(1 / 10) * t + t / 10 = 0 by ring, Real.exp_zero, mul_one]
    rw [this]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1.le
  calc t ^ 3 * 200 ^ ⌊t / 20⌋₊ ≤ Real.exp (t / 10) * Real.exp (2 * t / 5) := by gcongr
    _ = Real.exp (t / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Mass of a union of blocks. -/
theorem ms_blocks {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ} (hz : ∀ j, 1 ≤ z j)
    (hS : ∀ j < J, IsFam (z j) (S j)) (hzz : ∀ j, z j ^ 200 = z (j + 1)) :
    ms ((range J).biUnion S) = ∑ j ∈ range J, ms (S j) := by
  have hmono : Monotone z := monotone_nat_of_le_succ fun j => by
    rw [← hzz]; exact le_self_pow₀ (hz j) (by norm_num)
  have key : ∀ i j, i < j → i < J → j < J → Disjoint (S i) (S j) := by
    intro i j hij hi hj
    refine disjoint_left.mpr fun s hs hs' => ?_
    have h1 := (hS i hi s hs).2.1
    have h2 := (hS j hj s hs').1
    rw [hzz] at h1
    have h3 : z (i + 1) ≤ z j := hmono hij
    linarith
  unfold ms
  rw [sum_biUnion]
  intro i hi j hj hij
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hi hj
  · exact (key j i h hj hi).symm

set_option maxHeartbeats 1000000 in
/-- Existence of the block families (from L11, L15, L16, L12; `z_1 = exp((log log lo)^3)`,
`z_{j+1} = z_j^200`). `K` is absolute. -/
theorem exists_rig : ∃ K ≥ (1 : ℝ), ∀ η : ℝ, 0 < η → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∃ (J : ℕ) (T : ℕ → Finset ℕ), 3 ≤ J ∧ (J : ℝ) ≤ K * Real.log (Real.log W.lo) ∧
      Real.log (Real.log W.lo) ≤ K * J ∧
      ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ) := by
  obtain ⟨cS, hcS, z0, h11⟩ := L11
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C15, hC15, h15⟩ := L15
  obtain ⟨C16, hC16, h16⟩ := L16
  obtain ⟨t0, hfit⟩ := scales_fit
  set K : ℝ := 40 + 1 / cS + Cm + C15 + (C16 + 1) with hKdef
  have hcS' : 0 < 1 / cS := by positivity
  refine ⟨K, by linarith, fun η hη => ?_⟩
  obtain ⟨N1, h1⟩ := tiny_le η hη 4 0
  have hll : Tendsto (fun lo : ℝ => Real.log (Real.log lo)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨N2, h2⟩ := eventually_atTop.mp (hll.eventually_ge_atTop (max (max t0 60) (|z0| + 3)))
  refine ⟨max N1 N2, fun W hW => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hq := h1 W (hW.mono (le_max_left _ _))
  have ht := h2 W.lo ((le_max_right _ _).trans hW.le_lo)
  set l := Real.log W.lo with hldef
  set t := Real.log l with htdef
  have ht0 : t0 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht60 : 60 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htz : |z0| + 3 ≤ t := (le_max_right _ _).trans ht
  set J := ⌊t / 20⌋₊ with hJ
  have hJle : (J : ℝ) ≤ t / 20 := Nat.floor_le (by positivity)
  have hJge : t / 20 < J + 1 := Nat.lt_floor_add_one _
  have hJ3 : 3 ≤ J := Nat.le_floor (by push_cast; linarith)
  have hJ0 : (0 : ℝ) < J := by positivity
  have hfitt := hfit t ht0
  have hsqrt : Real.exp (t / 2) = Real.sqrt l := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), ← htdef]; congr 1; ring
  set z : ℕ → ℝ := fun j => Real.exp (t ^ 3 * 200 ^ j) with hz
  have hzz : ∀ j, z j ^ 200 = z (j + 1) := fun j => by
    simp only [hz]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hzt : ∀ j, t ≤ z j := fun j => by
    have e1 : t ≤ t ^ 3 * 200 ^ j := by
      have : t ≤ t ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have h3 : (1 : ℝ) ≤ 200 ^ j := one_le_pow₀ (by norm_num)
      have : t ^ 3 * 1 ≤ t ^ 3 * 200 ^ j := by gcongr
      linarith
    have := Real.add_one_le_exp (t ^ 3 * 200 ^ j)
    simp only [hz]; linarith
  have hz1 : ∀ j, 1 ≤ z j := fun j => by linarith [hzt j]
  have hex : ∀ ρ j : ℕ, ∃ S : Finset ℕ, (ρ = 53 ∨ ρ = 23) → BlockFam cS (z j) ρ S := fun ρ j => by
    by_cases hρ : ρ = 53 ∨ ρ = 23
    · obtain ⟨S, hS⟩ := h11 (z j) (by linarith [hzt j, le_abs_self z0]) ρ hρ
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hρ⟩
  choose S hS using hex
  refine ⟨J, fun ρ => (range J).biUnion (S ρ), hJ3, ?_, ?_, fun ρ hρ => ?_⟩
  · have : 1 * t ≤ K * t := by gcongr; linarith
    linarith
  · have h40 : t ≤ 40 * J := by linarith
    have : 40 * (J : ℝ) ≤ K * J := by gcongr; linarith
    linarith
  have hfam : ∀ j, IsFam (z j) (S ρ j) := fun j => (hS ρ j hρ).fam
  set T := (range J).biUnion (S ρ) with hT
  have hmsT : ms T = ∑ j ∈ range J, ms (S ρ j) := ms_blocks hz1 (fun j _ => hfam j) hzz
  have hblocks : IsBlocks J T := ⟨z, S ρ, fun j _ => ⟨by linarith [hzt j], hfam j⟩,
    fun j _ => (hzz j).le, hT⟩
  have hmem : ∀ s ∈ T, s ∈ A ∧ s % 54 = ρ ∧ (s : ℝ) ≤ Real.exp (Real.sqrt l) := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := mem_biUnion.mp hs
    have hj := mem_range.mp hj
    obtain ⟨a1, a2, -⟩ := (hS ρ j hρ).mem s hsj
    refine ⟨a1, a2, (hfam j s hsj).2.1.trans ?_⟩
    rw [hzz]; simp only [hz]
    rw [Real.exp_le_exp, ← hsqrt]
    refine le_trans ?_ hfitt
    have : (200 : ℝ) ^ (j + 1) ≤ 200 ^ J := pow_le_pow_right₀ (by norm_num) hj
    gcongr
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  have hcard : (T.card : ℝ) ≤ E := card_le_of_le (by positivity) fun s hs =>
    ⟨by have := (hmem s hs).2.1; omega, (hmem s hs).2.2⟩
  have hlow1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hq1 : W.lo ^ (-(0.01 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlow1 (by norm_num)
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq' : 16 * E ^ 4 / (W.lo * W.len) ≤ q := by
    refine le_trans (le_of_eq ?_) hq
    ring
  have hlohi := hW.lo_lt.le
  refine ⟨hmem, ?_, ?_, ?_, fun H hH => ?_⟩
  · have h3 : (J : ℝ) * cS ≤ ms T := by
      rw [hmsT, ← nsmul_eq_mul, ← card_range J, ← sum_const, card_range]
      exact sum_le_sum fun j _ => (hS ρ j hρ).mass
    calc (J : ℝ) = 1 / cS * (J * cS) := by field_simp
      _ ≤ 1 / cS * ms T := by gcongr
      _ ≤ K * ms T := by
        have := ms_nonneg T
        gcongr; linarith
  · have h3 : ms T ≤ J * Cm := by
      rw [hmsT, ← nsmul_eq_mul, ← card_range J, ← sum_const, card_range]
      exact sum_le_sum fun j _ => hmass (z j) (by linarith [hzt j]) _ (hfam j)
    have : Cm * (J : ℝ) ≤ K * J := by gcongr; linarith
    linarith
  · have h3 := h16 J T hblocks W hlow1 hlohi
    have e1 : W.E (fun n => (rc T n - ms T) ^ 4) ≤
        C16 * (J : ℝ) ^ 2 + 16 * (T.card : ℝ) ^ 4 / (W.lo * W.len) := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine h3.trans (le_of_eq ?_)
      field_simp
    have e2 : 16 * (T.card : ℝ) ^ 4 / (W.lo * W.len) ≤ 16 * E ^ 4 / (W.lo * W.len) := by gcongr
    have e3 : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
    have e4 : (C16 + 1) * (J : ℝ) ^ 2 ≤ K * (J : ℝ) ^ 2 := by gcongr; linarith
    linarith
  · have h3 := h15 J T hblocks W hlow1 hlohi H hH 54 (Or.inr rfl)
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have e1 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤
        C15 * J / H + 4 * (T.card : ℝ) ^ 2 / (W.lo * W.len) := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine h3.trans (le_of_eq ?_)
      field_simp
    have e2 : 4 * (T.card : ℝ) ^ 2 / (W.lo * W.len) ≤ 16 * E ^ 4 / (W.lo * W.len) := by
      have : (T.card : ℝ) ^ 2 ≤ E ^ 4 := by
        calc (T.card : ℝ) ^ 2 ≤ E ^ 2 := by gcongr
          _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
      gcongr; norm_num
    have e3 : C15 * J / H ≤ K * J / H := by gcongr; linarith
    linarith

end E424
