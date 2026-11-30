import E424.NaturalDensity

/-!
# The theorem: `generatedSet` has natural density 2/3

Proved from Proposition L, Lemmas 11, 42, 43.
-/

set_option linter.style.header false
open Finset Filter

namespace E424

/-- `#(B ∩ (X, 2X]) ≤ ε X` for large `X`. -/
theorem bcount_small (ε : ℝ) (hε : 0 < ε) : ∃ X0 ≥ (1 : ℝ), ∀ X ≥ X0, bcount X ≤ ε * X := by
  obtain ⟨cS, hcS, z0, h11⟩ := L11
  obtain ⟨C42, hC42, h42⟩ := L42
  obtain ⟨C43, hC43, h43⟩ := L43
  -- choose `J`
  obtain ⟨j, hj⟩ := exists_nat_ge (3 * C42 / (cS * ε))
  set J := (j + 1) ^ 2 with hJ
  have hsJ : Real.sqrt (J : ℝ) = j + 1 := by
    rw [hJ]; push_cast; exact Real.sqrt_sq (by positivity)
  have hJ0 : (0 : ℝ) < J := by rw [hJ]; positivity
  have hj' : 3 * C42 ≤ cS * ε * (j + 1) := by
    rw [div_le_iff₀ (by positivity)] at hj; nlinarith [mul_pos hcS hε]
  have hJC : C42 * Real.sqrt J ≤ cS * J * (ε / 3) := by
    have : (J : ℝ) = (j + 1) * (j + 1) := by rw [hJ]; push_cast; ring
    rw [hsJ, this]
    have : 0 < (j : ℝ) + 1 := by positivity
    nlinarith
  -- scales `z_i = X^{e_i}`
  set e : ℕ → ℝ := fun i => 200 ^ i / (10 * 200 ^ J) with he
  have he0 : ∀ i, 0 < e i := fun i => by simp only [he]; positivity
  have hes : ∀ i, e i * 200 = e (i + 1) := fun i => by simp only [he, pow_succ]; ring
  have he1 : ∀ i, i < J → e i * 200 ≤ 0.1 := fun i hi => by
    rw [hes]
    simp only [he]
    rw [div_le_iff₀ (by positivity)]
    have : (200 : ℝ) ^ (i + 1) ≤ 200 ^ J := pow_le_pow_right₀ (by norm_num) hi
    linarith
  set η := 199 * e 0 with hη
  have hη0 : 0 < η := by have := he0 0; positivity
  have hemono : ∀ i, e 0 ≤ e i := fun i => by
    simp only [he]
    gcongr
    · norm_num
    · exact Nat.zero_le i
  set ε1 := cS * ε / (3 * (200 * C43)) with hε1
  have hε10 : 0 < ε1 := by positivity
  obtain ⟨N, hN⟩ := PropL η hη0 ε1 hε10
  have ev : ∀ᶠ X : ℝ in atTop, max 4 z0 ≤ X ^ e 0 ∧ max 3 N ≤ X ^ (0.9 : ℝ) ∧ max 2 (3 / ε) ≤ X :=
    ((tendsto_rpow_atTop (he0 0)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and (eventually_ge_atTop _))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp ev
  refine ⟨max 1 X0, le_max_left _ _, fun X hX => ?_⟩
  obtain ⟨hz, h9, hX2'⟩ := hX0 X ((le_max_right _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX2'
  have hXε : 3 / ε ≤ X := (le_max_right _ _).trans hX2'
  have hX1 : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set z : ℕ → ℝ := fun i => X ^ e i with hzdef
  have hz4 : ∀ i, max 4 z0 ≤ z i := fun i =>
    hz.trans (Real.rpow_le_rpow_of_exponent_le hX1 (hemono i))
  have hzpos : ∀ i, 0 < z i := fun i => Real.rpow_pos_of_pos hXp _
  have hz200 : ∀ i, z i ^ 200 = z (i + 1) := fun i => by
    simp only [hzdef]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le, ← hes]; norm_num
  have hz200' : ∀ i, i < J → z i ^ 200 ≤ X ^ (0.1 : ℝ) := fun i hi => by
    rw [hz200]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [← hes]; exact he1 i hi
  choose S hS using fun i => h11 (z i) ((le_max_right _ _).trans (hz4 i)) 53 (Or.inl rfl)
  set T := (range J).biUnion S with hT
  have hblocks : IsBlocks J T :=
    ⟨z, S, fun i _ => ⟨by linarith [(le_max_left _ _).trans (hz4 i)], (hS i).fam⟩,
      fun i _ => (hz200 i).le, rfl⟩
  have hzmono : ∀ i k, i ≤ k → z i ≤ z k := fun i k hik => by
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    simp only [he]
    gcongr
    norm_num
  have hdisj : ∀ i ∈ range J, ∀ k ∈ range J, i ≠ k → Disjoint (S i) (S k) := by
    have key : ∀ i k, i < k → Disjoint (S i) (S k) := fun i k hik => by
      refine disjoint_left.mpr fun s hs hs' => ?_
      have h1 := ((hS i).fam s hs).2.1
      have h2 := ((hS k).fam s hs').1
      rw [hz200] at h1
      have := hzmono (i + 1) k hik
      linarith
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact key i k h
    · exact (key k i h).symm
  have hmsT : cS * J ≤ ms T := by
    have : ms T = ∑ i ∈ range J, ms (S i) := by unfold ms; rw [hT, sum_biUnion hdisj]
    rw [this]
    calc cS * J = ∑ i ∈ range J, cS := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => (hS i).mass
  have hmsT0 : 0 < ms T := lt_of_lt_of_le (by positivity) hmsT
  have hmem : ∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ X ^ (0.1 : ℝ) := by
    intro s hs
    obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hs
    have h1 := (hS i).mem s hs
    exact ⟨h1.1, by omega, (((hS i).fam s hs).2.1).trans (hz200' i (mem_range.mp hi))⟩
  have main := h42 J T hblocks X hX2 hmem
  -- each block
  have hblock : ∀ i ∈ range J, ∑ s ∈ S i, bcount (X / s) ≤ 200 * C43 * ε1 * X := by
    intro i hi
    have hz4' : 4 ≤ z i := (le_max_left _ _).trans (hz4 i)
    have hlz : 0 < Real.log (z i) := Real.log_pos (by linarith)
    refine (h43 (z i) hz4' (S i) (hS i).fam X hX1).trans ?_
    set W : Win := ⟨X / z i ^ 200, 2 * X / z i⟩ with hW
    have hlo : X ^ (0.9 : ℝ) ≤ W.lo := by
      change _ ≤ X / z i ^ 200
      rw [le_div_iff₀ (by have := hzpos i; positivity)]
      calc X ^ (0.9 : ℝ) * z i ^ 200 ≤ X ^ (0.9 : ℝ) * X ^ (0.1 : ℝ) := by
            gcongr; exact hz200' i (mem_range.mp hi)
        _ = X := by rw [← Real.rpow_add hXp]; norm_num
    have hlen : W.len = Real.log 2 + 199 * Real.log (z i) := by
      have hp := hzpos i
      have : W.hi / W.lo = 2 * z i ^ 199 := by
        change (2 * X / z i) / (X / z i ^ 200) = _
        field_simp
      rw [Win.len, this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    have hlz2 : Real.log 2 ≤ Real.log (z i) := Real.log_le_log (by norm_num) (by linarith)
    have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hlogz : Real.log (z i) = e i * Real.log X := Real.log_rpow hXp _
    have hWlo3 : 3 ≤ W.lo := ((le_max_left _ _).trans h9).trans hlo
    have hWloX : W.lo ≤ X := by
      change X / z i ^ 200 ≤ X
      exact div_le_self hXp.le (one_le_pow₀ (by linarith))
    have hlt : W.lo < W.hi := by
      have hpos : 0 < W.len := by rw [hlen]; positivity
      by_contra hcon
      rw [not_lt] at hcon
      have hhi : 0 < W.hi := by
        have := hzpos i
        change 0 < 2 * X / z i
        positivity
      have : W.len ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hcon)
      linarith
    have hP := hN W hWlo3 hlt (((le_max_right _ _).trans h9).trans hlo) (by
      rw [hlen, hlogz, hη]
      have h1 : Real.log W.lo ≤ Real.log X := Real.log_le_log (by linarith) hWloX
      have h2 := hemono i
      have h3 := he0 0
      calc 199 * e 0 * Real.log W.lo ≤ 199 * e 0 * Real.log X := by gcongr
        _ ≤ 199 * e i * Real.log X := by gcongr
        _ ≤ _ := by linarith)
    calc C43 * X / Real.log (z i) * W.sum f
        ≤ C43 * X / Real.log (z i) * (ε1 * (200 * Real.log (z i))) := by
          gcongr
          refine hP.trans ?_
          gcongr
          rw [hlen]; linarith
      _ = 200 * C43 * ε1 * X := by field_simp
  have hsumT : ∑ s ∈ T, bcount (X / s) ≤ J * (200 * C43 * ε1 * X) := by
    rw [hT, sum_biUnion hdisj]
    calc _ ≤ ∑ i ∈ range J, 200 * C43 * ε1 * X := sum_le_sum hblock
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hε1' : 200 * C43 * ε1 = cS * (ε / 3) := by rw [hε1]; field_simp
  rw [hε1'] at hsumT
  have h1X : 1 ≤ ε / 3 * X := by
    rw [div_le_iff₀ hε] at hXε; linarith
  have hfin : bcount X * ms T ≤ ε * X * ms T := by
    have e1 : J * (cS * (ε / 3) * X) ≤ ε / 3 * X * ms T := by
      calc J * (cS * (ε / 3) * X) = ε / 3 * X * (cS * J) := by ring
        _ ≤ _ := by gcongr
    have e2 : C42 * Real.sqrt J * X ≤ ε / 3 * X * ms T := by
      calc C42 * Real.sqrt J * X ≤ cS * J * (ε / 3) * X := by gcongr
        _ = ε / 3 * X * (cS * J) := by ring
        _ ≤ _ := by gcongr
    have e3 : ms T ≤ ε / 3 * X * ms T := by nlinarith
    linarith
  exact le_of_mul_le_mul_right hfin hmsT0

/-- `#(B ∩ [1, x])`. -/
noncomputable def bsum (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n

theorem bsum_le_self (x : ℝ) (hx : 0 ≤ x) : bsum x ≤ x := by
  unfold bsum
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : ℝ) := sum_le_sum fun n _ => f_le_one n
    _ = ⌊x⌋₊ := by simp
    _ ≤ x := Nat.floor_le hx

theorem bsum_double (x : ℝ) (hx : 0 ≤ x) : bsum x = bsum (x / 2) + bcount (x / 2) := by
  unfold bsum bcount
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), show 2 * (x / 2) = x by ring,
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono (by linarith))]

theorem bsum_small (ε : ℝ) (hε : 0 < ε) : ∃ K ≥ (0 : ℝ), ∀ x ≥ 0, bsum x ≤ K + ε * x := by
  obtain ⟨X0, hX0, h⟩ := bcount_small ε hε
  refine ⟨2 * X0, by positivity, ?_⟩
  have key : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ n * X0 → bsum x ≤ 2 * X0 + ε * x := by
    intro n
    induction n with
    | zero =>
        intro x hx hle
        have := bsum_le_self x hx
        have : 0 ≤ ε * x := by positivity
        rw [pow_zero, one_mul] at hle
        linarith
    | succ n ih =>
        intro x hx hle
        rcases le_or_gt x (2 * X0) with h1 | h1
        · have := bsum_le_self x hx
          have : 0 ≤ ε * x := by positivity
          linarith
        · have e1 := ih (x / 2) (by positivity) (by rw [pow_succ] at hle; linarith)
          have e2 := h (x / 2) (by linarith)
          rw [bsum_double x hx]
          linarith
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (x / X0)
  refine key n x hx ?_
  rw [div_le_iff₀ (by linarith)] at hn
  have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  nlinarith

open Classical in
/-- `#(U ∩ [0, n)) = 2n/3 + O(1)`. -/
theorem card_U (n : ℕ) :
    |(((range n).filter (· ∈ U)).card : ℝ) - 2 / 3 * n| ≤ 2 := by
  have key : ∀ n : ℕ, (n = 0 → ((range n).filter (· ∈ U)).card = 0) ∧
      (0 < n → n % 3 = 0 → 3 * ((range n).filter (· ∈ U)).card + 3 = 2 * n) ∧
      (n % 3 = 1 → 3 * ((range n).filter (· ∈ U)).card + 2 = 2 * n) ∧
      (n % 3 = 2 → 3 * ((range n).filter (· ∈ U)).card + 4 = 2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [range_add_one, filter_insert]
        have hU : n ∈ U ↔ 1 ≤ n ∧ n % 3 ≠ 1 := Iff.rfl
        by_cases h : n ∈ U
        · rw [if_pos h, card_insert_of_notMem (by simp)]
          rw [hU] at h
          omega
        · rw [if_neg h]
          rw [hU] at h
          omega
  have hk := key n
  have h1 : 3 * ((range n).filter (· ∈ U)).card ≤ 2 * n := by omega
  have h2 : 2 * n ≤ 3 * ((range n).filter (· ∈ U)).card + 4 := by omega
  have h1' : 3 * (((range n).filter (· ∈ U)).card : ℝ) ≤ 2 * n := by exact_mod_cast h1
  have h2' : 2 * (n : ℝ) ≤ 3 * (((range n).filter (· ∈ U)).card : ℝ) + 4 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

open Classical in
theorem card_A (n : ℕ) : |(((range n).filter (· ∈ A)).card : ℝ) - 2 / 3 * n| ≤ 2 + bsum n := by
  have hsub : (range n).filter (· ∈ A) ⊆ (range n).filter (· ∈ U) := fun m hm => by
    rw [mem_filter] at *; exact ⟨hm.1, A_subset_U hm.2⟩
  have hdiff : (((range n).filter (· ∈ U)).card : ℝ) - ((range n).filter (· ∈ A)).card ≤ bsum n := by
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 : ((((range n).filter (· ∈ U)) \ ((range n).filter (· ∈ A))).card : ℝ) ≤ bsum n := by
      unfold bsum f ind
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr (card_le_card fun m hm => ?_)
      obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmn, hmU⟩ := Finset.mem_filter.mp hm1
      have hmA : m ∉ A := fun h => hm2 (Finset.mem_filter.mpr ⟨hmn, h⟩)
      rw [mem_range] at hmn
      rw [mem_filter, mem_Ioc, Nat.floor_natCast]
      exact ⟨⟨hmU.1, hmn.le⟩, hmU, hmA⟩
    have h1' : ((((range n).filter (· ∈ U)) \ ((range n).filter (· ∈ A))).card : ℝ) +
        ((range n).filter (· ∈ A)).card = ((range n).filter (· ∈ U)).card := by exact_mod_cast h1
    linarith
  have hle : (((range n).filter (· ∈ A)).card : ℝ) ≤ ((range n).filter (· ∈ U)).card := by
    exact_mod_cast card_le_card hsub
  have hU := abs_le.mp (card_U n)
  rw [abs_le]; constructor <;> linarith [hU.1, hU.2]

/-- The natural density of the set is `2/3`. -/
theorem hasDensity_two_thirds : A.HasDensity (2 / 3) := by
  classical
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := bsum_small (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * (2 + K) / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : 3 * (2 + K) ≤ ε * n := by
    rw [div_le_iff₀ hε] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    nlinarith
  have hpd : A.partialDensity Set.univ n = (((range n).filter (· ∈ A)).card : ℝ) / n := by
    have h1 : ((A ∩ Set.univ) ∩ Set.Iio n) = (((range n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
      ext m; simp [and_comm]
    have h2 : (Set.univ ∩ Set.Iio n : Set ℕ) = ((range n : Finset ℕ) : Set ℕ) := by
      ext m; simp
    unfold Set.partialDensity
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, card_range]
  rw [hpd, Real.dist_eq]
  have h1 := card_A n
  have h2 := hK n hn0.le
  have h3 : (((range n).filter (· ∈ A)).card : ℝ) / n - 2 / 3 =
      (((range n).filter (· ∈ A)).card - 2 / 3 * n) / n := by field_simp
  rw [h3, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have : 0 < ε * n := by positivity
  linarith

/-- **Main theorem**, on formal-conjectures' statement. -/
theorem exact_density : Erdos424.generatedSet.HasPosDensity :=
  ⟨2 / 3, by norm_num, hasDensity_two_thirds⟩

end E424
