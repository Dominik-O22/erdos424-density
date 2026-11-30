module

public import E424.Tools.T7Aux

@[expose] public section

/-!
# Erdős 424: helpers for tool T7 (counting blocks).

`core_sum`: for increments `D i = y (i+1) - y i` that are monotone with `λ (j-i-1) ≤ D j - D i ≤ hλ (j-i+1)`,
`‖∑_{i<N} e(y i)‖ ≤ 7 h N √λ + 14/√λ`. Group the indices by `⌊D i - θ⌋` (`θ = √λ/2`); each group is a
Kusmin-Landau block `D i ∈ [k+θ, k+1-θ]` plus at most `2θ/λ+2` indices with `D i` near `k+1`.
-/

set_option linter.style.header false

namespace E424

open Finset

/-- At most `w/λ + 2` indices have `D i` in an open window of width `w`. -/
lemma window_card (y : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (c w : ℝ) (hw : 0 ≤ w) :
    (((range N).filter (fun i => c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w)).card : ℝ)
      ≤ w / lam + 2 := by
  set S := (range N).filter (fun i => c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
  have hmem : ∀ i, i ∈ S ↔ i < N ∧ (c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w) := fun i => by
    rw [hS, mem_filter, mem_range]
  have hmM := S.min'_le _ (S.max'_mem hne)
  have hm := (hmem _).mp (S.min'_mem hne)
  have hM := (hmem _).mp (S.max'_mem hne)
  have hsub : S ⊆ Icc (S.min' hne) (S.max' hne) := fun i hi =>
    mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcR : (S.card : ℝ) ≤ ((S.max' hne : ℕ) : ℝ) + 1 - (S.min' hne : ℕ) := by
    have : ((S.max' hne + 1 - S.min' hne : ℕ) : ℝ)
        = ((S.max' hne : ℕ) : ℝ) + 1 - (S.min' hne : ℕ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hc
  have h1 := hlow _ _ hmM hM.1
  have h2 : lam * (((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) - 1) < lam * (w / lam) := by
    rw [mul_div_cancel₀ _ hlam.ne']
    linarith [hm.2.1, hm.2.2, hM.2.1, hM.2.2]
  have h3 := lt_of_mul_lt_mul_left h2 hlam.le
  linarith

/-- A Kusmin-Landau block: indices with `D i ∈ [k+θ, k+1-θ]` form an interval. -/
lemma kl_block (y : ℕ → ℝ) (N : ℕ) (k : ℤ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j) :
    ‖∑ i ∈ (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ), ee (y i)‖ ≤ 2 / θ := by
  set F := (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) with hF
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp only [sum_empty, norm_zero]; positivity
  have hmem : ∀ i, i ∈ F ↔ i < N ∧ ((k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) := fun i => by
    rw [hF, mem_filter, mem_range]
  have hm := (hmem _).mp (F.min'_mem hne)
  have hM := (hmem _).mp (F.max'_mem hne)
  have hin : ∀ i, F.min' hne ≤ i → i ≤ F.max' hne → i ∈ F := fun i h1 h2 => by
    have hiN : i < N := by omega
    rw [hmem]
    refine ⟨hiN, ?_, ?_⟩
    · linarith [hmono _ _ h1 hiN, hm.2.1]
    · linarith [hmono _ _ h2 hM.1, hM.2.2]
  have hFeq : F = Ico (F.min' hne) (F.max' hne + 1) := by
    ext i
    simp only [mem_Ico]
    constructor
    · intro hi
      exact ⟨F.min'_le i hi, Nat.lt_succ_of_le (F.le_max' i hi)⟩
    · rintro ⟨h1, h2⟩
      exact hin i h1 (Nat.lt_succ_iff.mp h2)
  rw [hFeq, sum_Ico_eq_sum_range]
  refine kl_sum_le (fun i => y (F.min' hne + i)) _ k θ hθ hθ2 ?_ ?_
  · intro i hi
    have hmem' : F.min' hne + i ∈ F := hin _ (by omega) (by omega)
    simpa [Nat.add_assoc] using ((hmem _).mp hmem').2
  · intro i hi j hj hij
    have hmem' : F.min' hne + j ∈ F := hin _ (by omega) (by omega)
    simpa [Nat.add_assoc] using hmono _ _ (Nat.add_le_add_left hij _) ((hmem _).mp hmem').1

/-- One fiber `{i : ⌊D i - θ⌋ = k}`: a Kusmin-Landau block plus indices with `D i` near `k+1`. -/
lemma fiber_bound (y : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (k : ℤ) :
    ‖∑ i ∈ (range N).filter (fun i => ⌊y (i + 1) - y i - Real.sqrt lam / 2⌋ = k), ee (y i)‖
      ≤ 7 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs1 : Real.sqrt lam ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hlam1
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  set θ := Real.sqrt lam / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by rw [hθ]; linarith
  set F1 := (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) with hF1
  set F2 := (range N).filter (fun i => ((k : ℝ) + 1 - θ) < y (i + 1) - y i ∧
        y (i + 1) - y i < ((k : ℝ) + 1 - θ) + 2 * θ) with hF2
  have hunion : (range N).filter (fun i => ⌊y (i + 1) - y i - θ⌋ = k) = F1 ∪ F2 := by
    ext i
    simp only [hF1, hF2, mem_union, mem_filter, mem_range, Int.floor_eq_iff]
    constructor
    · rintro ⟨hi, h1, h2⟩
      by_cases hc : y (i + 1) - y i ≤ k + 1 - θ
      · exact Or.inl ⟨hi, by linarith, hc⟩
      · exact Or.inr ⟨hi, by linarith, by linarith⟩
    · rintro (⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩)
      · exact ⟨hi, by linarith, by linarith⟩
      · exact ⟨hi, by linarith, by linarith⟩
  have hdisj : Disjoint F1 F2 := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [hF1, hF2, mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  rw [hunion, sum_union hdisj]
  have hA := kl_block y N k θ hθ0 hθ2 hmono
  have hB := window_card y N lam hlam hlow ((k : ℝ) + 1 - θ) (2 * θ) (by positivity)
  have hnB : ‖∑ i ∈ F2, ee (y i)‖ ≤ (F2.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ F2, ‖ee (y i)‖ = 1 := fun i _ => by
      unfold ee; exact Complex.norm_exp_ofReal_mul_I _
    rw [sum_congr rfl this]; simp
  have e1 : 2 / θ = 4 / Real.sqrt lam := by rw [hθ]; field_simp; ring
  have e2 : 2 * θ / lam = 1 / Real.sqrt lam := by
    rw [hθ, div_eq_div_iff hlam.ne' hs.ne']; linear_combination hss
  have e3 : 2 ≤ 2 / Real.sqrt lam := by rw [le_div_iff₀ hs]; linarith
  have e4 : 7 / Real.sqrt lam = 4 / Real.sqrt lam + 1 / Real.sqrt lam + 2 / Real.sqrt lam := by ring
  refine (norm_add_le _ _).trans ?_
  rw [e1] at hA
  rw [e2] at hB
  linarith

/-- Counting blocks: `‖∑_{i<N} e(y i)‖ ≤ 7 h N √λ + 14/√λ`. -/
theorem core_sum (y : ℕ → ℝ) (N : ℕ) (lam h : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (h1 : 1 ≤ h)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (hup : ∀ i j, i ≤ j → j < N → (y (j + 1) - y j) - (y (i + 1) - y i) ≤ h * lam * ((j : ℝ) - i + 1)) :
    ‖∑ i ∈ range N, ee (y i)‖ ≤ 7 * h * N * Real.sqrt lam + 14 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [range_zero, sum_empty, norm_zero]; positivity
  set g : ℕ → ℤ := fun i => ⌊y (i + 1) - y i - Real.sqrt lam / 2⌋ with hg
  have hgmono : ∀ i j, i ≤ j → j < N → g i ≤ g j := fun i j hij hj =>
    Int.floor_le_floor (by linarith [hmono i j hij hj])
  have hmaps : ∀ i ∈ range N, g i ∈ Icc (g 0) (g (N - 1)) := fun i hi => by
    have hi' := mem_range.mp hi
    exact mem_Icc.mpr ⟨hgmono 0 i (Nat.zero_le _) hi', hgmono i (N - 1) (by omega) (by omega)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hfib := fun k : ℤ => fiber_bound y N lam hlam hlam1 hmono hlow k
  have hbd := sum_le_card_nsmul (Icc (g 0) (g (N - 1))) _ (7 / Real.sqrt lam)
    (fun k _ => hfib k)
  refine hbd.trans ?_
  rw [nsmul_eq_mul]
  -- number of fibers
  have hcard : ((Icc (g 0) (g (N - 1))).card : ℝ) ≤ h * lam * N + 2 := by
    have h0 : g 0 ≤ g (N - 1) := hgmono 0 (N - 1) (Nat.zero_le _) (by omega)
    have hc : ((Icc (g 0) (g (N - 1))).card : ℤ) = g (N - 1) + 1 - g 0 := by
      rw [Int.card_Icc]; omega
    have hcR : ((Icc (g 0) (g (N - 1))).card : ℝ) = (g (N - 1) : ℝ) + 1 - g 0 := by
      exact_mod_cast hc
    have hup' := hup 0 (N - 1) (Nat.zero_le _) (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN]; simp
    have f1 : (g (N - 1) : ℝ) ≤ y (N - 1 + 1) - y (N - 1) - Real.sqrt lam / 2 := Int.floor_le _
    have f2 : y (0 + 1) - y 0 - Real.sqrt lam / 2 < (g 0 : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hcR]
    rw [hN1] at hup'
    simp only [Nat.cast_zero] at hup'
    nlinarith
  have h7 : (0 : ℝ) ≤ 7 / Real.sqrt lam := by positivity
  calc ((Icc (g 0) (g (N - 1))).card : ℝ) * (7 / Real.sqrt lam)
      ≤ (h * lam * N + 2) * (7 / Real.sqrt lam) := mul_le_mul_of_nonneg_right hcard h7
    _ = 7 * h * N * (lam / Real.sqrt lam) + 14 / Real.sqrt lam := by ring
    _ = 7 * h * N * Real.sqrt lam + 14 / Real.sqrt lam := by
      rw [div_eq_of_eq_mul hs.ne' hss.symm]

end E424
