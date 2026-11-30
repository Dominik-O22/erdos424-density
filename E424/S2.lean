import E424.Defs

/-!
# Section 2: Korsky's input, Lemmas 1-4

Everything here is proved; the logarithmic form of Lemma 3 is in `E424/S2/L3log.lean`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **Lemma 1.** A nonempty word has slope `Q_w = w.prod` and offset in `(-Q_w, 0)`. -/
theorem L1 (w : List ℕ) (hne : w ≠ []) (h2 : ∀ a ∈ w, 2 ≤ a) :
    -(w.prod : ℤ) < Korsky424.offset w ∧ Korsky424.offset w < 0 := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih =>
      have ha : 2 ≤ a := h2 a (by simp)
      have hpos : 0 < w.prod :=
        Korsky424.prod_pos_of_one_le w fun b hb => by have := h2 b (by simp [hb]); omega
      have hpos' : (0 : ℤ) < w.prod := by exact_mod_cast hpos
      have key : -(w.prod : ℤ) < Korsky424.offset w ∧ Korsky424.offset w ≤ 0 := by
        rcases eq_or_ne w [] with rfl | hw
        · simp [Korsky424.offset]
        · have := ih hw fun b hb => h2 b (by simp [hb])
          exact ⟨this.1, this.2.le⟩
      simp only [Korsky424.offset, List.prod_cons, Nat.cast_mul]
      have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
      constructor <;> nlinarith [key.1, key.2]

/-- **Lemma 2.** Words map `A ∩ (14, ∞)` into `A`. -/
theorem L2 {x : ℕ} (hx : x ∈ A) (h14 : 14 < x) (w : List ℕ)
    (hw : ∀ a ∈ w, a ∈ Korsky424.multipliers) : Korsky424.eval w x ∈ A := by
  rw [mem_A_iff] at *
  refine (Korsky424.eval_generated_of_lt w hx (by omega)
    (fun a ha => Korsky424.mem_multipliers_generated (hw a ha))
    (fun a ha => Korsky424.mem_multipliers_two_le (hw a ha)) fun a ha => ?_).1
  have := hw a ha
  simp only [Korsky424.multipliers, mem_insert, mem_singleton] at this
  omega

/-- **Input K** in the form used: in every `K + 1` consecutive exponents there is a *good* one. -/
theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (Korsky424.q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < Korsky424.q ^ n ∧
      ∀ x ∈ A, 14 < x → Korsky424.q ^ n * x - c ∈ A := by
  obtain ⟨K, hK⟩ := Korsky424.exists_loopSequence_count_at_scale
  refine ⟨1 / (2 * (K + 1)), by positivity, ?_, K, fun M hM => ?_⟩
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  obtain ⟨j, hj, hcount⟩ := hK M hM
  rw [mem_range] at hj
  set n := M + j with hn
  have hdata := Korsky424.loopSequenceWordFamily_data (n := n) (by omega)
  set W := Korsky424.loopSequenceWordFamily n
  have htwo : ∀ w ∈ W, ∀ a ∈ w, 2 ≤ a := fun w hw a ha =>
    Korsky424.mem_multipliers_two_le ((hdata.1 w hw).2.1 a ha)
  have hoff : ∀ w ∈ W, -(Korsky424.q ^ n : ℤ) < Korsky424.offset w ∧ Korsky424.offset w < 0 := by
    intro w hw
    have := L1 w (hdata.1 w hw).1 (htwo w hw)
    rw [(hdata.1 w hw).2.2] at this
    exact_mod_cast this
  refine ⟨n, by omega, by omega, W.image fun w => (-Korsky424.offset w).toNat, ?_, ?_⟩
  · rw [card_image_of_injOn, Korsky424.loopSequenceWordFamily_card]
    · have : ((Korsky424.q ^ n : ℕ) : ℝ) ≤ 2 * (K + 1) * Korsky424.loopSequenceCount n := by
        exact_mod_cast hcount.le
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · intro u hu v hv huv
      by_contra hne
      refine hdata.2 u hu v hv hne ?_
      have h1 := hoff u hu
      have h2 := hoff v hv
      simp only at huv
      omega
  · intro c hc
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    have ho := hoff w hw
    have hcast : ((-Korsky424.offset w).toNat : ℤ) = -Korsky424.offset w :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_, fun x hx h14 => ?_⟩
    · zify; rw [hcast]; linarith [ho.1]
    · have hmem := L2 hx h14 w (hdata.1 w hw).2.1
      have hev := Korsky424.eval_cast_eq_evalInt w (x := x) (by omega) (htwo w hw)
      rw [Korsky424.evalInt_affine, (hdata.1 w hw).2.2] at hev
      convert hmem using 1
      zify [show (-Korsky424.offset w).toNat ≤ Korsky424.q ^ n * x by
        zify; rw [hcast]
        have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
        have hq : (0 : ℤ) < (Korsky424.q ^ n : ℤ) := by linarith [ho.1, ho.2]
        nlinarith [ho.1]]
      rw [hev, hcast]; push_cast; ring

/-- The elements of `A` in `(u, v]`. -/
noncomputable def AIoc (u v : ℝ) : Finset ℕ :=
  open Classical in (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (· ∈ A)

/-- **Lemma 3**, counting form (Korsky's theorem). -/
theorem L3 : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card := by
  classical
  obtain ⟨c, hc, hev⟩ := Korsky424.generatedSet_has_positive_lower_density
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨min (c / 2) 1, by positivity, min_le_right _ _, max 1 (N + 1), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxN : (N : ℝ) + 1 ≤ x := (le_max_right _ _).trans hx
  have hfl : N ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  have h := hN _ hfl
  have hset : ((Icc 1 ⌊x⌋₊).filter fun n => n ∈ Korsky424.generatedSet) = AIoc 0 x := by
    ext n
    simp only [AIoc, mem_filter, mem_Icc, mem_Ioc, Nat.floor_zero, Korsky424.mem_generatedSet_iff,
      mem_A_iff]
    exact ⟨fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩, fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩⟩
  have hset' : (((Icc 1 ⌊x⌋₊).filter fun n => n ∈ Korsky424.generatedSet).card : ℝ) =
      (AIoc 0 x).card := by rw [← hset]
  have h' : c * (⌊x⌋₊ : ℝ) ≤ (AIoc 0 x).card := by rw [← hset']; convert h
  have hfl2 : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hx1)
    linarith
  calc min (c / 2) 1 * x ≤ c / 2 * x := by gcongr; exact min_le_left _ _
    _ = c * (x / 2) := by ring
    _ ≤ c * ⌊x⌋₊ := by gcongr
    _ ≤ _ := h'

/-- **Lemma 3**, positive proportion in `(αx/2, x]`. -/
theorem L3_top : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x / 2 ≤ (AIoc (α * x / 2) x).card := by
  classical
  obtain ⟨α, hα, hα1, x0, hx0, h⟩ := L3
  refine ⟨α, hα, hα1, x0, hx0, fun x hx => ?_⟩
  have hxp : 0 < x := by linarith
  have hsub : AIoc 0 x ⊆ Ioc 0 ⌊α * x / 2⌋₊ ∪ AIoc (α * x / 2) x := by
    intro n hn
    simp only [AIoc, mem_filter, mem_Ioc, Nat.floor_zero, mem_union] at hn ⊢
    by_cases hle : n ≤ ⌊α * x / 2⌋₊
    · exact Or.inl ⟨hn.1.1, hle⟩
    · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' : ((AIoc 0 x).card : ℝ) ≤ ⌊α * x / 2⌋₊ + (AIoc (α * x / 2) x).card := by exact_mod_cast hc
  have hfl : (⌊α * x / 2⌋₊ : ℝ) ≤ α * x / 2 := Nat.floor_le (by positivity)
  have := h x hx
  linarith

/-- **Lemma 4**, `A ⊂ U`. -/
theorem A_subset_U : A ⊆ U := by
  intro n hn
  rw [mem_A_iff] at hn
  induction hn with
  | two => exact ⟨by norm_num, by norm_num⟩
  | three => exact ⟨by norm_num, by norm_num⟩
  | @mul_sub_one a b _ _ hab iha ihb =>
      obtain ⟨ha1, ha⟩ := iha
      obtain ⟨hb1, hb⟩ := ihb
      have h2 : 2 ≤ a * b := by
        rcases Nat.lt_or_gt_of_ne hab with h | h <;> nlinarith
      refine ⟨by omega, fun h => ?_⟩
      have h3 : a * b % 3 = 2 := by omega
      rw [Nat.mul_mod] at h3
      have : a % 3 = 0 ∨ a % 3 = 2 := by omega
      have : b % 3 = 0 ∨ b % 3 = 2 := by omega
      rcases ‹a % 3 = 0 ∨ a % 3 = 2› with h | h <;> rcases ‹b % 3 = 0 ∨ b % 3 = 2› with h' | h' <;>
        simp [h, h'] at h3

/-- **Lemma 4**, `f (s y - 1) ≤ f y`. -/
theorem L4 {s y : ℕ} (hs : s ∈ A) (hy : y ∈ U) (hne : s ≠ y) : f (s * y - 1) ≤ f y := by
  refine ind_mono fun h => ⟨hy, fun hyA => h.2 (mul_sub_one_mem_A hs hyA hne)⟩

theorem f_eq_zero_of_not_U {n : ℕ} (h : n ∉ U) : f n = 0 := ind_false fun hB => h hB.1
theorem f_eq_zero_of_mem_A {n : ℕ} (h : n ∈ A) : f n = 0 := ind_false fun hB => hB.2 h

theorem two_mem : 2 ∈ A := (mem_A_iff 2).mpr .two
theorem three_mem : 3 ∈ A := (mem_A_iff 3).mpr .three
theorem nine_mem : 9 ∈ A := (mem_A_iff 9).mpr Korsky424.Generated.nine
theorem mem_84 : 84 ∈ A := mul_sub_one_mem_A (a := 5) (b := 17)
  ((mem_A_iff 5).mpr Korsky424.Generated.five) ((mem_A_iff 17).mpr Korsky424.Generated.seventeen)
  (by norm_num)

/-- For `s ≡ 2 mod 3` the map `y ↦ s y - 1` preserves membership in `U` both ways. -/
theorem mem_U_iff_of_mod {s y : ℕ} (hs : s % 3 = 2) (hy : 1 ≤ y) : s * y - 1 ∈ U ↔ y ∈ U := by
  have h : s * y % 3 = 2 * (y % 3) % 3 := by rw [Nat.mul_mod, hs]
  have h1 : 2 ≤ s := by omega
  have h2 : 2 ≤ s * y := by nlinarith
  simp only [U, Set.mem_ofPred_eq]
  omega

end E424
