module

public import E424.LowBand.ChainAux

@[expose] public section

/-!
# Section 9 of the outline: Chain

`chain_core` is the abstract core of Lemma 39. Take a maximal packing `S ⊆ [0, L]` of translates of
`U`. Its cells cover `[0, L]`, and two cells that meet give `ρ`-values within `2D` of each other.
`[0, L]` is connected, so the `ρ(0, ·)`-values of the centres form a chain with steps `≤ 2D`.
The gap argument (`hsplit`) and the count of centres (`packed_card_le`) then bound `ρ(0, x)`.
-/

set_option linter.style.header false
open Finset MeasureTheory
open scoped Pointwise

namespace E424

/-- Packing and connectedness, abstract core of Lemma 39. -/
theorem chain_core (L c1 D a : ℝ) (hL : 0 < L) (hc : 0 < c1) (U : Set ℝ) (hU : IsCompact U)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal) (ρ : ℝ → ℝ → ℝ)
    (hsymm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ρ x y = ρ y x)
    (htri : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ z ∈ Set.Icc 0 L, ρ x z ≤ ρ x y + ρ y z)
    (hD : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ u ∈ U, ∀ u' ∈ U, x - y = u - u' → ρ x y ≤ D) :
    ∀ x ∈ Set.Icc 0 L, ρ 0 x ≤ (12 / c1 + 4) * D := by
  classical
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hUne : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h | h
    · have := mul_pos hc hL
      rw [h, measure_empty, ENNReal.toReal_zero] at hvol
      linarith
    · exact h
  obtain ⟨u0, hu0⟩ := hUne
  have hD0 : 0 ≤ D := by
    have h := hD 0 h0mem 0 h0mem u0 hu0 u0 hu0 (by ring)
    have h2 := htri 0 h0mem 0 h0mem 0 h0mem
    linarith
  have hself : ∀ y : ℝ, y - y ∈ U - U := fun y => Set.mem_sub.2 ⟨u0, hu0, u0, hu0, by ring⟩
  obtain ⟨S, hS, hP, hcov⟩ := exists_maximal_packing hL hc hU ⟨u0, hu0⟩ hUa hvol
  have hcard : (S.card : ℝ) * c1 ≤ 3 := packed_card_le hL hU hUa hvol hS hP
  have hSI : ∀ p ∈ S, p ∈ Set.Icc 0 L := fun p hp => hS (Finset.mem_coe.2 hp)
  -- `ρ x p ≤ D` whenever `x - p ∈ U - U`
  have hnear : ∀ x ∈ Set.Icc 0 L, ∀ p ∈ Set.Icc 0 L, x - p ∈ U - U → ρ x p ≤ D := by
    intro x hx p hp hm
    obtain ⟨u, hu, u', hu', h⟩ := Set.mem_sub.1 hm
    exact hD x hx p hp u hu u' hu' h.symm
  -- two cells that meet force `ρ(0, ·)` to change by at most `2D`
  have hedge : ∀ p ∈ S, ∀ q ∈ S, ∀ y, y ∈ packCell L U p → y ∈ packCell L U q →
      ρ 0 q ≤ ρ 0 p + 2 * D := by
    intro p hp q hq y hyp hyq
    have hy := (mem_packCell.1 hyp).1
    have h1 := hnear y hy p (hSI p hp) (mem_packCell.1 hyp).2
    have h2 := hnear y hy q (hSI q hq) (mem_packCell.1 hyq).2
    have t1 := htri 0 h0mem p (hSI p hp) q (hSI q hq)
    have t2 := htri p (hSI p hp) y hy q (hSI q hq)
    have s1 := hsymm p (hSI p hp) y hy
    linarith
  -- if the low centres are nonempty and no centre has `ρ(0, ·)` in the gap `(T, T + 2D]`,
  -- then all centres lie at or below `T`
  have hsplit : ∀ T : ℝ, (∃ p ∈ S, ρ 0 p ≤ T) → (∀ q ∈ S, T < ρ 0 q → T + 2 * D < ρ 0 q) →
      ∀ q ∈ S, ρ 0 q ≤ T := by
    rintro T ⟨p0, hp0, hp0T⟩ hgap
    by_contra hbad
    push_neg at hbad
    obtain ⟨q0, hq0, hq0T⟩ := hbad
    have hcl : ∀ F : Finset ℝ, IsClosed (⋃ p ∈ F, packCell L U p) := fun F =>
      isClosed_biUnion_finset fun p _ => isClosed_packCell hU p
    have hdisj : Set.Icc 0 L ∩ ((⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p) ∩
        (⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨-, hyu, hyv⟩
      obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hyu
      obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hyv
      have hpS := (Finset.mem_filter.1 hp).1
      have hpT := (Finset.mem_filter.1 hp).2
      have hqS := (Finset.mem_filter.1 hq).1
      have hqT := not_le.1 (Finset.mem_filter.1 hq).2
      have e := hedge p hpS q hqS y hyp hyq
      have g := hgap q hqS hqT
      linarith
    have hcover : Set.Icc 0 L ⊆ (⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p) ∪
        (⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p) := by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := hcov y hy
      by_cases h : ρ 0 p ≤ T
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, mem_packCell.2 ⟨hy, hyp⟩⟩)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, mem_packCell.2 ⟨hy, hyp⟩⟩)
    have hpre := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := L))
    rcases hpre _ _ (hcl _) (hcl _) hcover hdisj with hlow | hhigh
    · have hq0I : q0 ∈ Set.Icc 0 L := hSI q0 hq0
      have hq0v : q0 ∈ ⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p :=
        Set.mem_iUnion₂.2 ⟨q0, Finset.mem_filter.2 ⟨hq0, not_le.2 hq0T⟩, mem_packCell.2 ⟨hq0I, hself q0⟩⟩
      have hq0u := hlow hq0I
      exact (Set.eq_empty_iff_forall_notMem.1 hdisj) q0 ⟨hq0I, hq0u, hq0v⟩
    · have hp0I : p0 ∈ Set.Icc 0 L := hSI p0 hp0
      have hp0u : p0 ∈ ⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p :=
        Set.mem_iUnion₂.2 ⟨p0, Finset.mem_filter.2 ⟨hp0, hp0T⟩, mem_packCell.2 ⟨hp0I, hself p0⟩⟩
      have hp0v := hhigh hp0I
      exact (Set.eq_empty_iff_forall_notMem.1 hdisj) p0 ⟨hp0I, hp0u, hp0v⟩
  -- after `k` steps of size `2D` the centres are all reached, or at least `k + 1` are
  have hnd : ∀ k : ℕ, (∀ q ∈ S, ρ 0 q ≤ D + 2 * (k : ℝ) * D) ∨
      k + 1 ≤ (S.filter (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D)).card := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨p0, hp0, hp0m⟩ := hcov 0 h0mem
      have hle : ρ 0 p0 ≤ D + 2 * ((0 : ℕ) : ℝ) * D := by
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact hnear 0 h0mem p0 (hSI p0 hp0) hp0m
      exact Finset.card_pos.2 ⟨p0, Finset.mem_filter.2 ⟨hp0, hle⟩⟩
    | succ k ih =>
      have hmono : D + 2 * (k : ℝ) * D ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D := by
        push_cast
        nlinarith
      rcases ih with hall | hcardk
      · exact Or.inl fun q hq => (hall q hq).trans hmono
      · by_cases hall' : ∀ q ∈ S, ρ 0 q ≤ D + 2 * (k : ℝ) * D
        · exact Or.inl fun q hq => (hall' q hq).trans hmono
        · right
          have hp0 : ∃ p ∈ S, ρ 0 p ≤ D + 2 * (k : ℝ) * D := by
            obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < (S.filter
              (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D)).card)
            exact ⟨p0, (Finset.mem_filter.1 hp0).1, (Finset.mem_filter.1 hp0).2⟩
          have hgap' : ∃ q ∈ S, D + 2 * (k : ℝ) * D < ρ 0 q ∧
              ρ 0 q ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D := by
            by_contra hno
            push_neg at hno
            exact hall' (hsplit _ hp0 fun q hq h => by
              have := hno q hq h
              push_cast at this
              linarith)
          obtain ⟨q, hq, hlo, hhi⟩ := hgap'
          have hss : S.filter (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D) ⊂
              S.filter (fun p => ρ 0 p ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨q, Finset.mem_filter.2 ⟨hq, hhi⟩, fun h => not_le.2 hlo (Finset.mem_filter.1 h).2⟩
            · intro p hp
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.trans hmono⟩
          have := Finset.card_lt_card hss
          omega
  -- all centres lie at or below `D + 2 r D`, `r = |S|`
  have hall : ∀ q ∈ S, ρ 0 q ≤ D + 2 * (S.card : ℝ) * D := by
    rcases hnd S.card with h | h
    · exact h
    · exfalso
      have := Finset.card_le_card (Finset.filter_subset (fun p => ρ 0 p ≤ D + 2 * (S.card : ℝ) * D) S)
      omega
  have hr : (S.card : ℝ) ≤ 3 / c1 := by
    rw [le_div_iff₀ hc]
    exact hcard
  have h12 : 12 / c1 = 4 * (3 / c1) := by ring
  have hpos : (0 : ℝ) ≤ 3 / c1 := div_nonneg (by norm_num) hc.le
  have hr2 : 2 * (S.card : ℝ) + 2 ≤ 12 / c1 + 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hr2 hD0
  intro x hx
  obtain ⟨p, hp, hxp⟩ := hcov x hx
  have h1 := hall p hp
  have h2 := hnear x hx p (hSI p hp) hxp
  have h3 := htri 0 h0mem p (hSI p hp) x hx
  have h4 := hsymm p (hSI p hp) x hx
  nlinarith

end E424
