module

public import Mathlib

@[expose] public section

/-!
# Chain: packing helpers for `chain_core`

`Packed U S`: the translates `p + U`, `p ∈ S`, are pairwise disjoint. Such a set in `[0, L]` has at
most `3 / c1` elements (`packed_card_le`). `exists_maximal_packing` takes one of maximal size: every
`x ∈ [0, L]` lies in some cell `packCell L U p = {y ∈ [0, L] | y - p ∈ U - U}`, `p ∈ S`.
-/

set_option linter.style.header false
open Finset MeasureTheory
open scoped Pointwise

namespace E424

/-- The translates `p + U`, `p ∈ S`, are pairwise disjoint. -/
def Packed (U : Set ℝ) (S : Finset ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ u ∈ U, ∀ u' ∈ U, p + u ≠ q + u'

/-- The cell of `p`: points of `[0, L]` within `U - U` of `p`. Closed when `U` is compact. -/
def packCell (L : ℝ) (U : Set ℝ) (p : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc 0 L ∧ y - p ∈ U - U}

lemma mem_packCell {L : ℝ} {U : Set ℝ} {p y : ℝ} :
    y ∈ packCell L U p ↔ y ∈ Set.Icc 0 L ∧ y - p ∈ U - U := Iff.rfl

/-- `U - U` is compact: the image of `U ×ˢ U` under subtraction. -/
lemma isCompact_sub_self {U : Set ℝ} (hU : IsCompact U) : IsCompact (U - U) := by
  have h := (hU.prod hU).image (continuous_fst.sub continuous_snd)
  convert h using 1
  ext z
  simp only [Set.mem_sub, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma isClosed_packCell {L : ℝ} {U : Set ℝ} (hU : IsCompact U) (p : ℝ) :
    IsClosed (packCell L U p) :=
  isClosed_Icc.inter ((isCompact_sub_self hU).isClosed.preimage (continuous_id.sub continuous_const))

lemma volume_translate (p : ℝ) (U : Set ℝ) :
    volume ((fun u => p + u) '' U) = volume U := by
  rw [Set.image_add_left]
  exact measure_preimage_add _ _ _

/-- A packing of `[0, L]` has at most `3 / c1` translates, since they all lie in `[a, a + 3L]`. -/
lemma packed_card_le {a L c1 : ℝ} (hL : 0 < L) {U : Set ℝ} (hU : IsCompact U)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Set.Icc 0 L) (hP : Packed U S) :
    (S.card : ℝ) * c1 ≤ 3 := by
  have hfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hUa)
  have hmeas : ∀ p ∈ S, MeasurableSet ((fun u => p + u) '' U) := fun p _ =>
    (hU.image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun p => (fun u => p + u) '' U) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    exact hP p hp q hq hpq u hu u' hu' h.symm
  have hsub : (⋃ p ∈ S, (fun u => p + u) '' U) ⊆ Set.Icc a (a + 3 * L) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨p, hp, u, hu, rfl⟩ := hx
    have hp' := hS hp
    have hu' := hUa hu
    constructor <;> linarith [hp'.1, hp'.2, hu'.1, hu'.2]
  have hsum : (volume (⋃ p ∈ S, (fun u => p + u) '' U)).toReal
      = S.card * (volume U).toReal := by
    rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum]
    · simp only [volume_translate, Finset.sum_const, nsmul_eq_mul]
    · intro p _
      rw [volume_translate]
      exact hfin
  have hle : (volume (⋃ p ∈ S, (fun u => p + u) '' U)).toReal ≤ 3 * L := by
    have h := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume) (a := a) (b := a + 3 * L)).ne
      (measure_mono (μ := volume) hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
    linarith
  have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) * (c1 * L) ≤ S.card * (volume U).toReal :=
    mul_le_mul_of_nonneg_left hvol hcard
  have h2 : (S.card : ℝ) * c1 * L ≤ 3 * L := by nlinarith
  exact le_of_mul_le_mul_right h2 hL

/-- A maximal packing of `[0, L]`: a set of centres `S ⊆ [0, L]` with `Packed U S` of largest size.
Maximality gives: every `x ∈ [0, L]` lies in the cell of some `p ∈ S`. -/
lemma exists_maximal_packing {a L c1 : ℝ} (hL : 0 < L) (hc1 : 0 < c1) {U : Set ℝ}
    (hU : IsCompact U) (hUne : U.Nonempty)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc 0 L ∧ Packed U S ∧
      ∀ x ∈ Set.Icc 0 L, ∃ p ∈ S, x - p ∈ U - U := by
  classical
  obtain ⟨u0, hu0⟩ := hUne
  let N : Set ℕ := {n | ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc 0 L ∧ Packed U S ∧ S.card = n}
  have hbdd : BddAbove N := by
    refine ⟨⌊3 / c1⌋₊, ?_⟩
    rintro n ⟨S, hS, hP, rfl⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hc1]
    exact packed_card_le hL hU hUa hvol hS hP
  have hne : N.Nonempty := ⟨0, ∅, by simp, fun p hp => by simp at hp, rfl⟩
  obtain ⟨S, hS, hP, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨S, hS, hP, ?_⟩
  intro x hx
  by_contra hno
  push_neg at hno
  by_cases hxS : x ∈ S
  · exact hno x hxS (Set.mem_sub.2 ⟨u0, hu0, u0, hu0, by ring⟩)
  · have hins : ((insert x S : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 L := by
      rw [Finset.coe_insert]
      exact Set.insert_subset_iff.2 ⟨hx, hS⟩
    have hPins : Packed U (insert x S) := by
      intro p hp q hq hpq u hu u' hu' hEq
      rcases Finset.mem_insert.1 hp with hp' | hp' <;>
        rcases Finset.mem_insert.1 hq with hq' | hq'
      · exact hpq (hp'.trans hq'.symm)
      · rw [hp'] at hEq
        exact hno q hq' (Set.mem_sub.2 ⟨u', hu', u, hu, by linarith⟩)
      · rw [hq'] at hEq
        exact hno p hp' (Set.mem_sub.2 ⟨u, hu, u', hu', by linarith⟩)
      · exact hP p hp' q hq' hpq u hu u' hu' hEq
    have hmem : S.card + 1 ∈ N :=
      ⟨insert x S, hins, hPins, Finset.card_insert_of_notMem hxS⟩
    have hle := le_csSup hbdd hmem
    rw [← hcard] at hle
    omega

end E424
