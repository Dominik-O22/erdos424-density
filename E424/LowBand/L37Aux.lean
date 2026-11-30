module

public import Mathlib

@[expose] public section

/-!
# Lemma 37: generic integral helpers

`continuousOn_of_lip`: a Lipschitz-type bound on a set gives `ContinuousOn`.
`shift_bound`: comparing `∫_{a+w}^{b+w} K` with `∫_a^b J` when `K ≈ J` on the overlap and both are
bounded on the two boundary strips of length `w`.
-/

set_option linter.style.header false

namespace E424

lemma continuousOn_of_lip {s : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x - y|) : ContinuousOn f s := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  refine ⟨ε / (|C| + 1), div_pos hε hpos, fun y hy hyx => ?_⟩
  rw [Real.dist_eq] at hyx ⊢
  have hd : |y - x| * (|C| + 1) < ε := (lt_div_iff₀ hpos).1 hyx
  have h1 := h y hy x hx
  have h2 : C * |y - x| ≤ |C| * |y - x| := mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  have h3 : 0 ≤ |y - x| := abs_nonneg _
  nlinarith [abs_nonneg C]

lemma shift_bound {K J : ℝ → ℝ} {a b w ε M : ℝ} (hw : 0 ≤ w) (hwb : a + w ≤ b) (hε : 0 ≤ ε)
    (hKc : ContinuousOn K (Set.Icc (a + w) (b + w))) (hJc : ContinuousOn J (Set.Icc a b))
    (hKJ : ∀ z ∈ Set.Icc (a + w) b, |K z - J z| ≤ ε)
    (hK : ∀ z ∈ Set.Icc b (b + w), |K z| ≤ M) (hJ : ∀ z ∈ Set.Icc a (a + w), |J z| ≤ M) :
    |(∫ z in (a + w)..(b + w), K z) - ∫ z in a..b, J z| ≤ ε * (b - a) + 2 * M * w := by
  have i1 : IntervalIntegrable K MeasureTheory.volume (a + w) b :=
    (hKc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hwb
  have i2 : IntervalIntegrable K MeasureTheory.volume b (b + w) :=
    (hKc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable J MeasureTheory.volume a (a + w) :=
    (hJc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have i4 : IntervalIntegrable J MeasureTheory.volume (a + w) b :=
    (hJc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hwb
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4]
  have e1 := intervalIntegral.integral_sub i1 i4
  have habw : |b - (a + w)| = b - (a + w) := abs_of_nonneg (by linarith)
  have habw2 : |b + w - b| = w := by rw [show b + w - b = w by ring]; exact abs_of_nonneg hw
  have habw3 : |b + w - b| = w := by rw [show b + w - b = w by ring]; exact abs_of_nonneg hw
  have habw4 : |a + w - a| = w := by rw [show a + w - a = w by ring]; exact abs_of_nonneg hw
  have b1 : |∫ z in (a + w)..b, (K z - J z)| ≤ ε * (b - (a + w)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + w) (b := b) (C := ε)
      (f := fun z => K z - J z) (fun z hz => by
        rw [Set.uIoc_of_le hwb] at hz
        rw [Real.norm_eq_abs]
        exact hKJ z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw] at this
    exact this
  have b2 : |∫ z in b..(b + w), K z| ≤ M * w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b + w) (C := M)
      (f := K) (fun z hz => by
        rw [Set.uIoc_of_le (by linarith)] at hz
        rw [Real.norm_eq_abs]
        exact hK z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw2] at this
    exact this
  have b3 : |∫ z in a..(a + w), J z| ≤ M * w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + w) (C := M)
      (f := J) (fun z hz => by
        rw [Set.uIoc_of_le (by linarith)] at hz
        rw [Real.norm_eq_abs]
        exact hJ z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw4] at this
    exact this
  have hsplit : (∫ z in (a + w)..b, K z) + (∫ z in b..(b + w), K z)
      - ((∫ z in a..(a + w), J z) + ∫ z in (a + w)..b, J z)
      = (∫ z in (a + w)..b, (K z - J z)) + (∫ z in b..(b + w), K z) - ∫ z in a..(a + w), J z := by
    rw [e1]; ring
  rw [hsplit]
  have hεw : ε * (b - (a + w)) ≤ ε * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hε
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- Two differences of absolute values: `||A - B| - |A' - B'|| ≤ p + q` from `|A - A'| ≤ p`, `|B - B'| ≤ q`. -/
lemma abs_abs_sub_le {A A' B B' p q : ℝ} (h1 : |A - A'| ≤ p) (h2 : |B - B'| ≤ q) :
    |(|A - B| - |A' - B'|)| ≤ p + q := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show A - B - (A' - B') = (A - A') - (B - B') by ring, abs_le]
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- `||A - B| - |A - C|| ≤ |B - C|`. -/
lemma abs_abs_sub_le_self {A B C : ℝ} : |(|A - B| - |A - C|)| ≤ |B - C| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
  rw [show A - B - (A - C) = C - B by ring, abs_sub_comm]

end E424
