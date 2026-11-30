module

public import E424.LowBand.Defs
public import E424.HighBand.L35
public import E424.LowBand.L37Aux

@[expose] public section

/-!
# Section 9 of the outline: L37

`dq` is Lipschitz in `u` with constant `8 Q_y`. Substituting `x ↦ z - w`, `w = u' - u`, moves the
shift onto `F̄_y`, which is `4 Q_y`-Lipschitz (`L35_bounds`). The two boundary strips of length `w`
cost `2 · 2 · w` (both integrands are bounded by `2`), which `X ≥ 1` and `Q_y ≥ 1` absorb.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 800000 in
/-- **Lemma 37**, `d` is Lipschitz with the small constant `8 Q_y`. -/
theorem L37 (η τ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hτ : 0 < τ) (hτ1 : τ ≤ η / 4) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1), ∀ u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      |dq W τ u - dq W τ u'| ≤ 8 * Qs (Wy W).lo * |u - u'| := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  refine ⟨Real.exp (max (12 / η) (2 * |Real.log (max N1 1)| + 1)), fun W hW => ?_⟩
  intro u hu u' hu'
  wlog huu : u ≤ u' generalizing u u'
  · have h := this u' hu' u hu (le_of_not_ge huu)
    rw [abs_sub_comm (dq W τ u), abs_sub_comm u]
    exact h
  set T := max (12 / η) (2 * |Real.log (max N1 1)| + 1) with hT
  have hTa : 12 / η ≤ T := le_max_left _ _
  have hTb : 2 * |Real.log (max N1 1)| + 1 ≤ T := le_max_right _ _
  have hlo0 : 0 < W.lo := by linarith [hW.three_le]
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hLT : T ≤ Real.log W.lo := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos T) hW.le_lo
  have hL0 : 0 < Real.log W.lo := lt_of_lt_of_le (div_pos (by norm_num) hη) (hTa.trans hLT)
  have hηL : 12 ≤ η * Real.log W.lo := by
    have h := hTa.trans hLT
    rwa [div_le_iff₀ hη, mul_comm] at h
  have hlen : η * Real.log W.lo ≤ W.len := hW.le_len
  have hLt : Lt W τ = τ * (0.4 * Real.log W.lo) := rfl
  have hLt0 : 0 ≤ Lt W τ := by rw [hLt]; positivity
  have hLt1 : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by rw [hLt]; nlinarith
  have hXdef : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hX1 : 1 ≤ Xlen W τ := by rw [hXdef]; linarith
  have hXw : Lt W τ + 2 ≤ Xlen W τ := by rw [hXdef]; linarith
  have hXpos : 0 < Xlen W τ := by linarith
  -- the scale `lo' = lo / Y5 = lo^0.6`, the lower limit of `dq` is `log lo' + 3`
  have hY5pos : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hY5log : Real.log (Y5 W) = 0.4 * Real.log W.lo := by
    unfold Y5; rw [Real.log_rpow hlo0]
  have hlo'eq : (Wy W).lo = W.lo / Y5 W := rfl
  have hlo'pos : 0 < (Wy W).lo := div_pos hlo0 hY5pos
  have hlo'log : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    rw [hlo'eq, Real.log_div hlo0.ne' hY5pos.ne', hY5log]; ring
  have hM1 : 1 ≤ max N1 1 := le_max_right _ _
  have hMpos : 0 < max N1 1 := lt_of_lt_of_le one_pos hM1
  have hlogM : Real.log (max N1 1) ≤ 0.6 * Real.log W.lo := by
    have h1 := le_abs_self (Real.log (max N1 1))
    have h2 : 2 * |Real.log (max N1 1)| + 1 ≤ Real.log W.lo := hTb.trans hLT
    linarith
  have hMlo' : max N1 1 ≤ (Wy W).lo :=
    (Real.log_le_log_iff hMpos hlo'pos).1 (by rw [hlo'log]; exact hlogM)
  have hMlo : max N1 1 ≤ W.lo :=
    (Real.log_le_log_iff hMpos hlo0).1 (by linarith)
  have hFn := hN1 W.lo ((le_max_left _ _).trans hMlo)
  have hFy := hN1 (Wy W).lo ((le_max_left _ _).trans hMlo')
  have hlo'1 : 1 ≤ (Wy W).lo := hM1.trans hMlo'
  have hQ' : 1 ≤ Qs (Wy W).lo := Real.one_le_rpow hlo'1 (by norm_num)
  have hQ'0 : 0 ≤ Qs (Wy W).lo := by linarith
  have hup : ∀ lo : ℝ, 1 ≤ lo → lo ^ (-(0.4 : ℝ)) ≤ 1 := fun lo h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hupn := hup W.lo hlo1
  have hupy := hup (Wy W).lo hlo'1
  have hFnB : ∀ x, Real.log W.lo + 1 ≤ x → 0 ≤ Fb (Qs W.lo) x ∧ Fb (Qs W.lo) x ≤ 2 := fun x hx =>
    ⟨(hFn x hx).1, by linarith [(hFn x hx).2.1]⟩
  have hFyB : ∀ x, Real.log (Wy W).lo + 1 ≤ x → 0 ≤ Fb (Qs (Wy W).lo) x ∧ Fb (Qs (Wy W).lo) x ≤ 2 :=
    fun x hx => ⟨(hFy x hx).1, by linarith [(hFy x hx).2.1]⟩
  have hFnL : ∀ x x', Real.log W.lo + 1 ≤ x → Real.log W.lo + 1 ≤ x' →
      |Fb (Qs W.lo) x - Fb (Qs W.lo) x'| ≤ 4 * Qs W.lo * |x - x'| :=
    fun x x' hx hx' => (hFn x hx).2.2 x' hx'
  have hFyL : ∀ x x', Real.log (Wy W).lo + 1 ≤ x → Real.log (Wy W).lo + 1 ≤ x' →
      |Fb (Qs (Wy W).lo) x - Fb (Qs (Wy W).lo) x'| ≤ 4 * Qs (Wy W).lo * |x - x'| :=
    fun x x' hx hx' => (hFy x hx).2.2 x' hx'
  -- the window limits of `dq`
  unfold dq
  set a := Real.log W.lo - ell W + 3 with ha
  set b := Real.log W.hi - ell W - 3 - 2 * Lt W τ with hb
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  have hab : b - a = Xlen W τ := by
    rw [ha, hb, hXdef, Win.len, Real.log_div (lt_trans hlo0 hW.lo_lt).ne' hlo0.ne', hell]
    ring
  have hw0 : 0 ≤ u' - u := sub_nonneg.2 huu
  have hwb : a + (u' - u) ≤ b := by
    have := hu.1
    have := hu'.2
    linarith
  -- arguments stay in the regions where `F̄_n` and `F̄_y` are bounded and Lipschitz
  have hAr : ∀ z, a ≤ z → Real.log W.lo + 1 ≤ z + u := fun z hz => by
    have := hu.1
    linarith [hell, ha]
  have hBr : ∀ z, a ≤ z → Real.log (Wy W).lo + 1 ≤ z := fun z hz => by
    linarith [hlo'log, hell, ha]
  -- the integral over `[a, b]` with `u' = u + w`, after `x ↦ z - w`: `F̄_y` is evaluated on `[a, b]`
  set K : ℝ → ℝ := fun z => |Fb (Qs W.lo) (z + u) - Fb (Qs (Wy W).lo) (z - (u' - u))| with hK_def
  set J : ℝ → ℝ := fun z => |Fb (Qs W.lo) (z + u) - Fb (Qs (Wy W).lo) z| with hJ_def
  have hIu' : (∫ x in a..b, |Fb (Qs W.lo) (x + u') - Fb (Qs (Wy W).lo) x|)
      = ∫ z in (a + (u' - u))..(b + (u' - u)), K z := by
    rw [← intervalIntegral.integral_comp_add_right K (u' - u)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hK_def]
    rw [show x + (u' - u) + u = x + u' by ring, show x + (u' - u) - (u' - u) = x by ring]
  have hKc : ContinuousOn K (Set.Icc (a + (u' - u)) (b + (u' - u))) := by
    refine continuousOn_of_lip (C := 4 * Qs W.lo + 4 * Qs (Wy W).lo) ?_
    intro z hz z' hz'
    simp only [hK_def]
    have hA := hFnL (z + u) (z' + u) (hAr z (by linarith [hz.1])) (hAr z' (by linarith [hz'.1]))
    have hB := hFyL (z - (u' - u)) (z' - (u' - u))
      (hBr _ (by linarith [hz.1])) (hBr _ (by linarith [hz'.1]))
    rw [show z + u - (z' + u) = z - z' by ring] at hA
    rw [show z - (u' - u) - (z' - (u' - u)) = z - z' by ring] at hB
    refine (abs_abs_sub_le hA hB).trans (le_of_eq ?_)
    ring
  have hJc : ContinuousOn J (Set.Icc a b) := by
    refine continuousOn_of_lip (C := 4 * Qs W.lo + 4 * Qs (Wy W).lo) ?_
    intro z hz z' hz'
    simp only [hJ_def]
    have hA := hFnL (z + u) (z' + u) (hAr z hz.1) (hAr z' hz'.1)
    have hB := hFyL z z' (hBr z hz.1) (hBr z' hz'.1)
    rw [show z + u - (z' + u) = z - z' by ring] at hA
    refine (abs_abs_sub_le hA hB).trans (le_of_eq ?_)
    ring
  have hKJ : ∀ z ∈ Set.Icc (a + (u' - u)) b, |K z - J z| ≤ 4 * Qs (Wy W).lo * (u' - u) := by
    intro z hz
    simp only [hK_def, hJ_def]
    have h1 := abs_abs_sub_le_self (A := Fb (Qs W.lo) (z + u))
      (B := Fb (Qs (Wy W).lo) (z - (u' - u))) (C := Fb (Qs (Wy W).lo) z)
    have h2 := hFyL (z - (u' - u)) z (hBr _ (by linarith [hz.1])) (hBr z (by linarith [hz.1]))
    rw [show z - (u' - u) - z = -(u' - u) by ring, abs_neg, abs_of_nonneg hw0] at h2
    exact h1.trans h2
  have hKb : ∀ z ∈ Set.Icc b (b + (u' - u)), |K z| ≤ 2 := by
    intro z hz
    simp only [hK_def]
    have hA := hFnB (z + u) (hAr z (by linarith [hz.1]))
    have hB := hFyB (z - (u' - u)) (hBr _ (by linarith [hz.1]))
    rw [abs_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  have hJb : ∀ z ∈ Set.Icc a (a + (u' - u)), |J z| ≤ 2 := by
    intro z hz
    simp only [hJ_def]
    have hA := hFnB (z + u) (hAr z hz.1)
    have hB := hFyB z (hBr z hz.1)
    rw [abs_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  have hbound := shift_bound hw0 hwb (mul_nonneg (by linarith) hw0) hKc hJc hKJ hKb hJb
  have key : |(∫ x in a..b, |Fb (Qs W.lo) (x + u) - Fb (Qs (Wy W).lo) x|) -
      (∫ x in a..b, |Fb (Qs W.lo) (x + u') - Fb (Qs (Wy W).lo) x|)| ≤
      4 * Qs (Wy W).lo * (u' - u) * (b - a) + 2 * 2 * (u' - u) := by
    rw [hIu', abs_sub_comm]
    exact hbound
  rw [hab] at key
  have habs : |u - u'| = u' - u := by rw [abs_sub_comm]; exact abs_of_nonneg hw0
  have hQX : 1 ≤ Qs (Wy W).lo * Xlen W τ := by nlinarith
  have hw_le : u' - u ≤ (u' - u) * (Qs (Wy W).lo * Xlen W τ) := le_mul_of_one_le_right hw0 hQX
  rw [← sub_div, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos, habs]
  nlinarith [key, hw_le]

end E424
