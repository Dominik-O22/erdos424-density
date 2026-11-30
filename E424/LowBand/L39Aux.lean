module

public import E424.LowBand.Defs

@[expose] public section

/-!
# Section 9: helpers for Lemma 39

`Fb` is continuous and bounded on the ranges where `rhoq` and `dq` evaluate it. `rhoq` is a
pseudo-metric on `[0, L]`, and `rhoq_le_dq` compares it with `dq` at two points of `U`, up to an
edge term `164 (L + 1) / Xlen`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `0 ≤ F̄ ≤ 41` where `Q ≤ e^x`, from the triangle-kernel bounds of Lemma 35. -/
theorem fb_bounds {Q x : ℝ} (hQ : 100 ≤ Q) (hx : 40 * Q ≤ Real.exp x) :
    0 ≤ Fb Q x ∧ Fb Q x ≤ 41 := by
  have h := Sm35.Fb_le (by linarith : (10 : ℝ) ≤ Q) (by linarith : Q ≤ Real.exp x)
  have hle : 40 * Q / Real.exp x ≤ 40 := by
    rw [div_le_iff₀ (Real.exp_pos x)]; linarith
  exact ⟨Sm35.Fb_nonneg (by linarith) x, by linarith⟩

/-- `F̄` is continuous on the set where `40 Q ≤ e^t`, by the Lipschitz bound of Lemma 35. -/
theorem fb_contOn {Q : ℝ} (hQ : 100 ≤ Q) : ContinuousOn (Fb Q) {t | 40 * Q ≤ Real.exp t} := by
  have hL : LipschitzOnWith (Real.toNNReal (4 * Q)) (Fb Q) {t | 40 * Q ≤ Real.exp t} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    exact Sm35.Fb_lip hQ hx hy
  exact hL.continuousOn

/-- `z ↦ F̄ (g z)` is continuous on `s` when every `g z` lies in the Lipschitz range. -/
theorem fb_comp_contOn {Q : ℝ} (hQ : 100 ≤ Q) {s : Set ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (hdom : ∀ z ∈ s, 40 * Q ≤ Real.exp (g z)) : ContinuousOn (fun z => Fb Q (g z)) s :=
  (fb_contOn hQ).comp hg fun z hz => hdom z hz

/-- Shifting the integration variable by `s` moves the endpoints by `s`. The integrand is bounded
by `M` on `[a - |s|, b + |s|]`, so the two integrals differ by at most `2 M |s|`. -/
theorem sliver {f : ℝ → ℝ} {a b s M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc (a - |s|) (b + |s|)))
    (hM : ∀ t ∈ Set.Icc (a - |s|) (b + |s|), |f t| ≤ M) :
    |(∫ t in (a + s)..(b + s), f t) - ∫ t in a..b, f t| ≤ 2 * M * |s| := by
  set I := Set.Icc (a - |s|) (b + |s|) with hI
  have hs1 : -|s| ≤ s := neg_abs_le s
  have hs2 : s ≤ |s| := le_abs_self s
  have hmem : ∀ p ∈ ({a, b, a + s, b + s} : Set ℝ), p ∈ I := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [hI, Set.mem_Icc] <;> constructor <;> linarith [abs_nonneg s]
  have hint : ∀ p ∈ ({a, b, a + s, b + s} : Set ℝ), ∀ q ∈ ({a, b, a + s, b + s} : Set ℝ),
      IntervalIntegrable f volume p q := fun p hp q hq =>
    (hc.mono (Set.uIcc_subset_Icc (hmem p hp) (hmem q hq))).intervalIntegrable (μ := volume)
  have ia : IntervalIntegrable f volume a (b + s) := hint a (by simp) (b + s) (by simp)
  have iaa : IntervalIntegrable f volume a (a + s) := hint a (by simp) (a + s) (by simp)
  have iab : IntervalIntegrable f volume a b := hint a (by simp) b (by simp)
  have e1 : (∫ t in a..(b + s), f t) - ∫ t in a..(a + s), f t = ∫ t in (a + s)..(b + s), f t :=
    intervalIntegral.integral_interval_sub_left ia iaa
  have e2 : (∫ t in a..(b + s), f t) - ∫ t in a..b, f t = ∫ t in b..(b + s), f t :=
    intervalIntegral.integral_interval_sub_left ia iab
  have hb : ‖∫ t in b..(b + s), f t‖ ≤ M * |s| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b + s) (C := M)
      fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x (Set.uIcc_subset_Icc (hmem b (by simp)) (hmem (b + s) (by simp))
          (Set.uIoc_subset_uIcc hx))
    rwa [show b + s - b = s by ring] at this
  have ha : ‖∫ t in a..(a + s), f t‖ ≤ M * |s| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + s) (C := M)
      fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x (Set.uIcc_subset_Icc (hmem a (by simp)) (hmem (a + s) (by simp))
          (Set.uIoc_subset_uIcc hx))
    rwa [show a + s - a = s by ring] at this
  rw [Real.norm_eq_abs] at hb ha
  have hM0 : 0 ≤ M := by
    have := hM a (by simp only [hI, Set.mem_Icc]; constructor <;> linarith [abs_nonneg s])
    exact (abs_nonneg _).trans this
  have hb' := abs_le.1 hb
  have ha' := abs_le.1 ha
  have key : (∫ t in (a + s)..(b + s), f t) - ∫ t in a..b, f t
      = (∫ t in b..(b + s), f t) - ∫ t in a..(a + s), f t := by linarith
  rw [key, abs_le]
  constructor <;> linarith

/-- `Xlen` as the difference of the two integration endpoints of `rhoq`. -/
theorem Xlen_eq (W : Win) (τ : ℝ) (hlo : 0 < W.lo) (hhi : 0 < W.hi) :
    Xlen W τ = (Real.log W.hi - 3 - 2 * Lt W τ) - (Real.log W.lo + 3) := by
  simp only [Xlen, Win.len]
  rw [Real.log_div hhi.ne' hlo.ne']
  ring

/-- `rhoq` is symmetric. -/
theorem rhoq_symm (W : Win) (τ x y : ℝ) : rhoq W τ x y = rhoq W τ y x := by
  unfold rhoq
  congr 1
  exact intervalIntegral.integral_congr fun z _ => abs_sub_comm _ _

/-- Continuous on `[[a, b]]` gives interval integrability for the volume. -/
theorem ii_of_contOn {u : ℝ → ℝ} {a b : ℝ} (h : ContinuousOn u (Set.uIcc a b)) :
    IntervalIntegrable u volume a b :=
  h.intervalIntegrable

/-- Continuity of the `z`-integrands of `rhoq` on its integration range. -/
theorem rhoq_cont (W : Win) (τ : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hX : 0 < Xlen W τ)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ)) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ContinuousOn (fun z => |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by
    have := Xlen_eq W τ hlo0 hhi0
    linarith
  have hGd : ∀ t, Real.log W.lo + 1 - Lt W τ ≤ t → 40 * Qs W.lo ≤ Real.exp t :=
    fun t ht => hG.trans (Real.exp_le_exp.2 ht)
  have hcont : ∀ w : ℝ, 0 ≤ w → ContinuousOn (fun z => Fb (Qs W.lo) (z + w))
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) := by
    intro w hw
    refine fb_comp_contOn hQ (continuous_add_const w).continuousOn fun t ht => ?_
    rw [Set.uIcc_of_le hzab] at ht
    exact hGd (t + w) (by linarith [ht.1])
  exact continuous_abs.comp_continuousOn ((hcont x hx).sub (hcont y hy))

/-- Triangle inequality for `rhoq` at `x, y, z ≥ 0`: pointwise, then integrate. -/
theorem rhoq_tri (W : Win) (τ x y z : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hX : 0 < Xlen W τ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ)) :
    rhoq W τ x z ≤ rhoq W τ x y + rhoq W τ y z := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by
    have := Xlen_eq W τ hlo0 hhi0; linarith
  unfold rhoq
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hX.le
  have hpt : ∀ t ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + z)| ≤
        |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + y)| + |Fb (Qs W.lo) (t + y) - Fb (Qs W.lo) (t + z)| :=
    fun t _ => abs_sub_le _ _ _
  have i1 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + z)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x z hx hz)
  have i2 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + y)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x y hx hy)
  have i3 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + y) - Fb (Qs W.lo) (t + z)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG y z hy hz)
  have hI := intervalIntegral.integral_mono_on hzab i1 (i2.add i3) (fun t ht => hpt t ht)
  rw [intervalIntegral.integral_add i2 i3] at hI
  exact hI

/-- Comparison of `rhoq` with `dq`: for `x - y = u - u'` with `u, u' ∈ U`, the `z`-window of
`rhoq` is the `d`-window shifted by `s = ell + (y - u')`, so the two differ by the sliver `164 |s|`. -/
theorem rhoq_le_dq (W : Win) (τ x y u u' : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hQ' : 100 ≤ Qs (Wy W).lo)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ))
    (hH : 40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ))
    (hX : 0 < Xlen W τ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyL : y ≤ Lt W τ) (hxy : x - y = u - u')
    (hu : ell W - 1 ≤ u ∧ u ≤ ell W + Lt W τ + 1) (hu' : ell W - 1 ≤ u' ∧ u' ≤ ell W + Lt W τ + 1) :
    rhoq W τ x y ≤ dq W τ u + dq W τ u' + 164 * (Lt W τ + 1) / Xlen W τ := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hXe := Xlen_eq W τ hlo0 hhi0
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by linarith
  have hdab : Real.log W.lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 - 2 * Lt W τ := by linarith
  have hsL : |ell W + (y - u')| ≤ Lt W τ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hGd : ∀ t, Real.log W.lo + 1 - Lt W τ ≤ t → 40 * Qs W.lo ≤ Real.exp t :=
    fun t ht => hG.trans (Real.exp_le_exp.2 ht)
  have hHd : ∀ t, Real.log W.lo - ell W + 2 - Lt W τ ≤ t → 40 * Qs (Wy W).lo ≤ Real.exp t :=
    fun t ht => hH.trans (Real.exp_le_exp.2 ht)
  -- the sliver interval `I` and the domains of `F̄` on it
  have hIG : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|), 40 * Qs W.lo ≤ Real.exp (t + u₀) :=
    fun u₀ hu₀ t ht => hGd _ (by linarith [ht.1, hsL, hu₀])
  have hIH : ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|), 40 * Qs (Wy W).lo ≤ Real.exp t :=
    fun t ht => hHd _ (by linarith [ht.1, hsL])
  -- `F̄` differences on the sliver interval, with the domain facts above
  have hA : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ContinuousOn (fun t => |Fb (Qs W.lo) (t + u₀) - Fb (Qs (Wy W).lo) t|)
      (Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
        (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|)) := fun u₀ hu₀ =>
    continuous_abs.comp_continuousOn
      ((fb_comp_contOn hQ (continuous_add_const u₀).continuousOn (hIG u₀ hu₀)).sub
        ((fb_contOn hQ').mono fun t ht => hIH t ht))
  have hbd : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|),
      |Fb (Qs W.lo) (t + u₀) - Fb (Qs (Wy W).lo) t| ≤ 41 := by
    intro u₀ hu₀ t ht
    obtain ⟨g0, g1⟩ := fb_bounds hQ (hIG u₀ hu₀ t ht)
    obtain ⟨h0, h1⟩ := fb_bounds hQ' (hIH t ht)
    rw [abs_le]; constructor <;> linarith
  -- the two slivers
  have hS1 := sliver (a := Real.log W.lo - ell W + 3) (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ)
    (s := ell W + (y - u')) (M := 41) (f := fun t => |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|)
    hdab (hA u hu.1) (fun t ht => (abs_abs _).le.trans (hbd u hu.1 t ht))
  have hS2 := sliver (a := Real.log W.lo - ell W + 3) (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ)
    (s := ell W + (y - u')) (M := 41) (f := fun t => |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|)
    hdab (hA u' hu'.1) (fun t ht => (abs_abs _).le.trans (hbd u' hu'.1 t ht))
  beta_reduce at hS1 hS2
  have ea : Real.log W.lo - ell W + 3 + (ell W + (y - u')) = Real.log W.lo + 3 + (y - u') := by ring
  have eb : Real.log W.hi - ell W - 3 - 2 * Lt W τ + (ell W + (y - u'))
      = Real.log W.hi - 3 - 2 * Lt W τ + (y - u') := by ring
  rw [ea, eb] at hS1 hS2
  have hab1 := abs_le.1 hS1
  have hab2 := abs_le.1 hS2
  -- the `z`-window maps into the sliver interval under `z ↦ z + (y - u')`
  have hzI : Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)
      = Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) := Set.uIcc_of_le hzab
  have hmapsto : Set.MapsTo (fun z => z + (y - u'))
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ))
      (Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
        (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|)) := by
    intro z hz
    rw [hzI] at hz
    constructor
    · linarith [hz.1, neg_abs_le (ell W + (y - u'))]
    · linarith [hz.2, le_abs_self (ell W + (y - u'))]
  have hF1z : ContinuousOn (fun z => |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) :=
    (hA u hu.1).comp (continuous_add_const (y - u')).continuousOn hmapsto
  have hF2z : ContinuousOn (fun z => |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) :=
    (hA u' hu'.1).comp (continuous_add_const (y - u')).continuousOn hmapsto
  -- pointwise: `|G(z+x) - G(z+y)| ≤ |G(p+u) - H p| + |G(p+u') - H p|` with `p = z + (y - u')`
  have hpt : ∀ z ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)| ≤
        |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))| +
        |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))| := by
    intro z _
    have e1 : z + (y - u') + u = z + x := by linarith
    have e2 : z + (y - u') + u' = z + y := by ring
    rw [e1, e2]
    have h1 := abs_sub_le (Fb (Qs W.lo) (z + x)) (Fb (Qs (Wy W).lo) (z + (y - u'))) (Fb (Qs W.lo) (z + y))
    rw [abs_sub_comm (Fb (Qs (Wy W).lo) (z + (y - u'))) (Fb (Qs W.lo) (z + y))] at h1
    exact h1
  have hmono := intervalIntegral.integral_mono_on hzab
    (ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x y hx hy))
    (g := fun z => |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))| +
        |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))|)
    (ii_of_contOn (hF1z.add hF2z)) (fun z hz => hpt z hz)
  rw [intervalIntegral.integral_add (ii_of_contOn hF1z) (ii_of_contOn hF2z)] at hmono
  -- change variables `z ↦ z + (y - u')` in both pieces
  have cv1 := intervalIntegral.integral_comp_add_right
    (fun t => |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|) (y - u')
    (a := Real.log W.lo + 3) (b := Real.log W.hi - 3 - 2 * Lt W τ)
  have cv2 := intervalIntegral.integral_comp_add_right
    (fun t => |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|) (y - u')
    (a := Real.log W.lo + 3) (b := Real.log W.hi - 3 - 2 * Lt W τ)
  beta_reduce at cv1 cv2
  rw [cv1, cv2] at hmono
  have hdq1 : (∫ t in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|) = Xlen W τ * dq W τ u := by
    unfold dq; field_simp
  have hdq2 : (∫ t in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|) = Xlen W τ * dq W τ u' := by
    unfold dq; field_simp
  have hN : (∫ z in (Real.log W.lo + 3)..(Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)|)
      ≤ Xlen W τ * dq W τ u + Xlen W τ * dq W τ u' + 164 * (Lt W τ + 1) := by
    linarith [hab1.2, hab2.2, hsL, hdq1, hdq2]
  unfold rhoq
  calc _ ≤ (Xlen W τ * dq W τ u + Xlen W τ * dq W τ u' + 164 * (Lt W τ + 1)) / Xlen W τ :=
        div_le_div_of_nonneg_right hN hX.le
    _ = dq W τ u + dq W τ u' + 164 * (Lt W τ + 1) / Xlen W τ := by field_simp

end E424
