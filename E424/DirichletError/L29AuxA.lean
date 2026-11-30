module

public import E424.DirichletError.Basic
public import E424.Tools.T6

@[expose] public section

/-!
# L29, step 1: Gallagher's lemma in discrete form
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `∑_{h=1}^ℓ a (p + h)`. -/
noncomputable def Sh (a : ℕ → ℝ) (p l : ℕ) : ℝ := ∑ h ∈ Icc 1 l, a (p + h)

/-- `L` with `p ∈ (L/δ, (L+1)/δ]`. -/
noncomputable def Lp (δ : ℝ) (p : ℕ) : ℕ := ⌈δ * p⌉₊ - 1

theorem Sh_eq_Ioc (a : ℕ → ℝ) (p l : ℕ) : Sh a p l = ∑ n ∈ Ioc p (p + l), a n := by
  unfold Sh
  refine sum_bij' (fun h _ => p + h) (fun n _ => n - p) ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all <;> omega

theorem Lp_spec {δ : ℝ} {p : ℕ} (h : 0 < δ * p) : (Lp δ p : ℝ) < δ * p ∧ δ * p ≤ Lp δ p + 1 := by
  have h1 : 1 ≤ ⌈δ * p⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr h).ne'
  have h2 := Nat.ceil_lt_add_one h.le
  have h3 := Nat.le_ceil (δ * p)
  unfold Lp
  rw [Nat.cast_sub h1]; push_cast
  constructor <;> linarith

theorem exp_inv_bounds {T : ℝ} (hT : 4 ≤ T) :
    1 / T < Real.exp (1 / T) - 1 ∧ Real.exp (1 / T) - 1 ≤ 1 / T + (1 / T) ^ 2 ∧
      Real.exp (1 / T) ≤ 3 / 2 := by
  have hT0 : 0 < T := by linarith
  have h0 : 0 < 1 / T := by positivity
  have h1 : 1 / T ≤ 1 / 4 := by gcongr
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := 1 / T) (by rw [abs_of_pos h0]; linarith)
  have h3 := (abs_le.mp h2).2
  have h4 := Real.add_one_lt_exp h0.ne'
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- The step value majorising Gallagher's integrand on `[p, p+1)`. -/
noncomputable def stepC (T : ℝ) (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ j ∈ range 4, Sh a p (Lp (Real.exp (1 / T) - 1) p + j) ^ 2) / p

theorem stepC_nonneg (T : ℝ) (a : ℕ → ℝ) (p : ℕ) : 0 ≤ stepC T a p := by
  unfold stepC; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg p)

theorem gallagher_pointwise {N T : ℝ} (hN : 12 ≤ N) (hT : 4 ≤ T) (a : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0 → N < n ∧ (n : ℝ) < 4 * N) (y : ℝ) (hy : 0 < y) (s : Finset ℕ)
    (hs : ∀ n, n ∈ s ↔ n ∈ Icc 1 ⌊4 * N⌋₊ ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) :
    (∑ n ∈ s, a n) ^ 2 / y ≤
      if ⌊y⌋₊ ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ then stepC T a ⌊y⌋₊ else 0 := by
  obtain ⟨hd1, -, hphi⟩ := exp_inv_bounds hT
  set φ := Real.exp (1 / T) with hφ
  have hd0 : 0 < φ - 1 := lt_trans (by positivity) hd1
  set p := ⌊y⌋₊ with hp
  have hp1 : (p : ℝ) ≤ y := Nat.floor_le hy.le
  have hp2 : y < p + 1 := Nat.lt_floor_add_one y
  have hφy : y ≤ φ * y := by nlinarith
  have hle : p ≤ ⌊φ * y⌋₊ := Nat.floor_mono hφy
  have hsum : ∑ n ∈ s, a n = Sh a p (⌊φ * y⌋₊ - p) := by
    rw [Sh_eq_Ioc, Nat.add_sub_cancel' hle]
    refine sum_subset ?_ ?_
    · intro n hn
      obtain ⟨-, h2, h3⟩ := (hs n).mp hn
      rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)]
      exact ⟨h2, h3⟩
    · intro n hn hns
      rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)] at hn
      by_contra h
      refine hns ((hs n).mpr ⟨?_, hn⟩)
      rw [mem_Icc, Nat.le_floor_iff (by linarith)]
      refine ⟨?_, (ha n h).2.le⟩
      have : (0 : ℝ) < n := by linarith [hn.1]
      exact_mod_cast this
  rw [hsum]
  by_cases h0 : Sh a p (⌊φ * y⌋₊ - p) = 0
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    split_ifs
    · exact stepC_nonneg _ _ _
    · exact le_rfl
  · rw [Sh_eq_Ioc, Nat.add_sub_cancel' hle] at h0
    obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)] at hn
    obtain ⟨hn1, hn2⟩ := ha n hne
    have hy1 : y < 4 * N := by linarith [hn.1]
    have hy2 : N < 3 / 2 * y := by nlinarith [hn.2]
    have hmem : p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ := by
      rw [mem_Icc]
      exact ⟨Nat.ceil_le.mpr (by linarith), (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩
    rw [if_pos hmem]
    have hpos : (0 : ℝ) < p := by linarith
    obtain ⟨hL1, hL2⟩ := Lp_spec (mul_pos hd0 hpos)
    set L := Lp (φ - 1) p with hLdef
    have hA : p + L ≤ ⌊φ * y⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]; push_cast; nlinarith
    have hB : ⌊φ * y⌋₊ < p + L + 4 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; nlinarith
    have hj : ⌊φ * y⌋₊ - p = L + (⌊φ * y⌋₊ - p - L) := by omega
    unfold stepC
    rw [hj]
    have h1 : Sh a p (L + (⌊φ * y⌋₊ - p - L)) ^ 2 ≤ ∑ j ∈ range 4, Sh a p (L + j) ^ 2 :=
      single_le_sum (f := fun j => Sh a p (L + j) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (by omega))
    have h2 : 0 ≤ ∑ j ∈ range 4, Sh a p (L + j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact div_le_div₀ h2 h1 hpos hp1

/-- Gallagher's lemma, discretised. -/
theorem gallagher_disc : ∃ C > 0, ∀ N T : ℝ, 12 ≤ N → 4 ≤ T → ∀ a : ℕ → ℝ,
    (∀ n, a n ≠ 0 → N < n ∧ (n : ℝ) < 4 * N) →
    ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 ⌊4 * N⌋₊, (a n : ℂ) * nit n t‖ ^ 2 ≤
      C * T ^ 2 * ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊, stepC T a p := by
  obtain ⟨C, hC, h⟩ := T6_gallagher
  refine ⟨C, hC, fun N T hN hT a ha => ?_⟩
  refine (h T (by linarith) (Icc 1 ⌊4 * N⌋₊) (fun n => (a n : ℂ))
    fun n hn => (mem_Icc.mp hn).1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P := Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with hP
  let g : ℝ → ℝ := fun y => ∑ p ∈ P, (Set.Ico (p : ℝ) (p + 1)).indicator (fun _ => stepC T a p) y
  have hgi : ∀ p ∈ P, Integrable ((Set.Ico (p : ℝ) (p + 1)).indicator fun _ => stepC T a p) := by
    intro p _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  have hgint : ∫ y, g y = ∑ p ∈ P, stepC T a p := by
    rw [integral_finsetSum _ hgi]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const]
    simp
  have hg0 : ∀ y, 0 ≤ g y := fun y => sum_nonneg fun p _ =>
    Set.indicator_nonneg (fun _ _ => stepC_nonneg _ _ _) _
  rw [← hgint, ← integral_indicator measurableSet_Ioi]
  refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ hgi) ?_
  · exact Filter.Eventually.of_forall fun y =>
      Set.indicator_nonneg (fun y hy => div_nonneg (by positivity) (le_of_lt hy)) y
  · refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      have hy0 : 0 < y := hy
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine (gallagher_pointwise hN hT a ha y hy0 _ fun n => ?_).trans ?_
      · rw [mem_filter]
      · split_ifs with hm
        · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p : ℕ =>
            (Set.Ico (p : ℝ) (p + 1)).indicator (fun _ => stepC T a p) y)
            (fun p _ => Set.indicator_nonneg (fun _ _ => stepC_nonneg _ _ _) _) hm)
          rw [Set.indicator_of_mem]
          exact ⟨Nat.floor_le hy0.le, Nat.lt_floor_add_one y⟩
        · exact hg0 y
    · rw [Set.indicator_of_notMem hy]; exact hg0 y

end E424
