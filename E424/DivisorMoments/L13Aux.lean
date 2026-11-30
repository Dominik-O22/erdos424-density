module

public import E424.Defs

@[expose] public section

/-!
# Auxiliary lemmas for L13

Exact count of an arithmetic progression in a real interval, as a floor difference.
-/

set_option linter.style.header false
open MeasureTheory

namespace E424
namespace L13Aux

section Count
open Finset

/-- The integers `m` in `(lo, x]` with `m ≡ r mod D` are counted by a floor difference. -/
theorem count_eq_floor {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    (∑ m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) : ℝ) =
      ((⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋ : ℤ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : 0 ≤ x := hlo.trans hx
  -- integers `k` with `lo < r + D k ≤ x`, parametrised by `k ∈ (q, p]`
  have key : ∀ k : ℤ, (lo < (r : ℝ) + D * k ∧ (r : ℝ) + D * k ≤ x) ↔
      (⌊(lo - r) / D⌋ < k ∧ k ≤ ⌊(x - r) / D⌋) := by
    intro k
    rw [Int.floor_lt, Int.le_floor, div_lt_iff₀ hD', le_div_iff₀ hD']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmem : ∀ m : ℕ, m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊ ↔ lo < m ∧ (m : ℝ) ≤ x := by
    intro m
    rw [mem_Ioc, Nat.floor_lt hlo, Nat.le_floor_iff hx0]
  have hfilt : ∑ m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) =
      ((Ioc ⌊lo⌋₊ ⌊x⌋₊).filter (fun m => m ≡ r [MOD D])).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ind]
    split_ifs <;> simp
  have hle : ⌊(lo - r) / D⌋ ≤ ⌊(x - r) / D⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hD'.le)
  -- the cast of `(r + D k).toNat` when `r + D k ≥ 0`
  have hcast : ∀ k : ℤ, 0 ≤ (r : ℤ) + D * k → (((r : ℤ) + D * k).toNat : ℝ) = (r : ℝ) + D * k := by
    intro k hk
    have h2 : (((r : ℤ) + D * k).toNat : ℤ) = (r : ℤ) + D * k := Int.toNat_of_nonneg hk
    exact_mod_cast h2
  have hnn : ∀ k : ℤ, ⌊(lo - r) / D⌋ < k → 0 ≤ (r : ℤ) + D * k := by
    intro k hk
    have h1 : (lo - r) / D < (k : ℝ) := Int.floor_lt.mp hk
    rw [div_lt_iff₀ hD'] at h1
    have : (0 : ℝ) ≤ (r : ℝ) + D * k := by linarith
    exact_mod_cast this
  have hcard : (Ioc ⌊(lo - r) / D⌋ ⌊(x - r) / D⌋).card =
      ((Ioc ⌊lo⌋₊ ⌊x⌋₊).filter (fun m => m ≡ r [MOD D])).card := by
    refine Finset.card_nbij (fun k : ℤ => ((r : ℤ) + D * k).toNat) ?_ ?_ ?_
    · -- maps into the naturals of `(lo, x]` in the class
      intro k hk
      have hk' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)
      have hkey := (key k).mpr hk'
      have h0 := hnn k hk'.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hmem _).mpr ?_, ?_⟩)
      · rw [hcast k h0]; exact hkey
      · exact Nat.modEq_iff_dvd.mpr ⟨-k, by rw [Int.toNat_of_nonneg h0]; ring⟩
    · -- injective
      intro k hk k' hk' heq
      have hk1 := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)
      have hk2 := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk')
      have heq' : ((r : ℤ) + D * k).toNat = ((r : ℤ) + D * k').toNat := heq
      have e1 := hcast k (hnn k hk1.1)
      have e2 := hcast k' (hnn k' hk2.1)
      rw [heq'] at e1
      have h3 : (D : ℝ) * k = D * k' := by linarith
      have h4 : (k : ℝ) = k' := mul_left_cancel₀ hD'.ne' h3
      exact_mod_cast h4
    · -- surjective
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp hm2
      have hmz : (r : ℤ) + D * (-c) = (m : ℤ) := by linarith
      have hmR : (r : ℝ) + D * ((-c : ℤ) : ℝ) = m := by
        have h := congrArg (Int.cast (R := ℝ)) hmz
        push_cast at h ⊢
        linarith
      obtain ⟨hl, hu⟩ := (hmem m).mp hm1
      refine ⟨-c, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ?_), ?_⟩
      · exact (key (-c)).mp ⟨by rw [hmR]; exact hl, by rw [hmR]; exact hu⟩
      · show ((r : ℤ) + D * (-c)).toNat = m
        rw [hmz]
        exact Int.toNat_natCast m
  rw [hfilt, ← hcard, Int.card_Ioc]
  have : ((⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋).toNat : ℤ) = ⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋ :=
    Int.toNat_of_nonneg (by linarith)
  exact_mod_cast this

end Count

/-- The count minus its expected value `(x - lo) / D` is at most one in absolute value. -/
theorem count_sub_le {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    |(∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) : ℝ) - (x - lo) / D| ≤ 1 := by
  rw [count_eq_floor hlo hx hD r]
  have hsplit : (x - lo) / D = (x - r) / D - (lo - r) / D := by ring
  rw [hsplit, abs_le]
  push_cast
  have h1 := Int.floor_le ((x - r) / D)
  have h2 := Int.lt_floor_add_one ((x - r) / D)
  have h3 := Int.floor_le ((lo - r) / D)
  have h4 := Int.lt_floor_add_one ((lo - r) / D)
  constructor <;> linarith

/-- `x⁻¹ ^ 2` is continuous on `[lo, hi]` for `0 < lo`. -/
theorem cont_inv_sq {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => x⁻¹ ^ 2) (Set.Icc lo hi) :=
  ((continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne').pow 2)

theorem integrable_inv_sq {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    IntervalIntegrable (fun x : ℝ => x⁻¹ ^ 2) volume lo hi :=
  (cont_inv_sq hlo).intervalIntegrable_of_Icc hhi

/-- `∫ x⁻¹ ^ 2 = a⁻¹ - b⁻¹` on `[a, b]`. -/
theorem integral_inv_sq_eval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ ^ 2 = a⁻¹ - b⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : (fun x : ℝ => x⁻¹ ^ 2) = fun x : ℝ => x ^ (-2 : ℤ) := by
    funext x; simp [zpow_neg, inv_pow]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := Set.notMem_uIcc_of_lt ha hb
  rw [hc, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  ring

/-- One step of the step-function integral: `∫_lo^hi 1[m ≤ x] x⁻² dx = m⁻¹ - hi⁻¹`. -/
theorem term_integral {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {m : ℕ} (hm1 : lo < m)
    (hm2 : (m : ℝ) ≤ hi) :
    ∫ x in lo..hi, (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2 = (m : ℝ)⁻¹ - hi⁻¹ := by
  have hm0 : (0 : ℝ) < m := lt_trans hlo hm1
  have hfun : (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) =
      (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) := by
    funext x
    by_cases h : (m : ℝ) ≤ x <;> simp [h]
  rw [hfun, intervalIntegral.integral_of_le hhi,
    MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioc lo hi ∩ Set.Ici (m : ℝ) = Set.Icc (m : ℝ) hi := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hm1 h1, h2⟩, h1⟩
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm2]
  exact integral_inv_sq_eval hm0 hm2

/-- Sum over `P` of step-function integrals, with the weights `k m`. -/
theorem integral_sum_identity {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ)
    (hP : ∀ m ∈ P, lo < m ∧ (m : ℝ) ≤ hi) (k : ℕ → ℝ) :
    ∫ x in lo..hi, (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2 =
      ∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹) := by
  have hfun : (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2) =
      fun x => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hterm_int : ∀ m ∈ P, IntervalIntegrable
      (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) volume lo hi := by
    intro m _
    have hfn : (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) =
        (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) := by
      funext x
      by_cases h : (m : ℝ) ≤ x <;> simp [h]
    rw [hfn, intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    exact ((cont_inv_sq hlo).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      measurableSet_Ici
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_const_mul, term_integral hlo hhi (hP m hm).1 (hP m hm).2]
  · intro m hm
    exact (hterm_int m hm).const_mul _

/-- `x⁻¹` is continuous on `[lo, hi]` for `0 < lo`. -/
theorem cont_inv {lo hi : ℝ} (hlo : 0 < lo) : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc lo hi) :=
  continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne'

/-- `P`-sums of the step function restricted to `[lo, x]` count `(lo, x]`. -/
theorem sum_ite_eq_count {lo x hi : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) (hxhi : x ≤ hi) (k : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊x⌋₊, k m := by
  have hx0 : 0 ≤ x := hlo.trans hx
  have h1 : ∀ m, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0) = if (m : ℝ) ≤ x then k m else 0 := by
    intro m; split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (Nat.le_floor_iff hx0).mpr h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.trans (Nat.floor_mono hxhi)⟩, (Nat.le_floor_iff hx0).mp h2⟩

theorem sum_integrable {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ) (k : ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2)
      volume lo hi := by
  have hfun : (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2) =
      fun x => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hterm : ∀ m : ℕ, IntervalIntegrable
      (fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) volume lo hi := by
    intro m
    have hfn : (fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) =
        fun x => k m * (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) x := by
      funext x
      by_cases h : (m : ℝ) ≤ x <;> simp [h]
    rw [hfn, intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    have hind : IntegrableOn ((Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2)) (Set.Ioc lo hi) :=
      ((cont_inv_sq hlo).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        measurableSet_Ici
    exact hind.const_mul (k m)
  have hfun2 : (fun x : ℝ => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) =
      ∑ m ∈ P, fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    simp [Finset.sum_apply]
  rw [hfun, hfun2]
  exact IntervalIntegrable.sum P (fun m _ => hterm m)

/-- `∫_lo^hi (x - lo) / D * x⁻² dx = (log (hi / lo) + lo / hi - 1) / D`. -/
theorem integral_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
    ∫ x in lo..hi, (x - lo) / D * x⁻¹ ^ 2 = (Real.log (hi / lo) + lo / hi - 1) / D := by
  have hhi0 : 0 < hi := lt_of_lt_of_le hlo hhi
  have hpt : Set.EqOn (fun x : ℝ => (x - lo) / D * x⁻¹ ^ 2)
      (fun x : ℝ => (1 / D) * x⁻¹ - (lo / D) * x⁻¹ ^ 2) (Set.uIcc lo hi) := by
    intro x hx
    rw [Set.uIcc_of_le hhi] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hlo hx.1).ne'
    field_simp
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume lo hi :=
    (cont_inv hlo).intervalIntegrable_of_Icc hhi
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub (hinv.const_mul _)
    ((integrable_inv_sq hlo hhi).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hlo hhi0, integral_inv_sq_eval hlo hhi]
  field_simp
  ring

theorem integrable_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - lo) / D * x⁻¹ ^ 2) volume lo hi :=
  have hc1 : ContinuousOn (fun x : ℝ => (x - lo) / D) (Set.Icc lo hi) :=
    ((continuous_id.sub continuous_const).div_const D).continuousOn
  (hc1.mul (cont_inv_sq hlo)).intervalIntegrable_of_Icc hhi

/-- The sharp bound: the window sum of the residue indicator against `log (hi/lo) / D`. -/
theorem main_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    |(∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, ind (n ≡ r [MOD D]) / n) - Real.log (hi / lo) / D| ≤ 1 / lo := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hhi0 : 0 < hi := lt_of_lt_of_le hlo hhi
  set P := Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ with hPdef
  set k : ℕ → ℝ := fun n => ind (n ≡ r [MOD D]) with hkdef
  have hP : ∀ m ∈ P, lo < m ∧ (m : ℝ) ≤ hi := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hlo.le).mp h1, (Nat.le_floor_iff hhi0.le).mp h2⟩
  set F : ℝ → ℝ := fun x => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) - (x - lo) / D
    with hFdef
  have hFbd : ∀ x ∈ Set.Icc lo hi, |F x| ≤ 1 := by
    intro x hx
    show |(∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) - (x - lo) / D| ≤ 1
    rw [sum_ite_eq_count hlo.le hx.1 hx.2 k]
    exact count_sub_le hlo.le hx.1 hD r
  have hN : ∑ m ∈ P, k m * (if (m : ℝ) ≤ hi then (1 : ℝ) else 0) = ∑ m ∈ P, k m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (hP m hm).2, mul_one]
  have hI := integral_sum_identity hlo hhi P hP k
  have hIint := sum_integrable hlo hhi P k
  have hTint := integrable_T hlo hhi D
  have hFint : ∫ x in lo..hi, F x * x⁻¹ ^ 2 =
      (∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹)) - (Real.log (hi / lo) + lo / hi - 1) / D := by
    have hfun : (fun x : ℝ => F x * x⁻¹ ^ 2) =
        fun x => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2 -
          (x - lo) / D * x⁻¹ ^ 2 := by
      funext x
      simp only [hFdef]
      ring
    rw [hfun, intervalIntegral.integral_sub hIint hTint, hI, integral_T hlo hhi D]
  have hFbound : |∫ x in lo..hi, F x * x⁻¹ ^ 2| ≤ lo⁻¹ - hi⁻¹ := by
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc lo hi →
        ‖F t * t⁻¹ ^ 2‖ ≤ (fun x : ℝ => x⁻¹ ^ 2) t := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hb := hFbd t ⟨ht.1.le, ht.2⟩
      have hnn : (0 : ℝ) ≤ t⁻¹ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn hb
    have h := intervalIntegral.norm_integral_le_of_norm_le hhi hae (integrable_inv_sq hlo hhi)
    rw [integral_inv_sq_eval hlo hhi, Real.norm_eq_abs] at h
    exact h
  have hsum_eq : ∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹) =
      (∑ m ∈ P, k m / m) - (∑ m ∈ P, k m) * hi⁻¹ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hcountF : ∑ m ∈ P, k m = F hi + (hi - lo) / D := by
    have hFhi : F hi = (∑ m ∈ P, k m * (if (m : ℝ) ≤ hi then (1 : ℝ) else 0)) - (hi - lo) / D := rfl
    rw [hN] at hFhi
    linarith
  have hid : (hi - lo) / D * hi⁻¹ + (Real.log (hi / lo) + lo / hi - 1) / D =
      Real.log (hi / lo) / D := by
    field_simp
    ring
  have key : (∑ m ∈ P, k m / m) - Real.log (hi / lo) / D = (∫ x in lo..hi, F x * x⁻¹ ^ 2) + F hi * hi⁻¹ := by
    linear_combination -hFint - hsum_eq + hi⁻¹ * hcountF + hid
  show |(∑ m ∈ P, k m / m) - Real.log (hi / lo) / D| ≤ 1 / lo
  rw [key]
  have hFh : |F hi * hi⁻¹| ≤ hi⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hhi0)]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hhi0.le) (hFbd hi ⟨hhi, le_rfl⟩)
  calc |(∫ x in lo..hi, F x * x⁻¹ ^ 2) + F hi * hi⁻¹|
      ≤ |∫ x in lo..hi, F x * x⁻¹ ^ 2| + |F hi * hi⁻¹| := abs_add_le _ _
    _ ≤ (lo⁻¹ - hi⁻¹) + hi⁻¹ := add_le_add hFbound hFh
    _ = 1 / lo := by ring

end L13Aux
end E424
