module

public import E424.HighBand.L33
public import E424.DirichletError.Basic

@[expose] public section

/-!
# Lemma 34, auxiliary: splitting over a family, and the high-band integral

`Fp_sq_le`: `F_N` is its `S`-average plus `Err`, and Cauchy-Schwarz with weights `1/s` bounds the average.
`highband_integral`: an integral over a set of `t` covered by intervals `[k, k+1)`, `k ∈ 𝒦`, is at most
twice the bound of L33 (the two parities of `k` are 1-separated classes; integrate over the shift `σ ∈ [0,1)`).
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
lemma sq_norm_add_le_two' (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-- Pointwise splitting of `F_N` over a family `S` (all `s ≥ 1`, `m_S > 0`):
`‖F_N(t)‖² ≤ 2‖Err_N^S(t)‖² + 2 m_S⁻¹ ∑_{s ∈ S} s⁻¹ ‖F_{N/s}(t)‖²`. -/
lemma Fp_sq_le (S : Finset ℕ) (hm : 0 < ms S) (hS : ∀ s ∈ S, 1 ≤ s) (N t : ℝ) :
    ‖Fp N t‖ ^ 2 ≤ 2 * ‖Err S N t‖ ^ 2 +
      2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) := by
  set X : ℂ := ((ms S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t with hX
  have hdec : Fp N t = Err S N t + X := by
    unfold Err; rw [hX]; ring
  have h1 : ‖X‖ ≤ (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ := by
    rw [hX, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (ms_nonneg S))]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_mul, norm_nit, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))]
  -- Cauchy-Schwarz (Titu form) with weights `1/s`
  have hpos : ∀ s ∈ S, 0 < 1 / (s : ℝ) := fun s hs => by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hS s hs
    positivity
  have hms : ∑ s ∈ S, (1 / (s : ℝ)) = ms S := rfl
  have hg : ∀ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
      ((1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 / (1 / (s : ℝ)) := by
    intro s hs
    have : (0 : ℝ) < 1 / (s : ℝ) := hpos s hs
    field_simp
  have titu : (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 / ms S ≤
      ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    have := Finset.sq_sum_div_le_sum_sq_div S (fun s : ℕ => (1 / (s : ℝ)) * ‖Fp (N / s) t‖)
      (g := fun s : ℕ => 1 / (s : ℝ)) hpos
    rw [hms] at this
    refine this.trans (le_of_eq (sum_congr rfl fun s hs => ?_))
    exact (hg s hs).symm
  have hq : (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 ≤
      ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    rw [div_le_iff₀ hm] at titu
    rw [mul_comm]; exact titu
  have hX2 : ‖X‖ ^ 2 ≤ (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    have hn : 0 ≤ ‖X‖ := norm_nonneg _
    have hsq : ‖X‖ ^ 2 ≤ ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 :=
      pow_le_pow_left₀ hn h1 2
    have hmsinv : (ms S)⁻¹ ^ 2 * ms S = (ms S)⁻¹ := by field_simp
    calc ‖X‖ ^ 2 ≤ (ms S)⁻¹ ^ 2 * (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 := by
          refine hsq.trans (le_of_eq ?_); ring
      _ ≤ (ms S)⁻¹ ^ 2 * (ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
          rw [show (ms S)⁻¹ ^ 2 * (ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) =
            ((ms S)⁻¹ ^ 2 * ms S) * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 by ring, hmsinv]
  have hsplit := sq_norm_add_le_two' (Err S N t) X
  rw [hdec]
  linarith

/-- Continuity of `t ↦ ‖F_N(t)‖²` and of `t ↦ ‖Err_N^S(t)‖²`. -/
lemma continuous_normsq_Fp (N : ℝ) : Continuous fun t => ‖Fp N t‖ ^ 2 :=
  (continuous_Fp N).norm.pow 2

lemma continuous_normsq_Err (S : Finset ℕ) (N : ℝ) : Continuous fun t => ‖Err S N t‖ ^ 2 :=
  (continuous_Err S N).norm.pow 2

/-- An integral of a continuous function over a bounded set is integrable. -/
lemma integrableOn_of_subset_Icc {f : ℝ → ℝ} (hf : Continuous f) {A : Set ℝ} {M : ℝ}
    (hA : A ⊆ Set.Icc (-M) M) : IntegrableOn f A :=
  (hf.integrableOn_Icc).mono_set hA

/-- Integrating `Fp_sq_le` over a bounded set. -/
lemma Fp_sq_setIntegral_le (S : Finset ℕ) (hm : 0 < ms S) (hS : ∀ s ∈ S, 1 ≤ s) (N : ℝ)
    {A : Set ℝ} {M : ℝ} (hA : A ⊆ Set.Icc (-M) M) :
    (∫ t in A, ‖Fp N t‖ ^ 2) ≤
      2 * (∫ t in A, ‖Err S N t‖ ^ 2) +
        2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2) := by
  have hI : ∀ s ∈ S, IntegrableOn (fun t => ‖Fp (N / s) t‖ ^ 2) A := fun s _ =>
    integrableOn_of_subset_Icc (continuous_normsq_Fp _) hA
  have hE : IntegrableOn (fun t => ‖Err S N t‖ ^ 2) A :=
    integrableOn_of_subset_Icc (continuous_normsq_Err S N) hA
  have hF : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) A :=
    integrableOn_of_subset_Icc (continuous_normsq_Fp N) hA
  have hSum : IntegrableOn (fun t => ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) A :=
    integrable_finsetSum _ fun s hs => Integrable.const_mul (hI s hs) _
  have hR : IntegrableOn (fun t => (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) A :=
    Integrable.const_mul hSum _
  have hRHS : IntegrableOn (fun t => 2 * ‖Err S N t‖ ^ 2 +
      2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) A :=
    Integrable.add (Integrable.const_mul hE 2) (Integrable.const_mul hR 2)
  have hsumI : ∫ t in A, ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
      ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2 := by
    rw [integral_finsetSum _ fun s hs => Integrable.const_mul (hI s hs) _]
    exact sum_congr rfl fun s _ => integral_const_mul _ _
  calc (∫ t in A, ‖Fp N t‖ ^ 2)
      ≤ ∫ t in A, (2 * ‖Err S N t‖ ^ 2 +
          2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) :=
        setIntegral_mono hF hRHS fun t => Fp_sq_le S hm hS N t
    _ = 2 * (∫ t in A, ‖Err S N t‖ ^ 2) +
          2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2) := by
        have hA2 : ∫ t in A, (2 * ‖Err S N t‖ ^ 2 +
            2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) =
            2 * (∫ t in A, ‖Err S N t‖ ^ 2) + 2 * (∫ t in A, (ms S)⁻¹ * ∑ s ∈ S,
              (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) := by
          rw [integral_add (Integrable.const_mul hE 2) (Integrable.const_mul hR 2),
            integral_const_mul, integral_const_mul]
        have hA3 : ∫ t in A, (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
            (ms S)⁻¹ * ∫ t in A, ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 :=
          integral_const_mul _ _
        rw [hA2, hA3, hsumI]

/-- Distinct integer shifts `k + x`, `k' + x` are 1-separated. -/
lemma one_le_abs_int_shift {k k' : ℤ} (hne : k ≠ k') (x : ℝ) :
    1 ≤ |((k : ℝ) + x) - ((k' : ℝ) + x)| := by
  have hz : (k - k' : ℤ) ≠ 0 := sub_ne_zero.2 hne
  have h1 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h2 : ((k : ℝ) + x) - ((k' : ℝ) + x) = ((k - k' : ℤ) : ℝ) := by push_cast; ring
  rw [h2]; exact h1

/-- An integral of `‖F_Y‖²` over a set `A` in `[-M, M]` that is covered by the unit intervals
`[k, k+1)`, `k ∈ 𝒦`, is at most `R`, provided `R` bounds `∑ ‖F_Y(t)‖²` over every 1-separated
set of frequencies in the L33 range with at most `Y^{0.012}` points. The unit cells are shifted by
`x ∈ [0,1)` (`k + x`), so each `x` gives one such set, and integrating over `x` costs nothing. -/
lemma highband_integral {Y R M : ℝ} {A : Set ℝ} (hA : A ⊆ Set.Icc (-M) M) {𝒦 : Finset ℤ}
    (hcov : ∀ t ∈ A, ⌊t⌋ ∈ 𝒦) (hcard : (𝒦.card : ℝ) ≤ Y ^ (0.012 : ℝ))
    (hrange : ∀ t ∈ A, Y ^ (1.03 : ℝ) + 1 ≤ |t| ∧ |t| + 1 ≤ Y ^ (1.86 : ℝ))
    (hL : ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
      (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
      ∑ t ∈ τ, ‖Fp Y t‖ ^ 2 ≤ R) :
    ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ R := by
  classical
  set 𝒦' := 𝒦.filter (fun k => ∃ t ∈ A, ⌊t⌋ = k) with h𝒦'
  have hcov' : ∀ t ∈ A, ∃ k ∈ 𝒦', (k : ℝ) ≤ t ∧ t < (k : ℝ) + 1 := fun t ht =>
    ⟨⌊t⌋, mem_filter.2 ⟨hcov t ht, t, ht, rfl⟩, Int.floor_le t, Int.lt_floor_add_one t⟩
  have hsub1 : A ⊆ ⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1) := fun t ht => by
    obtain ⟨k, hk, h1, h2⟩ := hcov' t ht
    exact Set.mem_iUnion₂.2 ⟨k, hk, h1, h2⟩
  have hbd : (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)) ⊆ Set.Icc (-M - 1) (M + 1) := by
    intro t ht
    obtain ⟨k, hk, htk⟩ := Set.mem_iUnion₂.1 ht
    obtain ⟨t0, ht0, hk0⟩ := (mem_filter.1 hk).2
    obtain ⟨h0a, h0b⟩ := hA ht0
    have h1 : (k : ℝ) ≤ t0 := by rw [← hk0]; exact Int.floor_le t0
    have h2 : t0 < (k : ℝ) + 1 := by rw [← hk0]; exact Int.lt_floor_add_one t0
    constructor <;> linarith [htk.1, htk.2]
  have hInt : IntegrableOn (fun t => ‖Fp Y t‖ ^ 2) (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)) :=
    (continuous_normsq_Fp Y).integrableOn_Icc.mono_set hbd
  have hmono : ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 :=
    setIntegral_mono_set hInt (ae_of_all _ fun t => (by positivity : (0 : ℝ) ≤ ‖Fp Y t‖ ^ 2))
      (ae_of_all _ fun t ht => hsub1 ht)
  have hsplit : ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 =
      ∑ k ∈ 𝒦', ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 := by
    refine integral_biUnion_finset 𝒦' (fun k _ => measurableSet_Ico) (fun k _ k' _ hne => ?_)
      (fun k _ => ?_)
    · refine Set.disjoint_left.2 fun t h1 h2 => ?_
      have a1 : (k : ℝ) < (k' : ℝ) + 1 := by linarith [h1.1, h2.2]
      have a2 : (k' : ℝ) < (k : ℝ) + 1 := by linarith [h2.1, h1.2]
      have b1 : k < k' + 1 := by exact_mod_cast a1
      have b2 : k' < k + 1 := by exact_mod_cast a2
      exact hne (by omega)
    · exact (continuous_normsq_Fp Y).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hk1 : ∀ k : ℤ, ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := by
    intro k
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 1)
      (fun t : ℝ => ‖Fp Y t‖ ^ 2) (k : ℝ)
    simp only [add_zero] at h
    rw [h, intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioc]
  have hcont : ∀ k : ℤ, Continuous fun x : ℝ => ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := fun k =>
    (continuous_normsq_Fp Y).comp (continuous_const.add continuous_id)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 ≤ R := by
    intro x hx
    have hinj : Set.InjOn (fun k : ℤ => (k : ℝ) + x) ↑𝒦' := fun a _ b _ h => by
      have : (a : ℝ) = b := by simp only at h; linarith
      exact_mod_cast this
    have hτsum : ∑ t ∈ 𝒦'.image (fun k : ℤ => (k : ℝ) + x), ‖Fp Y t‖ ^ 2 =
        ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := Finset.sum_image hinj
    rw [← hτsum]
    refine hL _ ?_ ?_ ?_
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      obtain ⟨t0, ht0, hk0⟩ := (mem_filter.1 hk).2
      have hA0 := hrange t0 ht0
      have c1 : (k : ℝ) ≤ t0 := by rw [← hk0]; exact Int.floor_le t0
      have c2 : t0 < (k : ℝ) + 1 := by rw [← hk0]; exact Int.lt_floor_add_one t0
      have hd : |t0 - ((k : ℝ) + x)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have e1 := abs_sub_abs_le_abs_sub t0 ((k : ℝ) + x)
      have e2 := abs_sub_abs_le_abs_sub ((k : ℝ) + x) t0
      have hd' : |((k : ℝ) + x) - t0| ≤ 1 := by rw [abs_sub_comm]; exact hd
      exact ⟨by linarith [hA0.1], by linarith [hA0.2]⟩
    · intro t ht t' ht' hne
      obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      obtain ⟨k', -, rfl⟩ := mem_image.1 ht'
      exact one_le_abs_int_shift (fun h => hne (by rw [h])) x
    · exact (Nat.cast_le.2 (card_image_le.trans (card_filter_le _ _))).trans hcard
  have hint : ∫ x in (0 : ℝ)..1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..1, R := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
      (fun x hx => hpt x hx)
    exact (continuous_finsetSum 𝒦' fun k _ => hcont k).intervalIntegrable 0 1
  calc ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 := hmono
    _ = ∑ k ∈ 𝒦', ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 := hsplit
    _ = ∫ x in (0 : ℝ)..1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := by
        rw [intervalIntegral.integral_finsetSum fun k _ => (hcont k).intervalIntegrable 0 1]
        exact sum_congr rfl fun k _ => hk1 k
    _ ≤ ∫ _ in (0 : ℝ)..1, R := hint
    _ = R := by simp

end E424
