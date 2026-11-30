module

public import E424.DirichletError.Basic
public import E424.RoughElements.L12
public import E424.Tools.T5
public import E424.HighBand.L31Aux4

@[expose] public section

/-!
# Section 8 of the outline: L31
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- **Lemma 31** (`𝒰` is sparse). Proof: for each nonempty cell `v` (at most `V` of them), the points of
`𝒰_v ∩ [-N, N]` that are `1`-separated number at most `N^{0.006}/(2V)` (`cell_sep`: `P_v^ℓ` is a Dirichlet
polynomial on `[N, N z^200]`, T5 over dyadic-16 blocks); two parity classes give separation. -/
theorem L31 : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ), BlockFam cS (K2 lo) ρ S →
    ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ 𝒦 : Finset ℤ,
      (𝒦.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧ ∀ t ∈ Ubad lo S, |t| ≤ N → ⌊t⌋ ∈ 𝒦 := by
  classical
  obtain ⟨L0, hcs⟩ := cell_sep
  refine ⟨Real.exp (max L0 3), fun lo hlo cS ρ S hSB N hloN hNlo => ?_⟩
  have hlo' : Real.exp L0 ≤ lo :=
    le_trans (Real.exp_le_exp.2 (le_max_left _ _)) hlo
  have hlo0 : 0 < lo := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hL3 : 3 ≤ Real.log lo :=
    le_trans (le_max_right _ _) ((Real.le_log_iff_exp_le hlo0).2 hlo)
  set L := Real.log lo with hLdef
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 ≤ LL := Real.log_nonneg (by linarith)
  have hN0 : 0 < N := by linarith
  set Vb : ℝ := 200 * L ^ 100 * (200000 * LL) + 1 with hVb
  have hVb0 : 0 < Vb := by positivity
  set δ : ℝ := (L ^ 200)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  set V : Finset ℕ := S.image (fun s => ⌊xi lo * Real.log (s : ℕ)⌋₊) with hV
  set 𝒦 : Finset ℤ := (Icc (-⌈N⌉) ⌈N⌉).filter
    (fun k => ∃ t ∈ Ubad lo S, |t| ≤ N ∧ ⌊t⌋ = k) with h𝒦
  refine ⟨𝒦, ?_, fun t ht hN => ?_⟩
  swap
  · refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, t, ht, hN, rfl⟩
    · have h1 : -N ≤ t := (abs_le.1 hN).1
      have := Int.floor_mono h1
      rwa [Int.floor_neg] at this
    · have h1 : t ≤ N := (abs_le.1 hN).2
      exact (Int.floor_mono h1).trans (Int.floor_le_ceil N)
  -- cardinality
  have hV_card : (V.card : ℝ) ≤ Vb := by
    have hz : K2 lo = L ^ 200000 := by simp [K2, C2, hLdef]
    have hlogz : Real.log (K2 lo ^ 200) = 200 * (200000 * LL) := by
      rw [Real.log_pow, hz, Real.log_pow]; push_cast; ring
    have hsub : V ⊆ range (⌊200 * L ^ 100 * (200000 * LL)⌋₊ + 1) := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
      rw [mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have hfam := hSB.fam s hs
      have hs1 : (1 : ℝ) < s := by
        have := hfam.1
        have h3 : (3 : ℝ) ≤ K2 lo := by
          rw [hz]
          calc (3 : ℝ) ≤ L := hL3
            _ = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 200000 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hlogs : Real.log (s : ℝ) ≤ Real.log (K2 lo ^ 200) :=
        Real.log_le_log (by linarith) hfam.2.1
      have hxi : xi lo = L ^ 100 := rfl
      have hxi0 : 0 ≤ xi lo := by rw [hxi]; positivity
      calc ((⌊xi lo * Real.log (s : ℕ)⌋₊ : ℕ) : ℝ) ≤ xi lo * Real.log (s : ℕ) :=
            Nat.floor_le (mul_nonneg hxi0 (Real.log_nonneg hs1.le))
        _ ≤ xi lo * (200 * (200000 * LL)) := by
            apply mul_le_mul_of_nonneg_left _ hxi0; rw [← hlogz]; exact hlogs
        _ = _ := by rw [hxi]; ring
    calc (V.card : ℝ) ≤ ((range (⌊200 * L ^ 100 * (200000 * LL)⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊200 * L ^ 100 * (200000 * LL)⌋₊ : ℝ) + 1 := by rw [card_range]; push_cast; ring
      _ ≤ Vb := by
          have := Nat.floor_le (show (0 : ℝ) ≤ 200 * L ^ 100 * (200000 * LL) by positivity)
          rw [hVb]; linarith
  have hnonV : ∀ v ∉ V, ∀ t, Pv lo S v t = 0 := by
    intro v hv t
    unfold Pv
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨hsS, hsv⟩ := mem_filter.1 hs
    exact absurd (mem_image.2 ⟨s, hsS, hsv⟩) hv
  let 𝒦v : ℕ → Finset ℤ := fun v => 𝒦.filter fun k => ∃ t : ℝ, δ < ‖Pv lo S v t‖ ∧ |t| ≤ N ∧ ⌊t⌋ = k
  have hcover : 𝒦 ⊆ V.biUnion 𝒦v := by
    intro k hk
    obtain ⟨hkI, t, htU, htN, htk⟩ := mem_filter.1 hk
    obtain ⟨v, hv⟩ := htU
    have hvV : v ∈ V := by
      by_contra hvn
      rw [hnonV v hvn t, norm_zero] at hv
      linarith
    exact mem_biUnion.2 ⟨v, hvV, mem_filter.2 ⟨hk, t, hv, htN, htk⟩⟩
  have hper : ∀ v ∈ V, ((𝒦v v).card : ℝ) ≤ 2 * (Real.exp (0.006 * Real.log N) / (2 * Vb)) := by
    intro v hv
    obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hv
    refine card_le_of_separated {t | δ < ‖Pv lo S ⌊xi lo * Real.log (s0 : ℕ)⌋₊ t‖} N _ ?_ _ ?_
    · intro τ hτ hsep
      exact hcs lo hlo' cS ρ S hSB N hloN hNlo s0 hs0 τ (fun t ht => (hτ t ht).2) hsep
        (fun t ht => (hτ t ht).1)
    · intro k hk
      obtain ⟨-, t, hδt, htN, htk⟩ := mem_filter.1 hk
      exact ⟨t, hδt, htN, htk⟩
  calc (𝒦.card : ℝ) ≤ ((V.biUnion 𝒦v).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ v ∈ V, ((𝒦v v).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _v ∈ V, 2 * (Real.exp (0.006 * Real.log N) / (2 * Vb)) := sum_le_sum hper
    _ = (V.card : ℝ) * (2 * (Real.exp (0.006 * Real.log N) / (2 * Vb))) := by simp
    _ ≤ Vb * (2 * (Real.exp (0.006 * Real.log N) / (2 * Vb))) :=
        mul_le_mul_of_nonneg_right hV_card (by positivity)
    _ = Real.exp (0.006 * Real.log N) := by field_simp
    _ = N ^ (0.006 : ℝ) := by rw [Real.rpow_def_of_pos hN0, mul_comm]

end E424
