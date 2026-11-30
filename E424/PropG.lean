module

public import E424.HighBand

@[expose] public section

/-!
# Proposition G, proved from Lemmas 10, 11, 29, 30, 34, 35
-/

set_option linter.style.header false
open Finset MeasureTheory Filter

namespace E424

theorem isCompact_Band (lo N : ℝ) : IsCompact (Band lo N) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  · refine (Metric.isBounded_Icc (-(N / H1 lo)) (N / H1 lo)).subset fun t ht => ?_
    exact abs_le.mp ht.2

theorem Band_split (lo N : ℝ) (S : Finset ℕ) :
    ∫ t in Band lo N, ‖Fp N t‖ ^ 2 ≤
      (∫ t in Low lo N \ Ubad lo S, ‖Fp N t‖ ^ 2) + ∫ t in Ubad lo S ∩ Band lo N, ‖Fp N t‖ ^ 2 := by
  have hcont : Continuous fun t => ‖Fp N t‖ ^ 2 := ((continuous_Fp N).norm).pow 2
  have hU : MeasurableSet (Ubad lo S) := (isOpen_Ubad lo S).measurableSet
  have hB : MeasurableSet (Band lo N) := (isCompact_Band lo N).isClosed.measurableSet
  have hintB : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) (Band lo N) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Band lo N)
  have hintL : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) (Low lo N) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hsplit := integral_inter_add_sdiff (μ := volume) (f := fun t => ‖Fp N t‖ ^ 2) hU hintB
  rw [← hsplit, add_comm, Set.inter_comm (Ubad lo S)]
  refine add_le_add ?_ le_rfl
  refine setIntegral_mono_set (hintL.mono_set Set.sdiff_subset) ?_ ?_
  · exact ae_of_all _ fun t => by positivity
  · refine Filter.Eventually.of_forall fun t ht => ?_
    exact ⟨abs_le.mp ht.1.2, ht.2⟩

/-- **Proposition G.** -/
theorem PropG (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
    ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    Nε ≤ W.lo ^ (1 / 2 : ℝ) → L2err W ≤ (C * (ε + ε') + e) * W.len := by
  obtain ⟨c10, hc10, h10⟩ := L10
  obtain ⟨Y0, h10⟩ := h10 (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨c11, hc11, z0, h11⟩ := L11
  set cS := min c10 c11 with hcS
  have hcS0 : 0 < cS := lt_min hc10 hc11
  obtain ⟨Cb, hCb, h29b⟩ := L29b η cS hη hη1 hcS0
  obtain ⟨C35, hC35, h35⟩ := L35 η hη hη1
  refine ⟨2 * C35 * Cb, by positivity, fun e he => ?_⟩
  set e1 := e / (2 * (1 + 8 * C35)) with he1
  have he10 : 0 < e1 := by positivity
  obtain ⟨N1, h29a⟩ := L29a η cS e1 hη hη1 hcS0 he10
  obtain ⟨N2, h29b⟩ := h29b e1 he10
  obtain ⟨N3, h30⟩ := L30 η cS e1 hη hη1 hcS0 he10
  obtain ⟨N4, h34⟩ := L34 η cS e1 hη hη1 hcS0 he10
  obtain ⟨N5, h35⟩ := h35 e1 he10
  -- existence of the two families for large `lo`
  have evS3 : ∀ᶠ lo : ℝ in atTop, Y0 ≤ lo ^ (0.45 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Y0
  have evS2 : ∀ᶠ lo : ℝ in atTop, z0 ≤ K2 lo :=
    ((tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop).eventually_ge_atTop z0
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp (evS3.and evS2)
  refine ⟨max Nv (max N1 (max N2 (max N3 (max N4 N5)))), ?_⟩
  intro β ε ε' Nε hε hε' hext W hW hlen hβ hNε
  obtain ⟨hY, hz⟩ := hNv W.lo ((le_max_left _ _).trans hW.le_lo)
  have hL := hW.len_pos hη
  obtain ⟨S3, hS3⟩ := h10 _ hY 53 (Or.inl rfl)
  obtain ⟨S2, hS2⟩ := h11 _ hz 53 (Or.inl rfl)
  have hS3' : MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) 53 S3 :=
    ⟨hS3.mem, le_trans (by rw [hcS]; gcongr; exact min_le_left _ _) hS3.mass⟩
  have hS2' : BlockFam cS (K2 W.lo) 53 S2 :=
    ⟨hS2.fam, hS2.mem, (min_le_right _ _).trans hS2.mass⟩
  have b2 := h29a W (hW.mono (by simp)) 53 S2 (Or.inl rfl) hS2'
  have b3 := h29b β ε ε' Nε hε hε' hext W (hW.mono (by simp)) hlen hβ hNε 53 S3 (Or.inl rfl) hS3'
  have b30 := h30 W (hW.mono (by simp)) 53 S2 (Or.inl rfl) hS2'
  have b34 := h34 W (hW.mono (by simp)) hlen 53 S2 S3 (Or.inl rfl) hS2' hS3'
  have b35 := h35 W (hW.mono (by simp))
  have hsum : ∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
      (∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S2, ‖Fp (2 ^ k) t‖ ^ 2) +
      ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => Band_split W.lo (2 ^ k) S2
  have htot : ∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
      (2 * Cb * (ε + ε') + 7 * e1) * W.len := by nlinarith
  calc L2err W ≤ C35 * ((2 * Cb * (ε + ε') + 7 * e1) * W.len) + e1 * W.len := by
        refine b35.trans ?_
        gcongr
    _ = (2 * C35 * Cb * (ε + ε') + (1 + 7 * C35) * e1) * W.len := by ring
    _ ≤ (2 * C35 * Cb * (ε + ε') + e) * W.len := by
        gcongr
        rw [he1, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end E424
