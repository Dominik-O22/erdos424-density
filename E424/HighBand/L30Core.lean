module

public import E424.HighBand.L30Aux

@[expose] public section

/-!
# Section 8 of the outline: L30, core

The statement of `L30` with `errSum` unfolded; `L30.lean` restates it with `errSum`.

On `𝒯 = Low \ Ubad`, `F_N = cellSum + Cell + Err` (`Fp_decomp`). The cell sum is small there because
every `|P_v| ≤ (log lo)^{-200}`; `Cell` is controlled by `Cell_L2` and the overlap of the scales; `Err`
is `errSum`. Constants: `CF`, `CC`, `CR` are absolute (`Fp_L2`, `Cell_L2`, `rc_sq_sum`).
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

attribute [local irreducible] K2 H1 xi

/-- The cell sum `m_S⁻¹ ∑_{v < M} P_v F_{N_v}` of the decomposition of `F_N`. -/
noncomputable def cellSum (lo : ℝ) (S : Finset ℕ) (N t : ℝ) : ℂ :=
  (((ms S)⁻¹ : ℝ) : ℂ) * ∑ v ∈ range (cellCount lo), Pv lo S v t * Fp (scaleV lo N v) t

/-- `|a + b + c|² ≤ 3 (|a|² + |b|² + |c|²)`. -/
theorem three_sq_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem cellSum_continuous (lo : ℝ) (S : Finset ℕ) (N : ℝ) :
    Continuous fun t : ℝ => cellSum lo S N t := by
  unfold cellSum
  exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
    (Pv_continuous lo S v).mul (Fp_continuous _))

/-- `|cellSum|² ≤ m_S⁻² M thr² ∑_v |F_{N_v}|²` wherever every `|P_v| ≤ thr`. -/
theorem cellSum_sq_le (lo N : ℝ) (S : Finset ℕ) (t thr : ℝ) (hm : 0 ≤ (ms S)⁻¹)
    (hP : ∀ v, ‖Pv lo S v t‖ ≤ thr) :
    ‖cellSum lo S N t‖ ^ 2 ≤
      (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) * thr ^ 2 *
        ∑ v ∈ range (cellCount lo), ‖Fp (scaleV lo N v) t‖ ^ 2 := by
  have h := cell_cs (fun v => Pv lo S v t) (fun v => Fp (scaleV lo N v) t) (cellCount lo) thr hP
  unfold cellSum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, mul_pow]
  calc _ ≤ (ms S)⁻¹ ^ 2 * ((cellCount lo : ℝ) * thr ^ 2 * ∑ v ∈ range (cellCount lo), ‖Fp (scaleV lo N v) t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- Scales of the cells dominate the Low range: `N/H1 ≤ N_v` for `v < M`. -/
theorem scaleV_ge (lo N : ℝ) (v : ℕ) (hξ : 1 ≤ xi lo) (hK : 2 ≤ K2 lo) (hN : 0 < N)
    (hv : v < cellCount lo) : N / H1 lo ≤ scaleV lo N v := by
  have hxi : 0 < xi lo := by linarith
  have hL : 0 ≤ Real.log (K2 lo) := Real.log_nonneg (by linarith)
  have hv' : (v : ℝ) ≤ xi lo * (200 * Real.log (K2 lo)) := by
    have h1 : v ≤ ⌊xi lo * (200 * Real.log (K2 lo))⌋₊ := Nat.lt_succ_iff.mp (by simpa [cellCount] using hv)
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  have he : Real.exp ((v : ℝ) / xi lo) ≤ H1 lo := by
    have h1 : (v : ℝ) / xi lo ≤ 200 * Real.log (K2 lo) := by
      rw [div_le_iff₀ hxi]; linarith
    calc Real.exp ((v : ℝ) / xi lo) ≤ Real.exp (200 * Real.log (K2 lo)) := Real.exp_le_exp.2 h1
      _ = H1 lo := by
        unfold H1
        rw [show (200 : ℝ) * Real.log (K2 lo) = Real.log (K2 lo ^ 200) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hexp : Real.exp (-(v : ℝ) / xi lo) * Real.exp ((v : ℝ) / xi lo) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < H1 lo := by unfold H1; positivity
  unfold scaleV
  rw [div_le_iff₀ hpos]
  have h2 : 0 < Real.exp (-(v : ℝ) / xi lo) := Real.exp_pos _
  have h3 : H1 lo * Real.exp (-(v : ℝ) / xi lo) ≥ 1 := by
    have := mul_le_mul_of_nonneg_left he h2.le
    nlinarith [Real.exp_pos ((v : ℝ) / xi lo)]
  nlinarith

/-- The number of cells does not exceed the block size: `|S| ≤ K2^200`. -/
theorem card_le_block (lo : ℝ) (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s)
    (hSz : ∀ s ∈ S, (s : ℝ) ≤ K2 lo ^ 200) (hK : 2 ≤ K2 lo) : (S.card : ℝ) ≤ K2 lo ^ 200 := by
  have hsub : S ⊆ Icc 1 ⌊K2 lo ^ 200⌋₊ := fun s hs =>
    mem_Icc.2 ⟨Nat.succ_le_of_lt (hS s hs), Nat.le_floor (hSz s hs)⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (S.card : ℝ) ≤ ⌊K2 lo ^ 200⌋₊ := by
    have : S.card ≤ ⌊K2 lo ^ 200⌋₊ := by omega
    exact_mod_cast this
  exact h2.trans (Nat.floor_le (by positivity))

/-- Per scale: `∫_𝒯 |F_N|² ≤ 3 (m_S⁻² M² thr² C_F + ∫_Low |Cell|² + ∫_Low |Err|²)`. -/
theorem per_scale (CF : ℝ)
    (hFp : ∀ N T : ℝ, 1 ≤ N → 0 ≤ T → T ≤ N → ∫ t in Set.Icc (-T) T, ‖Fp N t‖ ^ 2 ≤ CF)
    (lo N : ℝ) (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) (hSz : ∀ s ∈ S, (s : ℝ) ≤ K2 lo ^ 200)
    (hξ : 1 ≤ xi lo) (hK : 2 ≤ K2 lo) (hN : H1 lo ≤ N) (hm : 0 < ms S) :
    ∫ t in Low lo N \ Ubad lo S, ‖Fp N t‖ ^ 2 ≤
      3 * ((ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) ^ 2 * ((Real.log lo ^ 200)⁻¹) ^ 2 * CF
        + (∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2) + (∫ t in Low lo N, ‖Err S N t‖ ^ 2)) := by
  have hm0 : 0 ≤ (ms S)⁻¹ := (inv_pos.2 hm).le
  have hK1 : 1 ≤ K2 lo := by linarith
  have hH1ge : 1 ≤ H1 lo := by unfold H1; exact one_le_pow₀ hK1
  have hH1pos : 0 < H1 lo := by linarith
  have hN0 : 0 < N := by linarith
  have hT0 : 0 ≤ N / H1 lo := by positivity
  have hsplit : ∀ t, Fp N t = cellSum lo S N t + Cell lo S N t + Err S N t :=
    fun t => Fp_decomp lo N S hS hSz t
  -- the pointwise majorant on `Low`
  have hgeN : 1 ≤ N / H1 lo := (one_le_div hH1pos).2 hN
  set thr : ℝ := (Real.log lo ^ 200)⁻¹ with hthr
  set G1 : ℝ → ℝ := fun t => (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) * thr ^ 2 *
    ∑ v ∈ range (cellCount lo), ‖Fp (scaleV lo N v) t‖ ^ 2 with hG1
  have hG1c : Continuous G1 :=
    continuous_const.mul (continuous_finsetSum _ fun v _ => ((Fp_continuous _).norm).pow 2)
  have hG1nn : ∀ t, 0 ≤ G1 t := fun t => by
    simp only [hG1]; positivity
  have hpt : ∀ t ∈ Low lo N \ Ubad lo S,
      ‖Fp N t‖ ^ 2 ≤ 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2) := by
    intro t ht
    have hP : ∀ v, ‖Pv lo S v t‖ ≤ thr := fun v => not_lt.1 fun h => ht.2 ⟨v, h⟩
    have h1 := cellSum_sq_le lo N S t thr hm0 hP
    have h2 := three_sq_le (cellSum lo S N t) (Cell lo S N t) (Err S N t)
    rw [hsplit t]
    simp only [hG1]
    linarith
  have hU : IsOpen (Ubad lo S) := by
    have : Ubad lo S = ⋃ v : ℕ, {t : ℝ | thr < ‖Pv lo S v t‖} := by
      ext t; simp [Ubad, hthr]
    rw [this]
    exact isOpen_iUnion fun v => isOpen_lt continuous_const (Pv_continuous lo S v).norm
  have hT : MeasurableSet (Low lo N \ Ubad lo S) :=
    (measurableSet_Icc (a := -(N / H1 lo)) (b := N / H1 lo)).diff hU.measurableSet
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Low lo N) := fun f hf => hf.integrableOn_Icc
  have hG1i : IntegrableOn G1 (Low lo N) := hint _ hG1c
  have hBi : IntegrableOn (fun t => ‖Cell lo S N t‖ ^ 2) (Low lo N) :=
    hint _ ((Cell_continuous lo S N).norm.pow 2)
  have hEi : IntegrableOn (fun t => ‖Err S N t‖ ^ 2) (Low lo N) :=
    hint _ ((Err_continuous S N).norm.pow 2)
  have hFi : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) (Low lo N) :=
    hint _ ((Fp_continuous N).norm.pow 2)
  have hmaj : IntegrableOn (fun t => 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2)) (Low lo N) :=
    ((hG1i.add hBi).add hEi).const_mul 3
  have hsub : Low lo N \ Ubad lo S ⊆ Low lo N := Set.sdiff_subset
  -- integrate the majorant over `𝒯`, then over `Low`
  have step1 : ∫ t in Low lo N \ Ubad lo S, ‖Fp N t‖ ^ 2 ≤
      ∫ t in Low lo N \ Ubad lo S, 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2) :=
    setIntegral_mono_on (hFi.mono_set hsub) (hmaj.mono_set hsub) hT hpt
  have step2 : ∫ t in Low lo N \ Ubad lo S, 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2) ≤
      ∫ t in Low lo N, 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2) :=
    setIntegral_mono_set hmaj (Filter.Eventually.of_forall fun t => by
      have := hG1nn t; positivity) (Filter.Eventually.of_forall fun t ht => ht.1)
  -- the cell-sum term: `∫ G1 ≤ m_S⁻² M² thr² C_F`
  have hcellS : ∫ t in Low lo N, G1 t ≤ (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) ^ 2 * thr ^ 2 * CF := by
    have hterm : ∀ v ∈ range (cellCount lo), ∫ t in Low lo N, ‖Fp (scaleV lo N v) t‖ ^ 2 ≤ CF := by
      intro v hv
      have hv' : v < cellCount lo := mem_range.1 hv
      have hsv := scaleV_ge lo N v hξ hK hN0 hv'
      have h1 : (1 : ℝ) ≤ scaleV lo N v := hgeN.trans hsv
      exact hFp _ _ h1 hT0 hsv
    have hint2 : ∫ t in Low lo N, G1 t =
        (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) * thr ^ 2 *
          ∑ v ∈ range (cellCount lo), ∫ t in Low lo N, ‖Fp (scaleV lo N v) t‖ ^ 2 := by
      simp only [hG1]
      rw [integral_const_mul, integral_finsetSum]
      · intro v _
        exact ((Fp_continuous _).norm.pow 2).integrableOn_Icc
    rw [hint2]
    have hc0 : 0 ≤ (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) * thr ^ 2 := by positivity
    have hsum : ∑ v ∈ range (cellCount lo), ∫ t in Low lo N, ‖Fp (scaleV lo N v) t‖ ^ 2 ≤
        (cellCount lo : ℝ) * CF := by
      calc _ ≤ ∑ _v ∈ range (cellCount lo), CF := sum_le_sum hterm
        _ = (cellCount lo : ℝ) * CF := by simp
    calc _ ≤ (ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) * thr ^ 2 * ((cellCount lo : ℝ) * CF) :=
          mul_le_mul_of_nonneg_left hsum hc0
      _ = _ := by ring
  have hmajint : ∫ t in Low lo N, 3 * (G1 t + ‖Cell lo S N t‖ ^ 2 + ‖Err S N t‖ ^ 2) =
      3 * ((∫ t in Low lo N, G1 t) + (∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2) +
        ∫ t in Low lo N, ‖Err S N t‖ ^ 2) := by
    have hGB : IntegrableOn (fun t => G1 t + ‖Cell lo S N t‖ ^ 2) (Low lo N) := hG1i.add hBi
    rw [integral_const_mul, integral_add hGB hEi, integral_add hG1i hBi]
  have h3 := step1.trans (step2.trans hmajint.le)
  have h4 : 3 * ((∫ t in Low lo N, G1 t) + (∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2) +
        ∫ t in Low lo N, ‖Err S N t‖ ^ 2) ≤ 3 * ((ms S)⁻¹ ^ 2 * (cellCount lo : ℝ) ^ 2 * thr ^ 2 * CF
        + (∫ t in Low lo N, ‖Cell lo S N t‖ ^ 2) + (∫ t in Low lo N, ‖Err S N t‖ ^ 2)) := by
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcellS le_rfl) le_rfl) (by norm_num)
  exact h3.trans h4

/-- **Lemma 30** (on `𝒯`, the complement of `𝒰`), with `errSum` unfolded. -/
theorem L30_core (η cS e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (he : 0 < e) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S →
      ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S, ‖Fp (2 ^ k) t‖ ^ 2 ≤
        e * W.len + 3 * ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2 := by
  obtain ⟨CF, hCF, hFp⟩ := Fp_L2
  obtain ⟨CC, hCC, hCell⟩ := Cell_L2
  obtain ⟨CR, hCR, hRC⟩ := rc_sq_sum
  have hε1 : 0 < e * cS ^ 2 / (12 * CF) := by positivity
  have hε2 : 0 < e * cS ^ 2 / (36 * CC * CR) := by positivity
  obtain ⟨N1, hN1⟩ := eventually_small (min (e * cS ^ 2 / (12 * CF)) (e * cS ^ 2 / (36 * CC * CR)))
    (lt_min hε1 hε2)
  have hlogη : ∀ lo : ℝ, Real.exp (1 / η) ≤ lo → 1 ≤ η * Real.log lo := by
    intro lo hlo
    have h := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at h
    have h' : η * (1 / η) ≤ η * Real.log lo := mul_le_mul_of_nonneg_left h hη.le
    rwa [mul_one_div_cancel hη.ne'] at h'
  refine ⟨max N1 (Real.exp (1 / η)), fun W hW ρ S _ hS => ?_⟩
  have hNlo : N1 ≤ W.lo := (le_max_left _ _).trans hW.le_lo
  have hElo : Real.exp (1 / η) ≤ W.lo := (le_max_right _ _).trans hW.le_lo
  obtain ⟨h3, h2K, hξ, hK800, hMsm, hξsm⟩ := hN1 W.lo hNlo
  have hlen1 : 1 ≤ W.len := (hlogη W.lo hElo).trans hW.le_len
  have hlo0 : 0 < W.lo := by linarith
  have hlen0 : 0 < W.len := by linarith
  have hK1 : 1 ≤ K2 W.lo := by linarith
  have hSz : ∀ s ∈ S, (s : ℝ) ≤ K2 W.lo ^ 200 := fun s hs => (hS.fam s hs).2.1
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs => by
    have h1 : (0 : ℝ) < s := by linarith [(hS.fam s hs).1]
    exact_mod_cast h1
  have hm0 : 0 < (ms S) := lt_of_lt_of_le hc hS.mass
  have hmi : (ms S)⁻¹ ≤ cS⁻¹ := inv_anti₀ hc hS.mass
  have hmi0 : 0 < (ms S)⁻¹ := inv_pos.2 hm0
  have hH1lo : H1 W.lo ≤ W.lo := by
    unfold H1
    calc K2 W.lo ^ 200 ≤ K2 W.lo ^ 800 := pow_le_pow_right₀ hK1 (by norm_num)
      _ ≤ W.lo := hK800
  have hdyN : ∀ k ∈ W.dy, H1 W.lo ≤ (2 : ℝ) ^ k := fun k hk => by
    have := (dy_spec hk).1; linarith
  -- the scale-by-scale bound on `𝒯`
  have hsc : ∀ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S, ‖Fp (2 ^ k) t‖ ^ 2 ≤
      3 * ((ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF
        + (∫ t in Low W.lo (2 ^ k), ‖Cell W.lo S (2 ^ k) t‖ ^ 2)
        + (∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2)) := fun k hk =>
    per_scale CF hFp W.lo _ S hSpos hSz (by linarith) h2K (hdyN k hk) hm0
  -- the Lipschitz error summed over the scales
  have hcellk : ∀ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Cell W.lo S (2 ^ k) t‖ ^ 2 ≤
      CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 *
        ∑ m ∈ (Icc 1 ⌊8 * (2 : ℝ) ^ k⌋₊).filter (fun m : ℕ => (2 : ℝ) ^ k < m), rc S m ^ 2 / (m : ℝ) := by
    intro k hk
    have hN1 : (1 : ℝ) ≤ 2 ^ k := by
      have := (dy_spec hk).1
      have : (0 : ℝ) < 2 ^ k := by positivity
      linarith
    refine (hCell W.lo (2 ^ k) S hSpos hξ h2K hN1 hmi0).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [mem_filter] at hm
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm.2
    have hr : 0 ≤ rc S m ^ 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hmpos]
    nlinarith [mul_le_mul_of_nonneg_left hm.2.le (mul_nonneg hr hmpos.le)]
  have hcellsum : ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Cell W.lo S (2 ^ k) t‖ ^ 2 ≤
      CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 * (3 * W.sum (fun n => rc S n ^ 2)) := by
    calc _ ≤ ∑ k ∈ W.dy, CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 *
          ∑ m ∈ (Icc 1 ⌊8 * (2 : ℝ) ^ k⌋₊).filter (fun m : ℕ => (2 : ℝ) ^ k < m),
            rc S m ^ 2 / (m : ℝ) := sum_le_sum hcellk
      _ = CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 *
          ∑ k ∈ W.dy, ∑ m ∈ (Icc 1 ⌊8 * (2 : ℝ) ^ k⌋₊).filter (fun m : ℕ => (2 : ℝ) ^ k < m),
            rc S m ^ 2 / (m : ℝ) := by rw [Finset.mul_sum]
      _ ≤ CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 * (3 * W.sum (fun n => rc S n ^ 2)) :=
          mul_le_mul_of_nonneg_left (cell_overlap W hlo0 (fun n => rc S n ^ 2) fun n => sq_nonneg _)
            (by positivity)
  -- the moment bound for `r_S`
  have hcardS : (S.card : ℝ) ^ 4 ≤ W.lo := by
    have h1 := card_le_block W.lo S hSpos hSz h2K
    have h2 : (S.card : ℝ) ^ 4 ≤ (K2 W.lo ^ 200) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    calc (S.card : ℝ) ^ 4 ≤ (K2 W.lo ^ 200) ^ 4 := h2
      _ = K2 W.lo ^ 800 := by rw [← pow_mul]
      _ ≤ W.lo := hK800
  have hRCb : W.sum (fun n => rc S n ^ 2) ≤ CR * (W.len + 1) :=
    hRC (K2 W.lo) S W h2K hS.fam (by linarith) hW.lo_lt.le hcardS
  -- constants: the cell sum and the Lipschitz error are both `≤ e · len / 2`
  have hA : (ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF ≤ e / 12 := by
    have hms2 : (ms S)⁻¹ ^ 2 ≤ cS⁻¹ ^ 2 := pow_le_pow_left₀ hmi0.le hmi 2
    have hM2 : (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 ≤ e * cS ^ 2 / (12 * CF) :=
      hMsm.trans (min_le_left _ _)
    calc (ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF
        = (ms S)⁻¹ ^ 2 * ((cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2) * CF := by ring
      _ ≤ cS⁻¹ ^ 2 * (e * cS ^ 2 / (12 * CF)) * CF := by gcongr
      _ = e / 12 := by field_simp
  have hX2 : ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 ≤ e / (36 * CC * CR) := by
    have hms2 : (ms S)⁻¹ ^ 2 ≤ cS⁻¹ ^ 2 := pow_le_pow_left₀ hmi0.le hmi 2
    have hξ2 : (xi W.lo)⁻¹ ^ 2 ≤ e * cS ^ 2 / (36 * CC * CR) := hξsm.trans (min_le_right _ _)
    calc ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 = (ms S)⁻¹ ^ 2 * (xi W.lo)⁻¹ ^ 2 := by ring
      _ ≤ cS⁻¹ ^ 2 * (e * cS ^ 2 / (36 * CC * CR)) := by gcongr
      _ = e / (36 * CC * CR) := by field_simp
  have hB : CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 * (3 * W.sum (fun n => rc S n ^ 2)) ≤
      e * (W.len + 1) / 12 := by
    calc CC * ((ms S)⁻¹ * (xi W.lo)⁻¹) ^ 2 * (3 * W.sum (fun n => rc S n ^ 2))
        ≤ CC * (e / (36 * CC * CR)) * (3 * (CR * (W.len + 1))) := by
          gcongr
          exact mul_nonneg (by norm_num) (Win.sum_nonneg fun n _ => sq_nonneg _)
      _ = e * (W.len + 1) / 12 := by field_simp; ring
  -- sum over the scales
  have hsumA : ∑ k ∈ W.dy, 3 * ((ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF
        + (∫ t in Low W.lo (2 ^ k), ‖Cell W.lo S (2 ^ k) t‖ ^ 2)
        + (∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2)) =
      3 * ((W.dy.card : ℝ) * ((ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF)
        + (∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Cell W.lo S (2 ^ k) t‖ ^ 2)
        + ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcard : (W.dy.card : ℝ) ≤ 2 * W.len := dy_card W hlo0 hlen0.le
  have hcardA : (W.dy.card : ℝ) * ((ms S)⁻¹ ^ 2 * (cellCount W.lo : ℝ) ^ 2 * ((Real.log W.lo ^ 200)⁻¹) ^ 2 * CF)
      ≤ 2 * W.len * (e / 12) :=
    mul_le_mul hcard hA (by positivity) (by positivity)
  have hlen2 : W.len + 1 ≤ 2 * W.len := by linarith
  have hBe : e * (W.len + 1) ≤ e * (2 * W.len) := mul_le_mul_of_nonneg_left hlen2 he.le
  have htot := (sum_le_sum hsc).trans hsumA.le
  linarith [hcellsum.trans hB, hcardA, hBe, htot]

end E424
