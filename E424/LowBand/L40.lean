module

public import E424.LowBand.Defs
public import E424.Setup.L3log
public import E424.PropD
public import E424.LowBand.L40Aux2
public import E424.LowBand.L40Aux3
public import E424.LowBand.L39Aux

@[expose] public section

/-!
# Section 9 of the outline: L40 (assembly)
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 40.** `C` must not depend on `τ`. -/
theorem L40 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ τ e : ℝ, 0 < τ → τ ≤ η / 4 → 0 < e →
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.len ≤ 21 / 10 * η * Real.log W.lo → ∀ ςn r0 : ℝ, 0 ≤ ςn → 0 ≤ r0 →
    L2err W ≤ ςn * W.len → (∀ x ∈ Set.Icc 0 (Lt W τ), rhoq W τ 0 x ≤ r0) →
      W.E F ≤ C * (r0 + Real.sqrt ςn + τ / η) + e := by
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3_int
  obtain ⟨N1, hb⟩ := L35_bounds
  refine ⟨2 / α + 1, by positivity, fun τ e hτ hτη he => ?_⟩
  set e1 := α * e / 4 with he1
  have he1p : 0 < e1 := by positivity
  obtain ⟨N2, hD⟩ := PropD η hη 1 e1 he1p
  refine ⟨max (max N1 N2) (max x0 (Real.exp (30 / η + 15 / (2 * τ * e1) + 16 / (η * e)))), fun W hW _ ςn r0 hς hr0 hL2 hrho => ?_⟩
  have hlo1 : N1 ≤ W.lo := (le_max_left _ _).trans ((le_max_left _ _).trans hW.le_lo)
  have hlo2 : N2 ≤ W.lo := (le_max_right _ _).trans ((le_max_left _ _).trans hW.le_lo)
  have hlo3 : x0 ≤ W.lo := (le_max_left _ _).trans ((le_max_right _ _).trans hW.le_lo)
  have hlo4 := (le_max_right _ _).trans ((le_max_right _ _).trans hW.le_lo)
  have hT : 30 / η + 15 / (2 * τ * e1) + 16 / (η * e) ≤ Real.log W.lo := by
    have := Real.log_le_log (Real.exp_pos _) hlo4
    rwa [Real.log_exp] at this
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlt := hW.lo_lt
  have hlo1' : 1 ≤ W.lo := by linarith [hW.three_le]
  have hW2 : W.Adm η N2 := ⟨hW.three_le, hW.lo_lt, hlo2, hW.le_len, hW.len_le⟩
  have hmu : W.mu G1 ≤ e1 := (hD W hW2).1.2.2.2.1
  have hT0 : 0 ≤ Real.log W.lo := by linarith [hW.one_lt_log]
  have t1 : 0 ≤ 30 / η := by positivity
  have t2 : 0 ≤ 15 / (2 * τ * e1) := by positivity
  have t3 : 0 ≤ 16 / (η * e) := by positivity
  have hT1 : 30 ≤ η * Real.log W.lo := by
    have : 30 / η ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hT2 : 15 ≤ 2 * τ * e1 * Real.log W.lo := by
    have : 15 / (2 * τ * e1) ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hT3 : 16 ≤ η * e * Real.log W.lo := by
    have : 16 / (η * e) ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hlen := hW.le_len
  have hlenp : 0 < W.len := by linarith
  have hL : Lt W τ = 0.4 * (τ * Real.log W.lo) := by
    show τ * (0.4 * Real.log W.lo) = _; ring
  have hLpos : 0 < Lt W τ := by rw [hL]; nlinarith [hW.one_lt_log]
  have hLlen : Lt W τ ≤ 0.1 * W.len := by
    rw [hL]
    have := mul_le_mul_of_nonneg_right hτη hT0
    nlinarith
  have hLe : 3 ≤ e1 * Lt W τ := by rw [hL]; nlinarith
  have hXe := Xlen_eq W τ hlo0 hhi0
  have hP : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hlenlog : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  have hPpos : 0 < Xlen W τ := by rw [hP]; linarith
  have hPlen : Xlen W τ ≤ W.len := by rw [hP]; linarith
  -- the ambient functions
  set T := Real.log W.lo with hTdef
  set L := Lt W τ with hLdef
  set a := T + 3 with hadef
  set b := Real.log W.hi - 3 - 2 * L with hbdef
  have hba : b - a = Xlen W τ := by linarith [hXe]
  have hab : a ≤ b := by linarith
  have hLb : b + L ≤ Real.log W.hi - 3 := by linarith
  set g : ℝ → ℝ := fun x => F ⌊Real.exp x⌋₊ with hgdef
  set γ : ℝ → ℝ := fun x => ind (⌊Real.exp x⌋₊ ∈ G1) with hγdef
  set h : ℝ → ℝ := Fb (Qs W.lo) with hhdef
  have hh2 : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ 2 := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hb W.lo hlo1 x (by linarith [hx.1])
    have : W.lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlo1' (by norm_num)
    rw [abs_of_nonneg h0]; linarith
  have hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ r0 * Xlen W τ := by
    intro x hx
    have := hrho x hx
    unfold rhoq at this
    rw [div_le_iff₀ hPpos] at this
    simpa [hhdef, hadef, hbdef, hTdef, hLdef] using this
  have hL3' : ∀ z ∈ Set.Icc a b, α * L - 3 ≤ ∫ x in z..(z + L), ((1 - g x) + γ x) := by
    intro z hz
    have hx0z : x0 ≤ Real.exp z := hlo3.trans (by
      rw [← Real.log_le_iff_le_exp hlo0]; linarith [hz.1])
    have := hL3 (Real.exp z) (Real.exp (z + L)) hx0z (Real.exp_le_exp.2 (by linarith))
    have e2 : Real.log (Real.exp (z + L) / Real.exp z) = L := by
      rw [← Real.exp_sub, Real.log_exp]; ring
    rw [e2, Real.log_exp, Real.log_exp] at this
    exact this
  have hcore := core (g := g) (γ := γ) (h := h) (α := α) (L := L) (a := a) (b := b)
    (R := r0 * Xlen W τ) (Sm35.measurable_floor_exp F) (Sm35.measurable_floor_exp fun n => ind (n ∈ G1))
    (measurable_Fb _) (fun x => f_eq_zero_or_one _) (fun x => ind_nonneg _) (fun x => ind_le_one _)
    hh2 hα hLpos hab hL3' hR
  -- `F̄` is bounded by 2 on all of `[a, ∞)`
  have hh2' : ∀ x, a ≤ x → |h x| ≤ 2 := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hb W.lo hlo1 x (by linarith)
    have : W.lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlo1' (by norm_num)
    rw [abs_of_nonneg h0]; linarith
  have hq : a ≤ Real.log W.hi - 3 := by linarith
  have hgm : Measurable g := Sm35.measurable_floor_exp F
  have hhm : Measurable h := measurable_Fb _
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (F_nonneg _)]; exact F_le_one _
  have hu3 : ∀ x, a ≤ x → |g x - h x| ≤ 3 := fun x hx =>
    (abs_sub _ _).trans (by linarith [hg1 x, hh2' x hx])
  -- (1) `L²` to `L¹`
  have hΔ : ∫ x in a..(b + L), |h x - g x| ≤ Real.sqrt ςn * W.len := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set lam := Real.sqrt ςn + ε / W.len with hlam
    have hlam0 : 0 < lam := by positivity
    have hlam2 : ςn ≤ lam ^ 2 := by
      have : Real.sqrt ςn ≤ lam := by rw [hlam]; have : 0 ≤ ε / W.len := by positivity
                                      linarith
      calc ςn = Real.sqrt ςn ^ 2 := (Real.sq_sqrt hς).symm
        _ ≤ lam ^ 2 := by gcongr
    have hii : ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, a ≤ x → |φ x| ≤ 9) →
        IntervalIntegrable φ volume a (Real.log W.hi - 3) :=
      fun φ hφ hb9 => ii_of_bdd hq hφ fun x hx => hb9 x hx.1
    have hum : Measurable fun x => g x - h x := hgm.sub hhm
    have key := l1_le (u := fun x => g x - h x) hq hlam0 (D := W.len) (by linarith)
      (hii _ hum.abs fun x hx => by rw [abs_abs]; linarith [hu3 x hx])
      (hii _ (hum.pow_const 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _), sq]
        have := hu3 x hx
        have := abs_nonneg (g x - h x)
        nlinarith [abs_mul_abs_self (g x - h x)])
      (by
        have : (∫ x in a..(Real.log W.hi - 3), (g x - h x) ^ 2) = L2err W := rfl
        rw [this]
        calc L2err W ≤ ςn * W.len := hL2
          _ ≤ lam ^ 2 * W.len := mul_le_mul_of_nonneg_right hlam2 hlenp.le)
    have hmono : ∫ x in a..(b + L), |h x - g x| ≤ ∫ x in a..(Real.log W.hi - 3), |g x - h x| := by
      have e0 : ∀ x, |h x - g x| = |g x - h x| := fun x => abs_sub_comm _ _
      simp_rw [e0]
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) hLb
        (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (hii _ hum.abs fun x hx => by rw [abs_abs]; linarith [hu3 x hx])
    have : lam * W.len = Real.sqrt ςn * W.len + ε := by rw [hlam]; field_simp
    linarith
  -- (2) the exceptional set
  have hm_le : ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp a := by
    have h1 : ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ W.lo + 1 := by push_cast; linarith [Nat.floor_le hlo0.le]
    have h2 : Real.exp a = W.lo * Real.exp 3 := by
      rw [hadef, Real.exp_add, hTdef, Real.exp_log hlo0]
    have h3 := Real.add_one_le_exp (3 : ℝ)
    rw [h2]; nlinarith
  have hlogm : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a := by
    rwa [Real.log_le_iff_le_exp (by positivity)]
  have hM_gt : W.hi < ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one W.hi
  have hlogM : Real.log W.hi < Real.log (⌊W.hi⌋₊ + 1 : ℕ) := Real.log_lt_log hhi0 hM_gt
  have hΓ : ∫ x in a..(b + L), γ x ≤ e1 * W.len := by
    have := win_int_le (g := fun n => ind (n ∈ G1)) (fun n => ind_nonneg _) (fun n => ind_le_one _)
      hlt hlogm (by linarith : a ≤ b + L) (by linarith)
    refine this.trans ?_
    rw [Win.sum_eq_E_mul hlenp]
    exact mul_le_mul_of_nonneg_right hmu hlenp.le
  -- (3) the edge term
  have hedge : 3 * (b - a) / L ≤ e1 * W.len := by
    rw [div_le_iff₀ hLpos, hba]
    nlinarith [hLe, hPlen, hlenp]
  -- (4) from the sum to the integral
  have hlogm' : T ≤ Real.log (⌊W.lo⌋₊ + 1 : ℕ) := by
    refine Real.log_le_log hlo0 ?_
    push_cast; linarith [Nat.lt_floor_add_one W.lo]
  have hlogM2 : Real.log (⌊W.hi⌋₊ + 1 : ℕ) ≤ Real.log W.hi + 1 := by
    have hM2 : ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * W.hi := by
      push_cast; linarith [Nat.floor_le hhi0.le, show 1 ≤ W.hi by linarith]
    calc Real.log (⌊W.hi⌋₊ + 1 : ℕ) ≤ Real.log (2 * W.hi) := Real.log_le_log (by positivity) hM2
      _ = Real.log 2 + Real.log W.hi := Real.log_mul (by norm_num) hhi0.ne'
      _ ≤ Real.log W.hi + 1 := by linarith [Real.log_two_lt_d9]
  have hsumF := win_sum_le (g := F) F_nonneg F_le_one hlt hlogm (b := b) (by linarith)
  -- (5) assembly
  have hX : α * ∫ z in a..b, g z ≤ W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) := by
    have : r0 * Xlen W τ ≤ r0 * W.len := mul_le_mul_of_nonneg_left hPlen hr0
    linarith [hcore, hΔ, hΓ, hedge]
  have hXd : (∫ z in a..b, g z) ≤ W.len * ((2 * Real.sqrt ςn + r0) / α) + W.len * e / 2 := by
    have h1 : ∫ z in a..b, g z ≤ W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) / α := by
      rw [le_div_iff₀ hα]; linarith
    have h2 : W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) / α =
        W.len * ((2 * Real.sqrt ςn + r0) / α) + W.len * e / 2 := by
      rw [he1]; field_simp; ring
    linarith
  have hK : (2 * Real.sqrt ςn + r0) / α ≤ 2 / α * (r0 + Real.sqrt ςn) := by
    calc (2 * Real.sqrt ςn + r0) / α ≤ (2 * (r0 + Real.sqrt ςn)) / α :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ςn]) hα.le
      _ = 2 / α * (r0 + Real.sqrt ςn) := by ring
  have hL2' : 2 * L ≤ 0.8 * (τ / η) * W.len := by
    rw [hL]
    have : τ * Real.log W.lo ≤ τ / η * W.len := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith [mul_le_mul_of_nonneg_left hlen hτ.le]
    linarith
  have h8 : 8 ≤ W.len * e / 2 := by nlinarith [mul_le_mul_of_nonneg_right hlen he.le, hT3]
  have hK' := mul_le_mul_of_nonneg_left hK hlenp.le
  have hexp : W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) =
      W.len * (2 / α * (r0 + Real.sqrt ςn)) + W.len * e + 0.8 * (τ / η) * W.len := by ring
  have hsum : W.sum F ≤ W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) := by
    rw [hexp]
    linarith [hsumF, hXd, hlogm', hlogM2, hL2', h8, hK']
  unfold Win.E
  rw [div_le_iff₀ hlenp]
  have hpos : 0 ≤ 2 / α * (τ / η) + (r0 + Real.sqrt ςn) + 0.2 * (τ / η) := by positivity
  have hfin : ((2 / α + 1) * (r0 + Real.sqrt ςn + τ / η) + e) * W.len =
      W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) +
        W.len * (2 / α * (τ / η) + (r0 + Real.sqrt ςn) + 0.2 * (τ / η)) := by ring
  rw [hfin]
  linarith [mul_nonneg hlenp.le hpos]

end E424
