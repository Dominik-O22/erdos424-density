module

public import E424.DivisorMoments

@[expose] public section

/-!
# Window calculus: Lemma 17 in normalised form, with all boundary terms absorbed into `edge`

Proved from the statements of `S4`. `c` ranges over `[1, exp √(log lo)]`.
-/

set_option linter.style.header false
open Finset Filter

namespace E424

theorem edge_pos {η N0 : ℝ} {W : Win} (h : W.Adm η N0) : 0 < W.edge :=
  Real.rpow_pos_of_pos (by linarith [h.one_lt_log]) _

theorem mu_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (S : Set ℕ) : 0 ≤ W.mu S :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

theorem D_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) : 0 ≤ W.D k :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

/-- A dilation by `c ≤ exp √(log lo)` costs at most `edge`. -/
theorem dilate_le_edge (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
    c ≤ Real.exp (Real.sqrt (Real.log W.lo)) → (Real.log c + c / W.lo) / W.len ≤ W.edge := by
  have ev : ∀ᶠ lo : ℝ in atTop, 2 / η ≤ Real.log lo ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ev
  refine ⟨N0, fun W hW c hc hce => ?_⟩
  have h6 := hN0 W.lo hW.le_lo
  have hl := hW.one_lt_log
  set l := Real.log W.lo with hldef
  have hl0 : 0 < l := by linarith
  have hlo := hW.lo_pos
  have hL := hW.len_pos hη
  have h1 : Real.log c ≤ Real.sqrt l := by
    rw [← Real.log_exp (Real.sqrt l)]; exact Real.log_le_log (by linarith) hce
  have hsq1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr hl.le
  have hsql : Real.sqrt l ≤ l := by
    have := Real.sq_sqrt hl0.le; nlinarith
  have h2 : c / W.lo ≤ 1 := by
    rw [div_le_one hlo]
    refine hce.trans ?_
    calc Real.exp (Real.sqrt l) ≤ Real.exp l := Real.exp_le_exp.mpr hsql
      _ = W.lo := Real.exp_log hlo
  have h3 : Real.log c + c / W.lo ≤ 2 * Real.sqrt l := by linarith
  rw [div_le_iff₀ hL]
  refine h3.trans ?_
  have h4 : W.edge * (η * l) ≤ W.edge * W.len :=
    mul_le_mul_of_nonneg_left hW.le_len (edge_pos hW).le
  refine le_trans ?_ h4
  have h5 : W.edge * l = l ^ (1 / 2 : ℝ) * l ^ (1 / 6 : ℝ) := by
    unfold Win.edge
    rw [← Real.rpow_add hl0, ← hldef]
    nth_rewrite 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl0]; norm_num
  have h7 : W.edge * (η * l) = η * (Real.sqrt l * l ^ (1 / 6 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← h5]; ring
  rw [h7]
  rw [div_le_iff₀ hη] at h6
  nlinarith

/-- `|E_{W/c} G - E_W G| ≤ edge` for `0 ≤ G ≤ 1`. -/
theorem E_div_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
    c ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    |(W.div c).E G - W.E G| ≤ W.edge := by
  obtain ⟨N0, h⟩ := dilate_le_edge η hη
  refine ⟨N0, fun W hW c hc hce G h0 h1 => le_trans ?_ (h W hW c hc hce)⟩
  have hL := hW.len_pos hη
  unfold Win.E
  rw [Win.len_div (by linarith), ← sub_div, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (L17_div W hW.lo_pos hW.lo_lt.le c hc G h0 h1) hL.le

/-- `E_W[G(c n)] ≤ c (E_W G + edge)`. -/
theorem E_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
    (c : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    W.E (fun n => G (c * n)) ≤ c * (W.E G + W.edge) := by
  obtain ⟨N0, h⟩ := dilate_le_edge η hη
  refine ⟨N0, fun W hW c hc hce G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 := h W hW c hc1 hce
  have h3 := L17_mul W (by linarith [hW.three_le]) hW.lo_lt.le c hc G h0 h1
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine h3.trans ?_
  rw [div_le_iff₀ hL] at h2
  have h4 : 1 / W.lo ≤ c / W.lo := by gcongr
  have h5 : (W.sum G / W.len + W.edge) * W.len = W.sum G + W.edge * W.len := by field_simp
  rw [mul_assoc, h5]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem mu_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
    (c : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ S : Set ℕ,
    W.E (fun n => ind (c * n ∈ S)) ≤ c * (W.mu S + W.edge) := by
  obtain ⟨N0, h⟩ := E_mul_le η hη
  exact ⟨N0, fun W hW c hc hce S => h W hW c hc hce (fun n => ind (n ∈ S))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _⟩

/-- `E_W[∑_{s ∣ n} G(n/s)] ≤ m_S (E_W G + edge)`, and the reverse. -/
theorem E_family_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ S : Finset ℕ,
    (∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) → ∀ G : ℕ → ℝ,
    (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    |W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) - ms S * W.E G| ≤ ms S * W.edge := by
  obtain ⟨N0, h⟩ := E_div_le η hη
  refine ⟨N0, fun W hW S hS G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have e1 : W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E G := by
    unfold Win.E
    rw [L17_family W hW.lo_pos.le hW.lo_lt.le S (fun s hs => (hS s hs).1) fun _ => G, sum_div]
    refine sum_congr rfl fun s hs => ?_
    have : (s : ℝ) ≠ 0 := by have := (hS s hs).1; positivity
    rw [Win.len_div this]; ring
  rw [e1, ms, sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact h W hW s (by exact_mod_cast (hS s hs).1) (hS s hs).2 G h0 h1

/-- `c ≤ exp √(log lo)` for a fixed `c` and large `lo`. -/
theorem const_le_exp (c : ℝ) : ∃ N0 : ℝ, ∀ lo ≥ N0, c ≤ Real.exp (Real.sqrt (Real.log lo)) := by
  have : Tendsto (fun lo : ℝ => Real.exp (Real.sqrt (Real.log lo))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  exact eventually_atTop.mp (this.eventually_ge_atTop c)

theorem small_le_edge {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (hN : 4 / η ≤ N0) :
    4 / (W.lo * W.len) ≤ W.edge := by
  have hl := h.one_lt_log
  have hlo := h.lo_pos
  have h1 : 4 / η ≤ W.lo := hN.trans h.le_lo
  rw [div_le_iff₀ hη] at h1
  have h2 := h.le_len
  have h3 : 4 * Real.log W.lo ≤ W.lo * W.len := by nlinarith
  calc 4 / (W.lo * W.len) ≤ 4 / (4 * Real.log W.lo) := by gcongr
    _ = Real.log W.lo ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ W.edge := Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

theorem E_shift_le {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.E (fun n => G (n + k)) - W.E G| ≤ k * M * (4 / (W.lo * W.len)) := by
  have hL := h.len_pos hη
  have := L17_shift W (by linarith [h.three_le]) h.lo_lt.le k G M hG
  unfold Win.E
  rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine this.trans (le_of_eq ?_)
  have := h.lo_pos
  field_simp

theorem one_le_of_mem_pts {η N0 : ℝ} {W : Win} (h : W.Adm η N0) {n : ℕ} (hn : n ∈ W.pts) : 1 ≤ n := by
  have := Win.lo_lt_of_mem_pts h.lo_pos.le hn
  have : (0 : ℝ) < n := by linarith [h.lo_pos]
  exact_mod_cast this

end E424
