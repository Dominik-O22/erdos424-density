module

public import E424.Rigidity.L25Aux

@[expose] public section

/-!
# Section 5: Proposition D (iii) from (i), (ii)
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Chain of Lemma 22, summed over the divisors of `n` in the family. -/
theorem badCount_le {η N0 : ℝ} {W : Win} (hA : W.Adm η N0) {S : Finset ℕ}
    (hsq : Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 < W.lo)
    (hS : ∀ s ∈ S, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) {n : ℕ}
    (hn : n ∈ W.pts) :
    badCount S n ≤ ind (3 * n ∈ Es 3) * |rc S n| +
      ∑ s ∈ S with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1)) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3) := by
  have hn1 := one_le_of_mem_pts hA hn
  have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
  have h1 : badCount S n ≤ ∑ s ∈ S with s ∣ n,
      (ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3)) := by
    refine sum_le_sum fun s hs => ?_
    rw [mem_filter] at hs
    have hmem := hS s hs.1
    refine bad_le hn1 ?_
    have h9 : 9 * (n / s) = 9 * n / s := (Nat.mul_div_assoc 9 hs.2).symm
    rw [h9]
    refine defect_nonneg hmem.1 hmem.2.1 (by omega) (hs.2.mul_left 9) fun h => ?_
    have h2 : ((9 * n : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    push_cast at h2
    linarith [hA.lo_pos]
  refine h1.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, abs_of_nonneg (rc_nonneg S n), rc]
  ring

set_option maxHeartbeats 1000000 in
/-- The `f`-defect of one θ-family. -/
theorem fam_defect (η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ y : ℝ,
    0 ≤ y → y ≤ 1 → W.mu G1 ≤ y →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y) →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) →
      W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) ≤ C * (y ^ (3 / 4 : ℝ) + W.edge) := by
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C15, hC15, h15⟩ := L15
  obtain ⟨C16, hC16, h16⟩ := L16
  set a : ℝ := 54 * (Cm + 1) ^ 4 + 16 with ha
  obtain ⟨N1, h1⟩ := tiny_le η hη a 1
  obtain ⟨N2, h2⟩ := lo_rpow_le η 1 1 one_pos
  obtain ⟨N3, hfam⟩ := E_family_le η hη
  set Cc : ℝ := 2 * (C16 + 2) + 1 + (2 * C15 + 1) + 2 + 2 * Cm with hCc
  refine ⟨Cc, by positivity, max (max N1 N2) N3, fun W hA y hy hy1 hG hD z S hz hS hSA hzE => ?_⟩
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hq := h1 W (hA.mono (by simp))
  have hq2 := h2 W (hA.mono (by simp))
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hlo _
  set l := Real.log W.lo with hldef
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  set e := 4 / (W.lo * W.len) with he
  have he0 : 0 < e := by positivity
  have hmem : ∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ E := fun s hs =>
    ⟨by have := (hSA s hs).2; omega, ((hS s hs).2.1).trans hzE⟩
  have hcard : (S.card : ℝ) ≤ E := card_le_of_le (by positivity) hmem
  have hms : ms S ≤ Cm := hmass z (by linarith) S hS
  have hms0 := ms_nonneg S
  have hblocks : IsBlocks 1 S := ⟨fun _ => z, fun _ => S, fun _ _ => ⟨hz, hS⟩,
    fun j hj => by omega, by simp⟩
  have hlow1 : 1 ≤ W.lo := by linarith [hA.three_le]
  have hed := edge_pos hA
  have hed1 := edge_le_one hA
  have hil := inv_log_le_edge hA
  have hil' : 1 / l ≤ W.edge := hil.trans (by rw [sq]; exact mul_le_of_le_one_left hed.le hed1)
  rw [one_mul, pow_one] at hq2
  have hil1 : 1 / l ≤ 1 := by rw [div_le_one (by linarith)]; exact hl.le
  have hq1 : q ≤ 1 := hq2.trans hil1
  -- `H = ⌊log lo⌋`
  set H := ⌊l⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by push_cast; exact hl.le)
  have hHl : (H : ℝ) ≤ l := Nat.floor_le (by linarith)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hlH : l < H + 1 := Nat.lt_floor_add_one _
  have hlH2 : 1 / (H : ℝ) ≤ 2 * (1 / l) := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    rw [mul_one_div, div_le_div_iff₀ hH0 (by linarith)]; linarith
  set b : ℝ := ms S + S.card with hb
  have hb0 : 0 ≤ b := by positivity
  have hbB : b ≤ (Cm + 1) * E := by
    have : Cm * 1 ≤ Cm * E := by gcongr
    rw [hb]; linarith
  have hBig1 : 1 ≤ (Cm + 1) * E := by nlinarith
  have ha0 : 54 * (Cm + 1) ^ 4 ≤ a := by rw [ha]; linarith
  have hmain : ∀ u : ℝ, 0 ≤ u → u ≤ ((Cm + 1) * E) ^ 4 → 54 * (H : ℝ) * u * e ≤ q := by
    intro u hu0 hu
    refine le_trans ?_ hq
    calc 54 * (H : ℝ) * u * e ≤ 54 * l * ((Cm + 1) * E) ^ 4 * e := by gcongr
      _ = (54 * (Cm + 1) ^ 4) * l ^ 1 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 1 * E ^ 4 * e := by gcongr
  have t1 := hmain (b ^ 4) (by positivity) (by gcongr)
  have t2 := hmain b hb0 (hbB.trans (le_self_pow₀ hBig1 (by norm_num)))
  have ha16 : 16 ≤ a := by rw [ha]; have : 0 ≤ 54 * (Cm + 1) ^ 4 := by positivity
                           linarith
  have hE4 : 16 * E ^ 4 * e ≤ q := by
    refine le_trans ?_ hq
    calc 16 * E ^ 4 * e = 16 * 1 ^ 1 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 1 * E ^ 4 * e := by gcongr
  have heq : e ≤ q := by
    refine le_trans ?_ hE4
    have : 1 ≤ 16 * E ^ 4 := by have := one_le_pow₀ (n := 4) hE1; linarith
    exact le_mul_of_one_le_left he0.le this
  -- moments
  have m4 : W.E (fun n => (rc S n - ms S) ^ 4) ≤ C16 + 1 := by
    have e1 : W.E (fun n => (rc S n - ms S) ^ 4) ≤ C16 + 4 * (S.card : ℝ) ^ 4 * e := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine (h16 1 S hblocks W hlow1 hA.lo_lt.le).trans (le_of_eq ?_)
      rw [he]; push_cast; field_simp; ring
    have e2 : 4 * (S.card : ℝ) ^ 4 * e ≤ 16 * E ^ 4 * e := by gcongr; norm_num
    linarith
  have m2 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc S (n + 54 * i)) / H - ms S) ^ 2) ≤
      (2 * C15 + 1) * (1 / l) := by
    have e1 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc S (n + 54 * i)) / H - ms S) ^ 2) ≤
        C15 * (1 / H) + (S.card : ℝ) ^ 2 * e := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine (h15 1 S hblocks W hlow1 hA.lo_lt.le H hH1 54 (Or.inr rfl)).trans (le_of_eq ?_)
      rw [he]; push_cast; field_simp
    have e2 : (S.card : ℝ) ^ 2 * e ≤ 16 * E ^ 4 * e := by
      have : (S.card : ℝ) ^ 2 ≤ 16 * E ^ 4 := by
        calc (S.card : ℝ) ^ 2 ≤ E ^ 2 := by gcongr
          _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
          _ ≤ 16 * E ^ 4 := by have : 0 ≤ E ^ 4 := by positivity
                               linarith
      gcongr
    have e3 : C15 * (1 / H) ≤ C15 * (2 * (1 / l)) := by gcongr
    linarith
  have hcore := shift_core hη hA S (H := H) hH1 (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ => rfl) (y := y) (t := 1 / W.edge) (by positivity) he
    (fun i hi => hD _ (by have := (mem_Icc.mp hi).1; omega) (by
      have : (i : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hi).2
      push_cast; linarith)) hG m4 m2
  have c1 : 2 * ((y + e) ^ (3 / 4 : ℝ) * (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ)) ≤
      2 * (C16 + 2) * (y ^ (3 / 4 : ℝ) + W.edge) := by
    have e1 : (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤ C16 + 2 := by
      calc (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤ (C16 + 2) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ ≤ (C16 + 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = C16 + 2 := Real.rpow_one _
    have e2 : (y + e) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) + W.edge := by
      refine (rpow34_add hy he0.le).trans ?_
      have := rpow34_le_edge hA he0.le zero_le_one (by rw [one_mul]; exact heq.trans hq2)
      rw [Real.one_rpow, one_mul] at this
      linarith
    have e3 : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
    calc _ ≤ 2 * ((y ^ (3 / 4 : ℝ) + W.edge) * (C16 + 2)) := by gcongr
      _ = _ := by ring
  have c3 : 1 / W.edge * ((2 * C15 + 1) * (1 / l)) + (1 + e) / (1 / W.edge) ≤
      (2 * C15 + 1) * W.edge + 2 * W.edge := by
    have d1 : 1 / W.edge * ((2 * C15 + 1) * (1 / l)) ≤ (2 * C15 + 1) * W.edge := by
      calc 1 / W.edge * ((2 * C15 + 1) * (1 / l)) ≤ 1 / W.edge * ((2 * C15 + 1) * W.edge ^ 2) := by
            gcongr
        _ = _ := by field_simp
    have d2 : (1 + e) / (1 / W.edge) ≤ 2 * W.edge := by
      rw [div_div_eq_mul_div, div_one]; gcongr; linarith
    linarith
  -- identity
  have hid : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) =
      (W.E (fun n => ∑ s ∈ S with s ∣ n, f (n / s)) - ms S * W.E f) +
      ms S * (W.E f - W.E (fun n => f (n - 1))) +
      W.E (fun n => 1 * f (n - 1) * (ms S - rc S n)) := by
    have e1 : W.E (fun n => 1 * f (n - 1) * (ms S - rc S n)) =
        ms S * W.E (fun n => f (n - 1)) - W.E (fun n => f (n - 1) * rc S n) := by
      rw [← Win.E_const_mul, ← Win.E_sub]; congr 1; funext n; ring
    have e2 : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) =
        W.E (fun n => ∑ s ∈ S with s ∣ n, f (n / s)) - W.E (fun n => f (n - 1) * rc S n) := by
      rw [← Win.E_sub]; congr 1; funext n
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, rc]; ring
    rw [e1, e2]; ring
  have b1 := (abs_le.mp (hfam W (hA.mono (by simp)) S hmem f f_nonneg f_le_one)).2
  have b2 : W.E f - W.E (fun n => f (n - 1)) ≤ W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => f (n - 1)) 1 fun n => by
      rw [abs_of_nonneg (f_nonneg _)]; exact f_le_one _)).2
    simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
    have h' : W.E (fun n => f n) = W.E f := rfl
    linarith
  have b3 := (abs_le.mp hcore).2
  have f1 : ms S * W.edge ≤ Cm * W.edge := by gcongr
  have f2 : ms S * (W.E f - W.E (fun n => f (n - 1))) ≤ Cm * W.edge := by
    refine le_trans ?_ f1
    gcongr
  have hY : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  set Y := y ^ (3 / 4 : ℝ) with hYdef
  rw [hid]
  have g1 : 0 ≤ (1 + (2 * C15 + 1) + 2 + 2 * Cm) * Y := by positivity
  have : Cc * (Y + W.edge) = 2 * (C16 + 2) * (Y + W.edge) + W.edge + ((2 * C15 + 1) * W.edge + 2 * W.edge)
      + 2 * (Cm * W.edge) + (1 + (2 * C15 + 1) + 2 + 2 * Cm) * Y := by rw [hCc]; ring
  linarith

/-- **Proposition D (iii)** from (i), (ii): one θ-family. -/
theorem famRigid (η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ y : ℝ,
    0 ≤ y → y ≤ 1 → W.mu (Es 3) ≤ y → W.mu (Es 9) ≤ y → W.mu G1 ≤ y → W.mu G3 ≤ y →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y) →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) →
      W.E (badCount S) ≤ C * (y ^ (3 / 4 : ℝ) + W.edge) := by
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C14, hC14, h14⟩ := L14
  obtain ⟨Cd, hCd, N1, hdef⟩ := fam_defect η hη
  obtain ⟨N2, h9⟩ := defect_nine η hη
  obtain ⟨N3, hfam⟩ := E_family_le η hη
  obtain ⟨N4, hsq⟩ := exp_sq_lt
  obtain ⟨N5, h5⟩ := tiny_le η hη 1 0
  set k : ℝ := (9 / η) ^ (3 / 4 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨(3 + k) * (C14 + 1) + (9 * Cd + 9 * Cm) + 2 * Cm, by positivity,
    max (max N1 N2) (max N3 (max N4 N5)),
    fun W hA y hy hy1 hE3 _ hG1 hG3 hD z S hz hS hSA hzE => ?_⟩
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hlow1 : 1 ≤ W.lo := by linarith [hA.three_le]
  have hed := edge_pos hA
  have hmem : ∀ s ∈ S, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hSA s hs).1, (hSA s hs).2, ((hS s hs).2.1).trans hzE⟩
  have hmem1 : ∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨by have := (hmem s hs).2.1; omega, (hmem s hs).2.2⟩
  have hcard := card_le_of_le (Real.exp_pos _).le hmem1
  have hms : ms S ≤ Cm := hmass z (by linarith) S hS
  have hms0 := ms_nonneg S
  have hpt := Win.E_mono (W := W) hL.le fun n hn =>
    badCount_le hA (hsq W.lo (le_trans (by simp) hA.le_lo)) hmem hn
  rw [Win.E_add, Win.E_add] at hpt
  have hY : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  have hyY : y ≤ y ^ (3 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by norm_num) (by norm_num)
  set Y := y ^ (3 / 4 : ℝ) with hYdef
  -- first term
  have t1 : W.E (fun n => ind (3 * n ∈ Es 3) * |rc S n|) ≤ (3 + k) * (C14 + 1) * (Y + W.edge) := by
    have e1 : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * y + 9 / η * (1 / Real.log W.lo) := by
      have h3 := L17_mul W hlow1 hA.lo_lt.le 3 (by norm_num) (fun n => ind (n ∈ Es 3))
        (fun _ => ind_nonneg _) fun _ => ind_le_one _
      have hmu : W.sum (fun n => ind (n ∈ Es 3)) ≤ y * W.len := by
        have : W.sum (fun n => ind (n ∈ Es 3)) / W.len ≤ y := hE3
        rwa [div_le_iff₀ hL] at this
      have hlog3 : Real.log ((3 : ℕ) : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        push_cast; linarith
      have hlo1 : 1 / W.lo ≤ 1 := by rw [div_le_one hlo]; exact hlow1
      have hlen : 1 ≤ 1 / η * (1 / Real.log W.lo) * W.len := by
        rw [one_div_mul_one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
        exact hA.le_len
      unfold Win.E
      rw [div_le_iff₀ hL]
      push_cast at h3 hlog3
      have e9 : (3 * y + 9 / η * (1 / Real.log W.lo)) * W.len =
        3 * (y * W.len) + 9 * (1 / η * (1 / Real.log W.lo) * W.len) := by ring
      rw [e9]
      linarith
    have e2 : W.E (fun n => rc S n ^ 4) ≤ C14 + 1 := by
      have e3 : W.E (fun n => rc S n ^ 4) ≤ C14 + (S.card : ℝ) ^ 4 / (W.lo * W.len) := by
        unfold Win.E
        rw [div_le_iff₀ hL]
        refine (h14 z (by linarith) S hS W hlow1 hA.lo_lt.le).trans (le_of_eq ?_)
        field_simp
      have e4 := h5 W (hA.mono (by simp))
      have e5 : W.lo ^ (-(0.01 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlow1 (by norm_num)
      have e6 : (S.card : ℝ) ^ 4 / (W.lo * W.len) ≤
          1 * Real.log W.lo ^ 0 * Real.exp (Real.sqrt (Real.log W.lo)) ^ 4 * (4 / (W.lo * W.len)) := by
        rw [pow_zero, one_mul, one_mul, div_eq_mul_one_div]
        gcongr; norm_num
      linarith
    refine (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) e1 e2).trans ?_
    have e7 : (C14 + 1) ^ (1 / 4 : ℝ) ≤ C14 + 1 := by
      calc (C14 + 1) ^ (1 / 4 : ℝ) ≤ (C14 + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = C14 + 1 := Real.rpow_one _
    have e8 : (3 * y + 9 / η * (1 / Real.log W.lo)) ^ (3 / 4 : ℝ) ≤ (3 + k) * (Y + W.edge) := by
      have g0 : 0 ≤ 9 / η * (1 / Real.log W.lo) := by positivity
      refine (rpow34_add (by positivity) g0).trans ?_
      have g1 : (3 * y) ^ (3 / 4 : ℝ) ≤ 3 * Y := by
        rw [Real.mul_rpow (by norm_num) hy]
        gcongr
        calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one _
      have g2 := rpow34_le_edge hA g0 (a := 9 / η) (by positivity) le_rfl
      rw [← hk] at g2
      have g3 : 0 ≤ k * Y := by positivity
      linarith
    calc _ ≤ (3 + k) * (Y + W.edge) * (C14 + 1) := by gcongr
      _ = _ := by ring
  -- second term
  have t2 : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      (9 * Cd + 9 * Cm) * (Y + W.edge) := by
    have b1 := h9 W (hA.mono (by simp)) S hmem
    have b2 := hdef W (hA.mono (by simp)) y hy hy1 hG1 hD z S hz hS hSA hzE
    have b3 : ms S * W.edge ≤ Cm * W.edge := by gcongr
    have b4 : 0 ≤ 9 * Cm * Y := by positivity
    linarith
  -- third term
  have t3 : W.E (fun n => ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3)) ≤ 2 * Cm * (Y + W.edge) := by
    have b1 := (abs_le.mp (hfam W (hA.mono (by simp)) S hmem1 (fun z => ind (z ∈ G3))
      (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
    have b2 : W.E (fun z => ind (z ∈ G3)) ≤ Y := le_trans hG3 hyY
    have b3 : ms S * W.edge ≤ Cm * W.edge := by gcongr
    have b4 : ms S * W.E (fun z => ind (z ∈ G3)) ≤ Cm * Y :=
      (mul_le_mul_of_nonneg_left b2 hms0).trans (mul_le_mul_of_nonneg_right hms hY)
    have b5 : 0 ≤ Cm * Y := by positivity
    have b6 : 0 ≤ Cm * W.edge := by positivity
    linarith
  have hb : W.E (badCount S) = W.E (fun n => badCount S n) := rfl
  rw [hb]
  linarith

end E424
