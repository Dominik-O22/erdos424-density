module

public import E424.Rigidity.L25Aux

@[expose] public section

/-!
# Section 5: Lemma 25, one bootstrap step
-/

set_option linter.style.header false
open Finset

namespace E424

set_option maxHeartbeats 1000000 in
/-- **Lemma 25**, one step of the bootstrap: `y` bounds all `D_W h`, `h ≤ 54 J^6`, and `μ_W(G1)`. -/
theorem L25_step (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ y : ℝ, (∀ h ≤ 54 * J ^ 6, W.D h ≤ y) → W.mu G1 ≤ y →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ a < 54,
      Dl W (T ρ) a ≤ C * ((J : ℝ) ^ (-(2 : ℝ)) + (J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) + W.edge) := by
  set a : ℝ := 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1 with ha
  have ha1 : 1 ≤ a := by
    have : 0 ≤ 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 := by positivity
    linarith
  obtain ⟨N1, h1⟩ := tiny_le η hη a 10
  obtain ⟨N2, h2⟩ := lo_rpow_le η 1 2 one_pos
  refine ⟨4 * (|K| * (|K| + 1)) + |K| + |K| * (|K| + 2) + |K| ^ 2 + 1, by positivity, max N1 N2,
    fun W J T x hS y hD hG ρ hρ r hr => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hR := hS.rig ρ hρ
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hJ1 : (1 : ℝ) ≤ J := by have := hS.three_le; exact_mod_cast (by omega : 1 ≤ J)
  have hy : 0 ≤ y := (D_nonneg hη hA 0).trans (hD 0 (by positivity))
  have hq := h1 W (hA.mono (le_max_left _ _))
  have hq2 := h2 W (hA.mono (le_max_right _ _))
  rw [abs_of_pos hK]
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hlo _
  set l := Real.log W.lo with hldef
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  set e := 4 / (W.lo * W.len) with he
  have he0 : 0 < e := by positivity
  have hJl : (J : ℝ) ≤ K * l := hS.J_le.trans (by
    gcongr; exact Real.log_le_self (by linarith))
  have hcard : ((T ρ).card : ℝ) ≤ E := card_le_of_le (by positivity) fun s hs =>
    ⟨by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  set M := ms (T ρ) with hMdef
  set b : ℝ := M + (T ρ).card with hb
  have hb0 : 0 ≤ b := by positivity
  have hbB : b ≤ (K ^ 2 + 1) * l * E := by
    have e1 : M ≤ K * (K * l) := hR.ms_le.trans (by gcongr)
    have e2 : K * (K * l) ≤ K ^ 2 * l * E := by
      calc K * (K * l) = K ^ 2 * l * 1 := by ring
        _ ≤ _ := by gcongr
    have e3 : 1 * E ≤ l * E := by gcongr
    calc b ≤ K ^ 2 * l * E + l * E := by rw [hb]; linarith
      _ = _ := by ring
  have hBig1 : 1 ≤ (K ^ 2 + 1) * l * E := by
    have : 1 ≤ K ^ 2 + 1 := by nlinarith
    have : 1 ≤ (K ^ 2 + 1) * l := by nlinarith
    nlinarith
  have hH6 : ((J ^ 6 : ℕ) : ℝ) ≤ K ^ 6 * l ^ 6 := by
    push_cast
    calc (J : ℝ) ^ 6 ≤ (K * l) ^ 6 := by gcongr
      _ = _ := by ring
  have hmain : ∀ u : ℝ, 0 ≤ u → u ≤ ((K ^ 2 + 1) * l * E) ^ 4 → 54 * ((J ^ 6 : ℕ) : ℝ) * u * e ≤ q := by
    intro u hu0 hu
    refine le_trans ?_ hq
    calc 54 * ((J ^ 6 : ℕ) : ℝ) * u * e ≤ 54 * (K ^ 6 * l ^ 6) * ((K ^ 2 + 1) * l * E) ^ 4 * e := by
          gcongr
      _ = (54 * K ^ 6 * (K ^ 2 + 1) ^ 4) * l ^ 10 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 10 * E ^ 4 * e := by gcongr; linarith
  have t1 := hmain (b ^ 4) (by positivity) (by gcongr)
  have t2 := hmain b hb0 (hbB.trans (le_self_pow₀ hBig1 (by norm_num)))
  have heq : e ≤ q := by
    refine le_trans ?_ hq
    calc e = 1 * 1 ^ 10 * 1 ^ 4 * e := by ring
      _ ≤ a * l ^ 10 * E ^ 4 * e := by gcongr
  -- `q ≤ 1/l² ≤ 1/l ≤ edge²`
  have hed := edge_pos hA
  have hed1 := edge_le_one hA
  have hil := inv_log_le_edge hA
  have hil' : 1 / l ≤ W.edge := hil.trans (by
    rw [sq]; exact mul_le_of_le_one_left hed.le hed1)
  have hqil : l * q ≤ 1 / l := by
    rw [one_mul] at hq2
    calc l * q ≤ l * (1 / l ^ 2) := by gcongr
      _ = 1 / l := by field_simp
  have hql : q ≤ 1 / l := (le_mul_of_one_le_left hq0.le hl.le).trans hqil
  have hq1 : q ≤ 1 := by linarith
  have hcore := shift_core hη hA (T ρ) (H := J ^ 6) (Nat.one_le_pow _ _ (by have := hS.three_le; omega))
    (fun n => ind (n % 54 = r)) (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
    (fun n i => by simp only [Nat.add_mul_mod_self_left]) (y := y) (t := (J : ℝ) ^ 2) (by positivity) he
    (fun i hi => hD _ (by have := (mem_Icc.mp hi).2; gcongr)) hG hR.m4
    (hR.m2 (J ^ 6) (Nat.one_le_pow _ _ (by have := hS.three_le; omega)))
  -- simplify the three terms
  have hV : (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤
      (K + 1) * (J : ℝ) ^ (1 / 2 : ℝ) := by
    have e1 : K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e ≤ (K + 1) * (J : ℝ) ^ 2 := by
      have : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ hJ1
      linarith
    refine (Real.rpow_le_rpow (by positivity) e1 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
    gcongr
    calc (K + 1) ^ (1 / 4 : ℝ) ≤ (K + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = K + 1 := Real.rpow_one _
  have hy34 : (y + e) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) + W.edge := by
    refine (rpow34_add hy he0.le).trans ?_
    have := rpow34_le_edge hA he0.le zero_le_one (by rw [one_mul]; exact heq.trans hql)
    rw [Real.one_rpow, one_mul] at this
    linarith
  have hy340 : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  set Y := y ^ (3 / 4 : ℝ) with hY
  set R := (J : ℝ) ^ (-(1 / 2) : ℝ) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJ0 _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hJR : (J : ℝ) ^ (1 / 2 : ℝ) = R * J := by
    rw [hRdef]; nth_rewrite 3 [← Real.rpow_one (J : ℝ)]
    rw [← Real.rpow_add hJ0]; norm_num
  have hP : (J : ℝ) ^ (-(2 : ℝ)) = 1 / (J : ℝ) ^ 2 := by
    rw [Real.rpow_neg hJ0.le, one_div]; norm_num
  rw [hP]
  set P := 1 / (J : ℝ) ^ 2 with hPdef
  have hP0 : 0 < P := by positivity
  have hP1 : P ≤ 1 := by rw [hPdef, div_le_one (by positivity)]; exact one_le_pow₀ hJ1
  have c1 : 2 * ((y + e) ^ (3 / 4 : ℝ) * (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ)) ≤
      2 * (K + 1) * (R * Y + W.edge) * J := by
    calc _ ≤ 2 * ((Y + W.edge) * ((K + 1) * (J : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = 2 * (K + 1) * (R * Y + R * W.edge) * J := by rw [hJR]; ring
      _ ≤ 2 * (K + 1) * (R * Y + 1 * W.edge) * J := by gcongr
      _ = _ := by rw [one_mul]
  have c2 : 54 * ((J ^ 6 : ℕ) : ℝ) * b * e ≤ W.edge * J := by
    have : W.edge * 1 ≤ W.edge * J := by gcongr
    linarith
  have c3 : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ) + q) + (1 + e) / (J : ℝ) ^ 2 ≤
      ((K + 2) * P + K * W.edge) * J := by
    have d1 : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ)) ≤ K * P * J := by
      have : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ)) = K * P * (1 / J) := by
        rw [hPdef]; push_cast; field_simp
      rw [this]
      gcongr
      rw [div_le_iff₀ hJ0]; nlinarith
    have d2 : (J : ℝ) ^ 2 * q ≤ K * W.edge * J := by
      calc (J : ℝ) ^ 2 * q = J * q * J := by ring
        _ ≤ (K * l) * q * J := by gcongr
        _ = K * (l * q) * J := by ring
        _ ≤ K * W.edge * J := by gcongr; linarith
    have d3 : (1 + e) / (J : ℝ) ^ 2 ≤ 2 * P * J := by
      calc (1 + e) / (J : ℝ) ^ 2 = (1 + e) * P := by rw [hPdef]; ring
        _ ≤ 2 * P := by gcongr; linarith
        _ ≤ 2 * P * J := le_mul_of_one_le_right (by positivity) hJ1
    linarith
  unfold Dl
  rw [div_le_iff₀ hM]
  refine hcore.trans ((add_le_add (add_le_add c1 c2) c3).trans ?_)
  have hJM := hR.le_ms
  have hed0 := hed.le
  set D := W.edge with hDdef
  have hRY : 0 ≤ R * Y := by positivity
  calc 2 * (K + 1) * (R * Y + D) * J + D * J + ((K + 2) * P + K * D) * J
      = (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D)) * J := by ring
    _ ≤ (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D)) * (K * M) := by gcongr
    _ = (K * (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D))) * M := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hM.le
        set C := 4 * (K * (K + 1)) + K + K * (K + 2) + K ^ 2 + 1 with hC
        have hCe : C = 6 * K ^ 2 + 7 * K + 1 := by rw [hC]; ring
        have hKK : 0 ≤ K ^ 2 := sq_nonneg K
        have f1 : K * (2 * (K + 1)) ≤ C := by
          have : K * (2 * (K + 1)) = 2 * K ^ 2 + 2 * K := by ring
          linarith
        have f2 : K * (K + 2) ≤ C := by
          have : K * (K + 2) = K ^ 2 + 2 * K := by ring
          linarith
        have f3 : K * (2 * (K + 1)) + K + K * K ≤ C := by
          have : K * (2 * (K + 1)) + K + K * K = 3 * K ^ 2 + 3 * K := by ring
          linarith
        have g1 := mul_le_mul_of_nonneg_right f1 hRY
        have g2 := mul_le_mul_of_nonneg_right f2 hP0.le
        have g3 := mul_le_mul_of_nonneg_right f3 hed0
        linarith

end E424
