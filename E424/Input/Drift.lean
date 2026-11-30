module

public import E424.Input.Step

@[expose] public section

/-!
# Input, part 6: the potential and its drift
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

noncomputable def lam : ℝ := 2499 / 2500

noncomputable def z : ℝ := 51 / 50

/-- `c0 = 6 · 5000 · z^10`. -/
noncomputable def c0 : ℝ := 6 * (5000 * z ^ 10)

/-- The potential. -/
noncomputable def V (ν : Ex) (N : ℕ) : ℝ := ∑ κ : Fin 6, z ^ g κ ν * U κ (N % 36)

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem lam_lt : lam < 1 := by norm_num [lam]
theorem z_pos : 0 < z := by norm_num [z]
theorem one_lt_z : 1 < z := by norm_num [z]
theorem c0_nonneg : 0 ≤ c0 := by have := z_pos; unfold c0; positivity

theorem V_nonneg (ν : Ex) (N : ℕ) : 0 ≤ V ν N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_pos z_pos _).le (Nat.cast_nonneg _)

theorem le_V {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) (κ : Fin 6) : z ^ g κ ν ≤ V ν N := by
  have h1 : z ^ g κ ν * U κ (N % 36) ≤ V ν N :=
    Finset.single_le_sum (f := fun κ => z ^ g κ ν * (U κ (N % 36) : ℝ))
      (fun _ _ => mul_nonneg (zpow_pos z_pos _).le (Nat.cast_nonneg _)) (mem_univ κ)
  have h2 : (1 : ℝ) ≤ U κ (N % 36) := by exact_mod_cast U_pos κ _ (mem_Ico.2 hN)
  have h3 := zpow_pos z_pos (g κ ν)
  nlinarith

/-- `z^(g κ (ν a)) = z^(g κ ν) z^(ed κ a) / z^10`. -/
theorem zpow_g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    z ^ g κ (ν.mul a) = z ^ g κ ν * z ^ ed κ a / z ^ 10 := by
  have h := g_mul κ ν ha
  have : g κ (ν.mul a) = g κ ν + (ed κ a : ℤ) - (10 : ℕ) := by push_cast; omega
  rw [this, zpow_sub₀ z_pos.ne', zpow_add₀ z_pos.ne', zpow_natCast, zpow_natCast]

/-- Contraction of one potential, when its control is on. -/
theorem drift_pos (κ : Fin 6) {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) (hg : 0 < g κ ν) :
    ∑ r ∈ range (act ν (N % 36)), z ^ g κ (ν.mul (act ν (N % 36))) *
        (U κ ((act ν (N % 36) * N + r) % 36) : ℝ) ≤
      act ν (N % 36) * (lam ^ ell (act ν (N % 36)) * (z ^ g κ ν * U κ (N % 36))) := by
  have hl := act_letter ν (N % 36)
  have hc := cert κ _ (mem_Ico.2 hN) _ (act_mem_letters (N % 36) hg)
  have hsum : ∀ r ∈ range (act ν (N % 36)), U κ ((act ν (N % 36) * N + r) % 36) =
      U κ (act ν (N % 36) * (N % 36) - 36 + r) := fun r hr => by
    rw [(child_mod hN (mem_range.1 hr)).1]
  rw [← mul_sum, zpow_g_mul κ ν hl, sum_congr rfl fun r hr => by rw [hsum r hr], ← Nat.cast_sum]
  have he := ed_le κ hl
  set a := act ν (N % 36)
  set S := ∑ r ∈ range a, U κ (a * (N % 36) - 36 + r)
  have hp := zpow_pos z_pos (g κ ν)
  have h50 : (50 : ℝ) ^ ed κ a * 50 ^ (20 - ed κ a) = 50 ^ 10 * 50 ^ 10 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hc' : (S : ℝ) * 51 ^ ed κ a * 50 ^ (20 - ed κ a) * 2500 ^ ell a ≤
      a * 2499 ^ ell a * U κ (N % 36) * 51 ^ 10 * 50 ^ 10 := by exact_mod_cast hc
  have key : (z ^ ed κ a / z ^ 10) * S ≤ a * (lam ^ ell a * U κ (N % 36)) := by
    unfold z lam
    rw [div_pow, div_pow, div_pow, div_div_div_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < 50 ^ (20 - ed κ a) * 2500 ^ ell a := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    have e : (a : ℝ) * (2499 ^ ell a / 2500 ^ ell a * (U κ (N % 36) : ℝ)) *
        (50 ^ ed κ a * 51 ^ 10) * (50 ^ (20 - ed κ a) * 2500 ^ ell a) =
        (a * 2499 ^ ell a * (U κ (N % 36) : ℝ) * 51 ^ 10 * 50 ^ 10) * 50 ^ 10 := by
      have h3 : (2500 : ℝ) ^ ell a ≠ 0 := by positivity
      calc (a : ℝ) * (2499 ^ ell a / 2500 ^ ell a * (U κ (N % 36) : ℝ)) *
            (50 ^ ed κ a * 51 ^ 10) * (50 ^ (20 - ed κ a) * 2500 ^ ell a)
          = a * 2499 ^ ell a * (U κ (N % 36) : ℝ) * 51 ^ 10 *
            (50 ^ ed κ a * 50 ^ (20 - ed κ a)) * (2500 ^ ell a / 2500 ^ ell a) := by ring
        _ = _ := by rw [h50, div_self h3]; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_right hc' (by positivity : (0 : ℝ) ≤ 50 ^ 10)
    refine le_trans (le_of_eq ?_) h4
    ring
  calc z ^ g κ ν * z ^ ed κ a / z ^ 10 * S = z ^ g κ ν * ((z ^ ed κ a / z ^ 10) * S) := by ring
    _ ≤ z ^ g κ ν * (a * (lam ^ ell a * U κ (N % 36))) := by gcongr
    _ = _ := by ring

/-- Trivial bound, when its control is off. -/
theorem drift_nonpos (κ : Fin 6) {ν : Ex} {N : ℕ} (hg : g κ ν ≤ 0) :
    ∑ r ∈ range (act ν (N % 36)), z ^ g κ (ν.mul (act ν (N % 36))) *
        (U κ ((act ν (N % 36) * N + r) % 36) : ℝ) ≤
      act ν (N % 36) * (5000 * z ^ 10) := by
  have hl := act_letter ν (N % 36)
  have h1 : z ^ g κ (ν.mul (act ν (N % 36))) ≤ z ^ 10 := by
    have h2 := g_mul κ ν hl
    have h3 := ed_le κ hl
    rw [← zpow_natCast z 10]
    exact zpow_le_zpow_right₀ one_lt_z.le (by push_cast; omega)
  have hz := z_pos
  refine (sum_le_card_nsmul _ _ (5000 * z ^ 10) fun r _ => ?_).trans (by simp)
  rw [mul_comm]
  refine mul_le_mul ?_ h1 (zpow_pos z_pos _).le (by norm_num)
  exact_mod_cast U_le κ _

/-- **Drift inequality.** -/
theorem drift {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) :
    ∑ r ∈ range (act ν (N % 36)), V (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r) ≤
      act ν (N % 36) * (lam ^ ell (act ν (N % 36)) * V ν N + c0) := by
  unfold V
  rw [sum_comm]
  set a := act ν (N % 36) with ha
  have key : ∀ κ : Fin 6, ∑ r ∈ range a, z ^ g κ (ν.mul a) * (U κ ((a * N + r) % 36) : ℝ) ≤
      a * (lam ^ ell a * (z ^ g κ ν * U κ (N % 36)) + 5000 * z ^ 10) := by
    intro κ
    have hz := z_pos
    have hl := lam_pos
    have hz' := zpow_pos z_pos (g κ ν)
    rcases lt_or_ge 0 (g κ ν) with hg | hg
    · refine (drift_pos κ hN hg).trans ?_
      rw [← ha, mul_add]
      have : (0 : ℝ) ≤ a * (5000 * z ^ 10) := by positivity
      linarith
    · refine (drift_nonpos κ (N := N) hg).trans ?_
      rw [← ha, mul_add]
      have : (0 : ℝ) ≤ a * (lam ^ ell a * (z ^ g κ ν * U κ (N % 36))) := by positivity
      linarith
  refine (Finset.sum_le_sum fun κ _ => key κ).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, c0]
  norm_num

end E424.Inp
