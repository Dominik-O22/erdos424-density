module

public import E424.MacroRigidity.L27Aux

@[expose] public section

/-!
# Section 6: pointwise identities for Lemma 27 (a) and (c)
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `Bad⁺(n) = #{s ∣ n : F n > F (n/s)}` is controlled by `r_S(n) 1_{3n ∈ E_3}` and the sum
over `s ∣ n` of `1_{n/s ∈ G_3}`. -/
theorem badPlus_le (S : Finset ℕ) (hS : ∀ s ∈ S, s ∈ A ∧ s % 9 ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) ≤
      rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3) := by
  rw [rc_eq_sum', Finset.sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  rw [mem_filter] at hs
  obtain ⟨hsS, hsd⟩ := hs
  obtain ⟨hsA, hs9⟩ := hS s hsS
  have hz : 1 ≤ n / s := Nat.div_pos (Nat.le_of_dvd (by omega) hsd) (Nat.pos_of_dvd_of_pos hsd (by omega))
  have hsn : s * (n / s) = n := Nat.mul_div_cancel' hsd
  rw [one_mul]
  refine (ind_mono (q := 3 * n ∈ Es 3 ∨ n / s ∈ G3) fun h => ?_).trans (ind_or_le _ _)
  by_contra hcon
  push Not at hcon
  have := F_mul_le_of_not_bad hsA hs9 hz (by rw [hsn]; exact hcon.1) hcon.2
  rw [hsn] at this
  exact absurd h (not_lt.mpr this)

/-- Pointwise form of the identity `|a - b| = (b - a) + 2 (a - b)⁺` for 0/1 values, summed over `s ∣ n`. -/
theorem badCount_eq_id (S : Finset ℕ) (n : ℕ) :
    badCount S n = (∑ s ∈ S with s ∣ n, F (n / s)) - F n * rc S n
      + 2 * ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) := by
  rw [rc_eq_sum', mul_sum, badCount, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases f_eq_zero_or_one (3 * n) with h | h <;>
  rcases f_eq_zero_or_one (3 * (n / s)) with h' | h' <;>
  simp [F, h, h', ind] <;> norm_num

/-- Error budget of Lemma 27: with `e0 = e a τ / (100 (B+1)(C+1))`, the Proposition D terms and the
three small terms (each at most `q = a τ e / 10` after multiplying by `C`) sum to at most `m e / 2`. -/
theorem L27_budget {B C e a τ m e0 q X1 X2 X3 : ℝ} (hB0 : 0 ≤ B) (hC : 0 < C) (he : 0 < e)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hm : a * τ ≤ m)
    (hmpos : 0 < m) (he0 : e0 = e * a * τ / (100 * (B + 1) * (C + 1))) (hq : q = a * τ * e / 10)
    (t1 : C * X1 ≤ q) (t2 : C * X2 ≤ q) (t3 : C * X3 ≤ q) :
    2 * (6 * B * e0 + m * e0) + C * (X1 + B * e0 + X2 + X3) ≤ m * e / 2 := by
  have hBC := mul_nonneg hB0 hC.le
  have hKexp : (B + 1) * (C + 1) = B * C + B + C + 1 := by ring
  have hKpos : 0 < (B + 1) * (C + 1) := by rw [hKexp]; linarith
  have hKge : 1 ≤ (B + 1) * (C + 1) := by rw [hKexp]; linarith
  have hKk : (12 + C) * B ≤ 12 * ((B + 1) * (C + 1)) := by rw [hKexp]; nlinarith
  have he0pos : 0 < e0 := by rw [he0]; positivity
  have hK : e0 * (100 * ((B + 1) * (C + 1))) = e * a * τ := by
    rw [he0]; field_simp
  have hr1 : (12 + C) * B * e0 ≤ 12 / 100 * (e * a * τ) :=
    calc (12 + C) * B * e0 ≤ 12 * ((B + 1) * (C + 1)) * e0 :=
          mul_le_mul_of_nonneg_right hKk he0pos.le
      _ = 12 / 100 * (e0 * (100 * ((B + 1) * (C + 1)))) := by ring
      _ = _ := by rw [hK]
  have haτ : a * τ ≤ 1 / 100 := by nlinarith
  have hr2 : e0 ≤ e / 10000 := by
    have h1 : e0 * 100 ≤ e0 * (100 * ((B + 1) * (C + 1))) := by nlinarith
    rw [hK] at h1
    nlinarith [mul_le_mul_of_nonneg_left haτ he.le]
  have h3 : e * (a * τ) ≤ e * m := mul_le_mul_of_nonneg_left hm he.le
  have e2 : m * e0 ≤ m * (e / 10000) := mul_le_mul_of_nonneg_left hr2 hmpos.le
  have e3 : q = a * τ * e / 10 := hq
  have e1 : C * (X1 + B * e0 + X2 + X3) = C * X1 + C * B * e0 + C * X2 + C * X3 := by ring
  nlinarith

/-- The edge term of `E_div_diff`: `4 c / lo' ≤ e / 2` for `c ≤ lo^0.01`, `lo' ≥ lo^0.5`, `lo^0.49 ≥ 8/e`. -/
theorem L27_small {lo e c lo' : ℝ} (hlo : 1 ≤ lo) (he : 0 < e) (hc : c ≤ lo ^ (0.01 : ℝ))
    (hlo' : lo ^ (0.5 : ℝ) ≤ lo') (hpos : 0 < lo') (h : 8 / e ≤ lo ^ (0.49 : ℝ)) :
    4 * c / lo' ≤ e / 2 := by
  have hlo0 : 0 < lo := by linarith
  rw [div_le_iff₀ hpos]
  have h8 : 8 ≤ lo ^ (0.49 : ℝ) * e := by
    have := (div_le_iff₀ he).mp h; linarith
  have h9 : lo ^ (0.5 : ℝ) = lo ^ (0.49 : ℝ) * lo ^ (0.01 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have h10 : 0 ≤ lo ^ (0.01 : ℝ) := Real.rpow_nonneg hlo0.le _
  have h11 := mul_le_mul_of_nonneg_left hlo' (by positivity : 0 ≤ e / 2)
  have h12 := mul_le_mul_of_nonneg_right h8 h10
  rw [h9] at h11
  nlinarith

/-- Final arithmetic of Lemma 27, abstracted over the window averages. -/
theorem L27_final {m β ε ε' e t X Z Sig Efr err Bad Ebc : ℝ} (hm : 0 < m) (he : 0 < e) (hE : β - ε' ≤ X)
    (hid : Ebc = Sig - Efr + 2 * Bad) (hrc : m * X - err ≤ Efr) (hSig1 : Sig ≤ m * (β + ε))
    (hSig2 : Sig ≤ m * (Z + (t + e / 2))) (hbc0 : 0 ≤ Ebc) (hT : 2 * Bad + err ≤ m * e / 2) :
    Ebc / m ≤ ε + ε' + e ∧ β - ε' - e - t ≤ Z := by
  have h1 : m * (β - ε') ≤ m * X := mul_le_mul_of_nonneg_left hE hm.le
  constructor
  · rw [div_le_iff₀ hm]
    nlinarith [mul_pos hm he]
  · have : m * (β - ε' - e - t) ≤ m * Z := by nlinarith
    exact le_of_mul_le_mul_left this hm

end E424
