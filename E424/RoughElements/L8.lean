module

public import E424.RoughElements.L7
public import E424.RoughElements.L8Aux

@[expose] public section

/-!
# Section 3 of the outline: L8
-/

set_option linter.style.header false
open Finset

namespace E424

namespace LS

theorem coprime_q {m : ℕ} (h6 : m.Coprime 6) (h35 : m.Coprime 35) : m.Coprime Inp.q := by
  have h2 : m.Coprime 2 := h6.coprime_dvd_right (by norm_num)
  have h3 : m.Coprime 3 := h6.coprime_dvd_right (by norm_num)
  have h5 : m.Coprime 5 := h35.coprime_dvd_right (by norm_num)
  have h7 : m.Coprime 7 := h35.coprime_dvd_right (by norm_num)
  unfold Inp.q
  exact ((h2.pow_right _).mul_right (h3.pow_right _)).mul_right (h5.pow_right _) |>.mul_right (h7.pow_right _)

theorem coprime_84 {m : ℕ} (k : ℕ) (h6 : m.Coprime 6) (h35 : m.Coprime 35) :
    m.Coprime (84 * 6 ^ k) := by
  have h3 : m.Coprime 3 := h6.coprime_dvd_right (by norm_num)
  have h7 : m.Coprime 7 := h35.coprime_dvd_right (by norm_num)
  have h2 : m.Coprime 2 := h6.coprime_dvd_right (by norm_num)
  have h84 : m.Coprime (2 * 2 * 3 * 7) := ((h2.mul_right h2).mul_right h3).mul_right h7
  exact (by simpa using h84 : m.Coprime 84).mul_right (h6.pow_right _)

/-- `e(ξ s(x) / e)` splits into an additive character of `x` and a function of `x mod P`. -/
theorem ee_sfun {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) (e ξ : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    ee ((ξ : ℝ) / e * sfun P k o x) =
      ee (-((ξ : ℝ) / e * (84 * o (x % P) + 1))) * ee (((84 * 6 ^ k : ℕ) : ℝ) * ξ / e * x) := by
  have h1 := ho (x % P)
  have h2 : 6 ^ k * 1 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ hx
  have h3 : ((sfun P k o x : ℕ) : ℝ) = 84 * (6 ^ k * x - o (x % P)) - 1 := by
    unfold sfun
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← ee_add, h3]
  congr 1
  push_cast
  ring

end LS

open LS

/-- **Lemma 8**, bilinear large sieve, with the characters hidden: `w e` is `∑*_ξ W(ξ/e)`, and
`N_d = (|𝒵||𝒞| + ∑_{e ∣ d, e > 1} w e) / d`. (`w` is determined by Möbius inversion.) -/
theorem L8 : ∃ C > 0, ∀ (P : ℕ), Squarefree P → P.Coprime 6 → 35 ∣ P →
    ∀ (k : ℕ) (o : ℕ → ℕ), (∀ i, o i < 6 ^ k) → ∀ n ≥ 1, ∀ (α κ Z : ℝ) (𝒵 𝒞 : Finset ℕ),
    0 < α → 0 < κ → 1 ≤ Z →
    (∀ z ∈ 𝒵, 1 ≤ z ∧ (z : ℝ) ≤ Z) → α * Z / 2 ≤ 𝒵.card →
    (∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n) → κ * (Inp.q ^ n : ℕ) ≤ 𝒞.card →
    ∃ w : ℕ → ℝ,
      (∀ d ≥ 1, d.Coprime (6 * P) →
        (((𝒵 ×ˢ 𝒞).filter fun p => d ∣ sfun P k o (Inp.q ^ n * p.1 - p.2)).card : ℝ) =
          (𝒵.card * 𝒞.card + ∑ e ∈ d.divisors.erase 1, w e) / d) ∧
      ∀ E : ℕ, 1 ≤ E → 4 * (E : ℝ) ^ 2 * P ≤ (Inp.q ^ n : ℕ) → 4 * (E : ℝ) ^ 2 * P ≤ Z →
        ∑ e ∈ Ioc E (2 * E) with e.Coprime (6 * P), |w e| ≤
          Real.sqrt (C / (α * κ)) * (𝒵.card * 𝒞.card) := by
  obtain ⟨C1, hC1, hT1⟩ := T1_large_sieve
  refine ⟨420 * C1 ^ 2, by positivity, ?_⟩
  intro P hsq hP6 h35 k o ho n hn α κ Z 𝒵 𝒞 hα hκ hZ h𝒵 h𝒵c h𝒞 h𝒞c
  set Q := Inp.q ^ n with hQdef
  have hP0 : 0 < P := hsq.ne_zero.bot_lt
  have hx : ∀ z ∈ 𝒵, ∀ c ∈ 𝒞, 1 ≤ Q * z - c ∧ c ≤ Q * z := by
    intro z hz c hc
    have h1 := (h𝒞 c hc).2
    have h2 : Q * 1 ≤ Q * z := Nat.mul_le_mul_left _ (h𝒵 z hz).1
    omega
  set S : ℕ × ℕ → ℕ := fun p => sfun P k o (Q * p.1 - p.2) with hS
  set W : ℕ → ℕ → ℂ := fun e ξ => ∑ p ∈ 𝒵 ×ˢ 𝒞, ee ((ξ : ℝ) / e * S p) with hW
  set wc : ℕ → ℂ := fun e => ∑ ξ ∈ range e with ξ.Coprime e, W e ξ with hwc
  refine ⟨fun e => (wc e).re, ?_, ?_⟩
  · intro d hd _
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h1 : ((((𝒵 ×ˢ 𝒞).filter fun p => d ∣ S p).card : ℂ)) * d = ∑ e ∈ d.divisors, wc e := by
      have h2 : ∀ p : ℕ × ℕ, (if d ∣ S p then (d : ℂ) else 0) =
          ∑ e ∈ d.divisors, ∑ ξ ∈ range e with ξ.Coprime e, ee ((ξ : ℝ) / e * S p) := by
        intro p
        have := sum_ee_range (d := d) hd (S p : ℤ)
        simp only [Int.natCast_dvd_natCast] at this
        rw [← this]
        exact sum_range_eq_sum_reduced hd fun y => ee (y * ((S p : ℤ) : ℝ))
      rw [card_filter, Nat.cast_sum, sum_mul]
      have h3 : ∀ p ∈ 𝒵 ×ˢ 𝒞, ((if d ∣ S p then 1 else 0 : ℕ) : ℂ) * d =
          if d ∣ S p then (d : ℂ) else 0 := fun p _ => by split_ifs <;> simp
      rw [sum_congr rfl h3]
      simp_rw [h2]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
    have h4 : wc 1 = (𝒵.card * 𝒞.card : ℂ) := by
      simp [hwc, hW, ee_zero]
    rw [← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega)), h4] at h1
    rw [eq_div_iff hd0]
    have h5 := congrArg Complex.re h1
    simpa using h5
  · intro E hE hEQ hEZ
    obtain ⟨P', rfl⟩ := h35
    have hP'0 : 0 < P' := Nat.pos_of_mul_pos_left hP0
    have hP'6 : P'.Coprime 6 := hP6.coprime_dvd_left (Dvd.intro_left _ rfl)
    have hP'35 : P'.Coprime 35 := ((Nat.squarefree_mul_iff.mp hsq).1).symm
    obtain ⟨Q', hQ'⟩ : 35 ∣ Q :=
      (show 35 ∣ Inp.q by decide +kernel).trans (dvd_pow_self _ (by omega))
    have hvZ : Q'.Coprime P' :=
      (((coprime_q hP'6 hP'35).pow_right n).coprime_dvd_right (Dvd.intro_left _ hQ'.symm)).symm
    have hcop : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → e.Coprime 6 ∧ e.Coprime 35 := fun e he =>
      ⟨he.coprime_dvd_right (Dvd.intro _ rfl),
        he.coprime_dvd_right ⟨6 * P', by ring⟩⟩
    set u := 84 * 6 ^ k with hu
    have huC : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → u.Coprime e := fun e he =>
      (coprime_84 k (hcop e he).1 (hcop e he).2).symm
    have huZ : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → (Q * u).Coprime e := fun e he =>
      (((coprime_q (hcop e he).1 (hcop e he).2).pow_right n).mul_right
        (coprime_84 k (hcop e he).1 (hcop e he).2)).symm
    have hQ0 : 0 < Q := pow_pos (by decide) n
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have hP'R : (0 : ℝ) < P' := by exact_mod_cast hP'0
    set γ : (Σ _ : ℕ, ℕ) → ℕ → ℝ := fun i a => (u : ℝ) * i.2 / i.1 + a / (35 * P' : ℕ) with hγ
    -- pointwise bound
    have hpt : ∀ e ξ : ℕ, ‖W e ξ‖ ≤ ∑ a ∈ range (35 * P'),
        ‖hat 𝒵 (Q * γ ⟨e, ξ⟩ a)‖ * ‖hat 𝒞 (γ ⟨e, ξ⟩ a)‖ := by
      intro e ξ
      have h := bilinear_le hP0
        (fun i => ee (-((ξ : ℝ) / e * (84 * o i + 1)))) (fun i => (norm_ee _).le)
        ((u : ℝ) * ξ / e) Q 𝒵 𝒞 (fun z hz c hc => (hx z hz c hc).2)
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [mem_product] at hp
      exact ee_sfun ho e ξ (hx _ hp.1 _ hp.2).1
    -- the sum over `𝒞`
    have hsumC : ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'), ‖hat 𝒞 (γ i a)‖ ^ 2 ≤
        C1 * (2 * Q) * 𝒞.card := by
      have h := sieve_sum hT1 (v := 1) hE hP0 dvd_rfl (Nat.coprime_one_left _) huC 𝒞 Q
        (fun c hc => (h𝒞 c hc).2)
      simp only [Nat.cast_one, one_mul] at h
      refine h.trans ?_
      gcongr
      linarith
    -- the sum over `𝒵`
    have hsumZ : ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'), ‖hat 𝒵 (Q * γ i a)‖ ^ 2 ≤
        35 * (C1 * (3 * Z) * 𝒵.card) := by
      have h := sieve_sum hT1 (P := 35 * P') (v := Q') hE hP'0 (Dvd.intro_left _ rfl) hvZ huZ 𝒵
        (⌊Z⌋₊ + 1) (fun z hz => Nat.lt_succ_of_le (Nat.le_floor (h𝒵 z hz).2))
      have hfold : ∀ i : (Σ _ : ℕ, ℕ), ∑ a ∈ range (35 * P'), ‖hat 𝒵 (Q * γ i a)‖ ^ 2 =
          35 * ∑ a ∈ range P',
            ‖hat 𝒵 (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P')‖ ^ 2 := by
        intro i
        have hpt' : ∀ a : ℕ, Q * γ i a =
            ((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P' := by
          intro a
          have hQ'' : (Q : ℝ) = 35 * Q' := by exact_mod_cast hQ'
          simp only [hγ]
          rw [mul_add]
          congr 1
          · push_cast; ring
          · rw [hQ'']; push_cast; field_simp
        simp_rw [hpt']
        have := sum_range_periodic (fun a : ℕ =>
          ‖hat 𝒵 (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P')‖ ^ 2) P' ?_ 35
        · simpa using this
        · intro m x
          congr 2
          refine sum_congr rfl fun z _ => ?_
          rw [← ee_add_int _ (z * Q' * m : ℤ)]
          rw [← ee_add_int (z * (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * x / P'))
            (z * Q' * m * 2 : ℤ)]
          congr 1
          push_cast
          field_simp
          ring
      simp_rw [hfold]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
      have hfl : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
      have : 4 * (E : ℝ) ^ 2 * P' ≤ Z := by
        refine le_trans ?_ hEZ
        push_cast
        have : 0 ≤ 4 * (E : ℝ) ^ 2 * P' := by positivity
        linarith
      gcongr
      push_cast
      linarith
    -- conclusion
    have hstep : ∑ e ∈ Ioc E (2 * E) with e.Coprime (6 * (35 * P')), |(wc e).re| ≤
        ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'),
          ‖hat 𝒵 (Q * γ i a)‖ * ‖hat 𝒞 (γ i a)‖ := by
      rw [fracs, sum_sigma]
      refine sum_le_sum fun e _ => (Complex.abs_re_le_norm _).trans ?_
      refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ => hpt e ξ)
    refine hstep.trans ?_
    rw [← sum_product'] at hsumC hsumZ ⊢
    have hCS := sum_mul_sq_le_sq_mul_sq (fracs E (35 * P') ×ˢ range (35 * P'))
      (fun p => ‖hat 𝒵 (Q * γ p.1 p.2)‖) (fun p => ‖hat 𝒞 (γ p.1 p.2)‖)
    have hprod := mul_le_mul hsumZ hsumC (sum_nonneg fun _ _ => by positivity)
      (by positivity : 0 ≤ 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)))
    have hfin : 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)) * (C1 * (2 * Q) * 𝒞.card) ≤
        420 * C1 ^ 2 / (α * κ) * (𝒵.card * 𝒞.card : ℝ) ^ 2 := by
      have h1 : Z ≤ 2 * 𝒵.card / α := by rw [le_div_iff₀ hα]; linarith
      have h2 : (Q : ℝ) ≤ 𝒞.card / κ := by rw [le_div_iff₀ hκ]; linarith
      calc 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)) * (C1 * (2 * Q) * 𝒞.card)
          ≤ 35 * (C1 * (3 * (2 * 𝒵.card / α)) * (𝒵.card : ℝ)) *
            (C1 * (2 * (𝒞.card / κ)) * 𝒞.card) := by gcongr
        _ = _ := by field_simp; ring
    have hsq' := (hCS.trans hprod).trans hfin
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 𝒵.card * 𝒞.card),
      ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq'

end E424

