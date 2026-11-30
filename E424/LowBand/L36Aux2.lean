module

public import E424.LowBand.L36Aux

@[expose] public section

/-!
# Section 9: the estimate of Lemma 36 for abstract `φn`, `φy`
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- First term of Lemma 36: `∑ |φ(log n) - F n| / n` against the integral. -/
theorem L36_first {φ : ℝ → ℝ} {α β δ ς Λ K : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hlip : ∀ x x', α ≤ x → α ≤ x' → |φ x - φ x'| ≤ K * |x - x'|)
    (hδ : K * Real.exp (-α) ≤ δ) (hδ0 : 0 ≤ δ) (hς : 0 ≤ ς) (hL : β - α ≤ Λ)
    (hV : ∫ x in α..β, (F ⌊Real.exp x⌋₊ - φ x) ^ 2 ≤ ς * Λ) {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, Real.exp α ≤ n → g n = |φ (Real.log n) - F n|) :
    ∑ n ∈ Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊, g n / n ≤ 2 * (Real.sqrt ς * Λ + δ * Λ) := by
  have hΛ : 0 ≤ Λ := by linarith
  set A := ⌈Real.exp α⌉₊ with hA
  set B := ⌊Real.exp β⌋₊ with hB
  have hAe : Real.exp α ≤ A := Nat.le_ceil _
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos α)).ne'
  rcases le_total B A with hBA | hAB
  · rw [Ico_eq_empty_of_le hBA, sum_empty]
    have := Real.sqrt_nonneg ς
    positivity
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA1
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le hA0 (by exact_mod_cast hAB)
  have hαA : α ≤ Real.log A := (Real.le_log_iff_exp_le hA0).mpr hAe
  have hBβ : Real.log B ≤ β := (Real.log_le_iff_le_exp hB0).mpr (Nat.floor_le (Real.exp_pos β).le)
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log hA0 (by exact_mod_cast hAB)
  have hc : ContinuousOn φ (Set.Icc α β) :=
    continuousOn_of_lip (C := K) fun x hx y hy => hlip x y hx.1 hy.1
  obtain ⟨i1, i2⟩ := ii_F_sub hαβ hc
  have hψ : IntervalIntegrable (fun x => |F ⌊Real.exp x⌋₊ - φ x| + δ) volume α β :=
    i1.abs.add intervalIntegrable_const
  have hψ' : IntervalIntegrable (fun x => |F ⌊Real.exp x⌋₊ - φ x| + δ) volume (Real.log A) (Real.log B) := by
    refine hψ.mono_set ?_
    rw [Set.uIcc_of_le hlAB, Set.uIcc_of_le hαβ]
    exact Set.Icc_subset_Icc hαA hBβ
  refine (sum_div_le_int hA1 hAB hg0 hψ' ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · intro n hn x hx1 hx2
    have hn1 := (mem_Ico.mp hn).1
    have hnA : (A : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have hne : Real.exp α ≤ n := by linarith
    have hfl : ⌊Real.exp x⌋₊ = n := by
      refine (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨((Real.log_lt_iff_lt_exp hn0).mp hx1).le, ?_⟩
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx2
      push_cast at this; exact this
    have hαn : α ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hne
    have h1 := hlip (Real.log n) x hαn (by linarith)
    have h2 : |Real.log n - x| ≤ Real.exp (-α) := by
      have hc := (log_cell (n := n) (hA1.trans hn1)).2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have : 1 / (n : ℝ) ≤ Real.exp (-α) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos α) hne
      linarith
    have h3 : |φ (Real.log n) - φ x| ≤ δ := h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans hδ)
    rw [hfl, hg n hne]
    have h4 := abs_sub_le (φ (Real.log n)) (φ x) (F n)
    rw [abs_sub_comm (φ x)] at h4
    linarith
  · calc ∫ x in Real.log A..Real.log B, (|F ⌊Real.exp x⌋₊ - φ x| + δ)
        ≤ ∫ x in α..β, (|F ⌊Real.exp x⌋₊ - φ x| + δ) :=
          intervalIntegral.integral_mono_interval hαA hlAB hBβ
            (Filter.Eventually.of_forall fun x => by positivity) hψ
      _ = (∫ x in α..β, |F ⌊Real.exp x⌋₊ - φ x|) + (β - α) * δ := by
          rw [intervalIntegral.integral_add i1.abs intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Real.sqrt ς * Λ + δ * Λ := by
          have := cs_avg hαβ i1 i2 hς hL hV
          nlinarith

theorem L36_core {S : Finset ℕ} {φn φy : ℝ → ℝ} {a b α β ℓ t δ ςn ςy Λ Kn Ky R : ℝ} (ha0 : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (hα : α = a + ℓ) (hβ : β = b + ℓ + 2 * t) (ht : 0 ≤ t) (hab : a + 1 ≤ b)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ ℓ ≤ Real.log s ∧ Real.log s ≤ ℓ + t)
    (hβt : Real.exp (β - t) + 1 ≤ Real.exp β) (hKn : 0 ≤ Kn)
    (hn : ∀ x, α ≤ x → 0 ≤ φn x ∧ φn x ≤ 2)
    (hnl : ∀ x x', α ≤ x → α ≤ x' → |φn x - φn x'| ≤ Kn * |x - x'|)
    (hy : ∀ x, a ≤ x → 0 ≤ φy x ∧ φy x ≤ 2)
    (hyl : ∀ x x', a ≤ x → a ≤ x' → |φy x - φy x'| ≤ Ky * |x - x'|)
    (hδ : Kn * Real.exp (-a) ≤ δ) (hδ' : Real.exp (-a) ≤ δ) (hςn : 0 ≤ ςn) (hςy : 0 ≤ ςy)
    (hΛ1 : 1 ≤ Λ) (hΛ : β - α ≤ Λ)
    (hVn : ∫ x in α..β, (F ⌊Real.exp x⌋₊ - φn x) ^ 2 ≤ ςn * Λ)
    (hVy : ∫ x in a..b, (F ⌊Real.exp x⌋₊ - φy x) ^ 2 ≤ ςy * Λ)
    (hR0 : 0 ≤ R) (hR : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.exp β → rc S n ≤ R) :
    ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in a..b, |φn (x + Real.log s) - φy x| ≤
      ms S * (Real.sqrt ςy * Λ + 3 * (δ * Λ)) + R * (2 * (Real.sqrt ςn * Λ + δ * Λ)) +
        ∑ n ∈ Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊, badCount S n / n := by
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le.trans hδ'
  have hablt : a ≤ b := by linarith
  have hbaΛ : b - a ≤ Λ := by linarith
  set A := ⌈Real.exp a⌉₊ with hA
  set B := ⌊Real.exp b⌋₊ + 1 with hB
  have hea1 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have hAe : Real.exp a ≤ A := Nat.le_ceil _
  have hA0 : (0 : ℝ) < A := by linarith
  have hA1 : 1 ≤ A := by exact_mod_cast (by linarith : (1 : ℝ) ≤ A)
  have haA : a ≤ Real.log A := (Real.le_log_iff_exp_le hA0).mpr hAe
  have hAa : Real.log A ≤ a + Real.exp (-a) := by
    have h1 : (A : ℝ) ≤ Real.exp a * (1 + Real.exp (-a)) := by
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact (Nat.ceil_lt_add_one (Real.exp_pos a).le).le
    have h2 := Real.log_le_log hA0 h1
    rw [Real.log_mul (Real.exp_pos a).ne' (by positivity), Real.log_exp] at h2
    have := Real.log_le_sub_one_of_pos (x := 1 + Real.exp (-a)) (by positivity)
    linarith
  have hAb : Real.log A ≤ b := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hBb : Real.exp b < B := by rw [hB]; push_cast; exact Nat.lt_floor_add_one _
  have hB0 : (0 : ℝ) < B := (Real.exp_pos b).trans hBb
  have hbB : b ≤ Real.log B := (Real.le_log_iff_exp_le hB0).mpr hBb.le
  have hAB : A ≤ B := by
    exact_mod_cast (Real.log_le_log_iff hA0 hB0).mp (hAb.trans hbB)
  -- the truncated error
  set g : ℕ → ℝ := fun n => if Real.exp α ≤ n then |φn (Real.log n) - F n| else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · positivity
    · exact le_rfl
  have hgB : ∀ n, g n ≤ 2 := fun n => by
    simp only [hg]; split_ifs with h
    · have h0 : (0 : ℝ) < n := (Real.exp_pos α).trans_le h
      have h1 := hn _ ((Real.le_log_iff_exp_le h0).mpr h)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, F_nonneg n, F_le_one n]
    · norm_num
  set G : ℕ → ℕ → ℝ := fun s n => g n + |F n - F (n / s)| with hG
  have hG0 : ∀ s n, 0 ≤ G s n := fun s n => add_nonneg (hg0 n) (abs_nonneg _)
  have hGB : ∀ s n, G s n ≤ 3 := fun s n => by
    have := Sm35.abs_F_sub_le n (n / s)
    have := hgB n
    simp only [hG]; linarith
  -- integrability of the third term
  have hcy : ContinuousOn φy (Set.Icc a b) :=
    continuousOn_of_lip (C := Ky) fun x hx y hy => hyl x y hx.1 hy.1
  obtain ⟨i1, i2⟩ := ii_F_sub hablt hcy
  have i1' : IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ - φy x) volume (Real.log A) b := by
    refine i1.mono_set ?_
    rw [Set.uIcc_of_le hAb, Set.uIcc_of_le hablt]
    exact Set.Icc_subset_Icc haA le_rfl
  have third : ∫ x in Real.log A..b, |F ⌊Real.exp x⌋₊ - φy x| ≤ Real.sqrt ςy * Λ :=
    (intervalIntegral.integral_mono_interval haA hAb le_rfl
      (Filter.Eventually.of_forall fun x => abs_nonneg _) i1.abs).trans
      (cs_avg hablt i1 i2 hςy hbaΛ hVy)
  -- one `s`
  have one : ∀ s ∈ S, ∫ x in a..b, |φn (x + Real.log s) - φy x| ≤
      Real.sqrt ςy * Λ + 3 * (δ * Λ) + ∑ z ∈ Ico A B, G s (s * z) / z := by
    intro s hs
    obtain ⟨hs1, hsl, hsu⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hcn : ContinuousOn (fun x => |φn (x + Real.log s) - φy x|) (Set.Icc a b) := by
      refine ContinuousOn.abs (ContinuousOn.sub ?_ hcy)
      refine continuousOn_of_lip (C := Kn) fun x hx y hy => ?_
      have := hnl (x + Real.log s) (y + Real.log s) (by linarith [hx.1]) (by linarith [hy.1])
      rwa [add_sub_add_right_eq_sub] at this
    have j1 : IntervalIntegrable (fun x => |φn (x + Real.log s) - φy x|) volume a (Real.log A) :=
      (hcn.mono (Set.Icc_subset_Icc le_rfl hAb)).intervalIntegrable_of_Icc haA
    have j2 : IntervalIntegrable (fun x => |φn (x + Real.log s) - φy x|) volume (Real.log A) b :=
      (hcn.mono (Set.Icc_subset_Icc haA le_rfl)).intervalIntegrable_of_Icc hAb
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
    have p1 : ∫ x in a..Real.log A, |φn (x + Real.log s) - φy x| ≤ 2 * (δ * Λ) := by
      have := intervalIntegral.integral_mono_on haA j1 (intervalIntegrable_const (c := 2)) fun x hx => by
        have h1 := hn (x + Real.log s) (by linarith [hx.1])
        have h2 := hy x hx.1
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith
    have k1 := Sm35.integrable_floor_exp (g := fun z => G s (s * z)) (B := 3)
      (fun n => by rw [abs_of_nonneg (hG0 _ _)]; exact hGB _ _)
    have p2 : ∫ x in Real.log A..b, |φn (x + Real.log s) - φy x| ≤
        ∫ x in Real.log A..b, ((|F ⌊Real.exp x⌋₊ - φy x| + δ) + G s (s * ⌊Real.exp x⌋₊)) := by
      refine intervalIntegral.integral_mono_on hAb j2
        ((i1'.abs.add intervalIntegrable_const).add (k1 _ _)) fun x hx => ?_
      set z := ⌊Real.exp x⌋₊ with hz
      have hAx : (A : ℝ) ≤ Real.exp x := (Real.log_le_iff_le_exp hA0).mp hx.1
      have hAz : A ≤ z := Nat.le_floor hAx
      have hAz' : (A : ℝ) ≤ z := by exact_mod_cast hAz
      have hz0 : (0 : ℝ) < z := by linarith
      have hzx : Real.log z ≤ x := (Real.log_le_iff_le_exp hz0).mpr (Nat.floor_le (Real.exp_pos x).le)
      have hxz : x ≤ Real.log (z + 1 : ℕ) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
      have hd : |x + Real.log s - Real.log ((s * z : ℕ) : ℝ)| ≤ Real.exp (-a) := by
        have hc := (log_cell (n := z) (hA1.trans hAz)).2
        push_cast
        rw [Real.log_mul hs0.ne' hz0.ne', show x + Real.log s - (Real.log s + Real.log z) = x - Real.log z by ring,
          abs_of_nonneg (by linarith)]
        have : 1 / (z : ℝ) ≤ Real.exp (-a) := by
          rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos a) (by linarith)
        linarith
      have haz : a ≤ Real.log z := (Real.le_log_iff_exp_le hz0).mpr (by linarith)
      have hαsz : α ≤ Real.log ((s * z : ℕ) : ℝ) := by
        push_cast; rw [Real.log_mul hs0.ne' hz0.ne']; linarith
      have hsz : Real.exp α ≤ ((s * z : ℕ) : ℝ) :=
        (Real.le_log_iff_exp_le (by push_cast; positivity)).mp hαsz
      have q1 : |φn (x + Real.log s) - φn (Real.log ((s * z : ℕ) : ℝ))| ≤ δ :=
        (hnl _ _ (by linarith) hαsz).trans ((mul_le_mul_of_nonneg_left hd hKn).trans hδ)
      have q2 : G s (s * z) = |φn (Real.log ((s * z : ℕ) : ℝ)) - F (s * z)| + |F (s * z) - F z| := by
        simp only [hG, hg]
        rw [if_pos hsz, Nat.mul_div_cancel_left _ (by omega)]
      rw [q2]
      have r1 := abs_sub_le (φn (x + Real.log s)) (φn (Real.log ((s * z : ℕ) : ℝ))) (φy x)
      have r2 := abs_sub_le (φn (Real.log ((s * z : ℕ) : ℝ))) (F (s * z)) (φy x)
      have r3 := abs_sub_le (F (s * z)) (F z) (φy x)
      linarith
    have p3 : ∫ x in Real.log A..b, G s (s * ⌊Real.exp x⌋₊) ≤ ∑ z ∈ Ico A B, G s (s * z) / z :=
      (intervalIntegral.integral_mono_interval le_rfl hAb hbB
        (Filter.Eventually.of_forall fun x => hG0 _ _) (k1 _ _)).trans
        (Sm35.int_floor (g := fun z => G s (s * z)) (B := 3) (fun _ => hG0 _ _) (fun _ => hGB _ _) hA1 hAB)
    rw [intervalIntegral.integral_add (i1'.abs.add intervalIntegrable_const) (k1 _ _),
      intervalIntegral.integral_add i1'.abs intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at p2
    have p4 : (b - Real.log A) * δ ≤ δ * Λ := by nlinarith
    linarith
  -- sum over `s`
  set P := Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊ with hP
  have hmem : ∀ s ∈ S, ∀ z ∈ Ico A B, s * z ∈ P := by
    intro s hs z hz
    obtain ⟨hs1, hsl, hsu⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    obtain ⟨hz1, hz2⟩ := mem_Ico.mp hz
    have hAz' : (A : ℝ) ≤ z := by exact_mod_cast hz1
    have hzb : (z : ℝ) ≤ Real.exp b := (Nat.le_floor_iff (Real.exp_pos b).le).mp (by omega)
    have hsE : Real.exp ℓ ≤ s := (Real.le_log_iff_exp_le hs0).mp hsl
    have hsE' : (s : ℝ) ≤ Real.exp (ℓ + t) := (Real.log_le_iff_le_exp hs0).mp hsu
    rw [hP, mem_Ico]
    constructor
    · refine Nat.ceil_le.mpr ?_
      rw [hα, add_comm, Real.exp_add]; push_cast
      exact mul_le_mul hsE (by linarith) (Real.exp_pos a).le hs0.le
    · refine Nat.le_floor ?_
      refine le_trans ?_ hβt
      push_cast
      have : (s : ℝ) * z ≤ Real.exp (ℓ + t) * Real.exp b :=
        mul_le_mul hsE' hzb z.cast_nonneg (Real.exp_pos _).le
      rw [← Real.exp_add, show ℓ + t + b = β - t by rw [hβ]; ring] at this
      linarith
  have hdil := dilate_sum_le (S := S) (Z := Ico A B) (P := P) hG0 (fun s hs => (hS s hs).1) hmem
  have hfirst : ∑ n ∈ P, g n / n ≤ 2 * (Real.sqrt ςn * Λ + δ * Λ) := by
    refine L36_first (φ := φn) (by linarith) hKn hnl ?_ hδ0 hςn hΛ hVn hg0 fun n hn => if_pos hn
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKn).trans hδ
    linarith
  have hsplit : ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n ≤
      R * ∑ n ∈ P, g n / n + ∑ n ∈ P, badCount S n / n := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn' := mem_Ico.mp hn
    have hn1 : 1 ≤ n := by
      have := Nat.ceil_pos.mpr (Real.exp_pos α)
      omega
    have hnβ : (n : ℝ) ≤ Real.exp β := (Nat.le_floor_iff (Real.exp_pos β).le).mp hn'.2.le
    have e : ∑ s ∈ S with s ∣ n, G s n = rc S n * g n + badCount S n := by
      simp only [hG]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, badCount_eq]; rfl
    rw [e, add_div, mul_div_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_right (hR n hn1 hnβ) ?_) le_rfl
    exact div_nonneg (hg0 n) n.cast_nonneg
  calc ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in a..b, |φn (x + Real.log s) - φy x|
      ≤ ∑ s ∈ S, 1 / (s : ℝ) * (Real.sqrt ςy * Λ + 3 * (δ * Λ) + ∑ z ∈ Ico A B, G s (s * z) / z) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (one s hs) (by positivity)
    _ = ms S * (Real.sqrt ςy * Λ + 3 * (δ * Λ)) + ∑ s ∈ S, 1 / (s : ℝ) * ∑ z ∈ Ico A B, G s (s * z) / z := by
        simp_rw [mul_add (1 / ((_ : ℕ) : ℝ)) (Real.sqrt ςy * Λ + 3 * (δ * Λ))]
        rw [sum_add_distrib, ← sum_mul]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hfirst hR0
        linarith

end E424
