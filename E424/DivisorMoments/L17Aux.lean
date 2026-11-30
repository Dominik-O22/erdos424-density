module

public import E424.Defs

@[expose] public section

/-!
# Auxiliary lemmas for L17

Harmonic-sum bound and the three estimates used by the window-stability lemmas.
-/

set_option linter.style.header false

namespace E424
namespace L17Aux

open Finset

/-- Harmonic sums over `(a, b]` against the logarithm. -/
theorem harm_Ioc (a b : ℕ) (hab : a + 1 ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / n ≤ 1 / ((a : ℝ) + 1) + Real.log (b / ((a : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h : Ioc a (a + 1) = {a + 1} := Nat.Ioc_succ_singleton a
    rw [h, sum_singleton, Nat.cast_add, Nat.cast_one, div_self (by positivity), Real.log_one]
    simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / b) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((b + 1 : ℕ) : ℝ) / b by positivity)
      have e : 1 - (((b + 1 : ℕ) : ℝ) / b)⁻¹ = (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hlog : Real.log (((b + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) =
        Real.log ((b : ℝ) / ((a : ℝ) + 1)) + Real.log (((b + 1 : ℕ) : ℝ) / b) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    calc ∑ n ∈ Ioc a b, (1 : ℝ) / n + (1 : ℝ) / ((b + 1 : ℕ) : ℝ)
        ≤ 1 / ((a : ℝ) + 1) + Real.log ((b : ℝ) / ((a : ℝ) + 1)) + (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
          linarith [ih]
      _ ≤ 1 / ((a : ℝ) + 1) + Real.log ((b : ℝ) / ((a : ℝ) + 1)) +
          Real.log (((b + 1 : ℕ) : ℝ) / b) := by linarith [hstep]
      _ = 1 / ((a : ℝ) + 1) + Real.log (((b + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) := by
          rw [hlog]; ring

/-- A harmonic sum over `(A, b]` is at most `log c + c / lo`, when `lo` and `b` are below `c (A + 1)`. -/
theorem piece_bound {lo c : ℝ} (hlo : 0 < lo) (hc : 1 ≤ c) (A b : ℕ)
    (hlow : lo ≤ c * ((A : ℝ) + 1)) (hb : (b : ℝ) ≤ c * ((A : ℝ) + 1)) :
    ∑ n ∈ Ioc A b, (1 : ℝ) / n ≤ Real.log c + c / lo := by
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have hK : 0 ≤ c / lo := by positivity
  by_cases hAb : A + 1 ≤ b
  · have h := harm_Ioc A b hAb
    have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have hb1 : (A : ℝ) + 1 ≤ b := by exact_mod_cast hAb
    have h1 : 1 / ((A : ℝ) + 1) ≤ c / lo := by
      rw [div_le_div_iff₀ hA1 hlo]
      linarith
    have h2 : Real.log (b / ((A : ℝ) + 1)) ≤ Real.log c := by
      apply Real.log_le_log (div_pos (by exact_mod_cast (show 0 < b by omega)) hA1)
      rw [div_le_iff₀ hA1]
      exact hb
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    linarith

/-- Window `(lo/c, hi/c]` against `(lo, hi]`: the two sums differ by at most `log c + c / lo`. -/
theorem div_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {c : ℝ} (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |∑ n ∈ Ioc ⌊lo / c⌋₊ ⌊hi / c⌋₊, G n / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤
      Real.log c + c / lo := by
  have hc0 : 0 < c := by linarith
  set A := ⌊lo / c⌋₊ with hA
  set B := ⌊hi / c⌋₊ with hB
  set a := ⌊lo⌋₊ with ha
  set b := ⌊hi⌋₊ with hb
  have hAa : A ≤ a := Nat.floor_mono (div_le_self hlo.le hc)
  have hBb : B ≤ b := Nat.floor_mono (div_le_self (hlo.trans_le hhi).le hc)
  have hcA : lo ≤ c * ((A : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (lo / c)
    rw [← hA] at this
    rw [div_lt_iff₀ hc0] at this
    nlinarith
  have hcB : hi ≤ c * ((B : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (hi / c)
    rw [← hB] at this
    rw [div_lt_iff₀ hc0] at this
    nlinarith
  have hcA' : (a : ℝ) ≤ c * ((A : ℝ) + 1) := by
    have := Nat.floor_le hlo.le
    rw [← ha] at this
    linarith
  have hcb : (b : ℝ) ≤ c * ((B : ℝ) + 1) := by
    have := Nat.floor_le (hlo.trans_le hhi).le
    rw [← hb] at this
    linarith
  set U := Ioc A B with hU
  set V := Ioc a b with hV
  have key : ∑ n ∈ U, G n / n - ∑ n ∈ V, G n / n =
      ∑ n ∈ U \ V, G n / n - ∑ n ∈ V \ U, G n / n := by
    have e1 := Finset.sum_inter_add_sum_sdiff U V (fun n => G n / (n : ℝ))
    have e2 := Finset.sum_inter_add_sum_sdiff V U (fun n => G n / (n : ℝ))
    rw [Finset.inter_comm] at e2
    linarith
  have hK : 0 ≤ Real.log c + c / lo := by
    have := Real.log_nonneg hc
    positivity
  -- each one-sided sum lies in `[0, K]`
  have hpiece : ∀ S : Finset ℕ, S ⊆ Ioc A a ∨ S ⊆ Ioc B b →
      0 ≤ ∑ n ∈ S, G n / n ∧ ∑ n ∈ S, G n / n ≤ Real.log c + c / lo := by
    intro S hS
    have hnn : 0 ≤ ∑ n ∈ S, G n / n := Finset.sum_nonneg fun n _ => div_nonneg (h0 n) (Nat.cast_nonneg n)
    refine ⟨hnn, ?_⟩
    rcases hS with hS | hS
    · calc ∑ n ∈ S, G n / (n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / n :=
            Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg n)
        _ ≤ ∑ n ∈ Ioc A a, (1 : ℝ) / n :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ _ := piece_bound hlo hc A a hcA hcA'
    · calc ∑ n ∈ S, G n / (n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / n :=
            Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg n)
        _ ≤ ∑ n ∈ Ioc B b, (1 : ℝ) / n :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ _ := piece_bound hlo hc B b (hhi.trans hcB) hcb
  have hUV : U \ V ⊆ Ioc A a := by
    intro n hn
    obtain ⟨hnU, hnV⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hA1, hB1⟩ := Finset.mem_Ioc.mp hnU
    rw [Finset.mem_Ioc]
    refine ⟨hA1, ?_⟩
    by_contra hcon
    exact hnV (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hVU : V \ U ⊆ Ioc B b := by
    intro n hn
    obtain ⟨hnV, hnU⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hnV
    rw [Finset.mem_Ioc]
    refine ⟨?_, hb1⟩
    by_contra hcon
    exact hnU (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  obtain ⟨p1, p2⟩ := hpiece _ (Or.inl hUV)
  obtain ⟨q1, q2⟩ := hpiece _ (Or.inr hVU)
  rw [abs_le]
  constructor <;> linarith

/-- Single unit shift: the difference of the two sums is at most `2 M / (a + 1)`. -/
theorem shift_step (a b : ℕ) (G : ℕ → ℝ) {M : ℝ} (hG : ∀ n, |G n| ≤ M) :
    |∑ n ∈ Ioc a b, G (n + 1) / n - ∑ n ∈ Ioc a b, G n / n| ≤ 2 * M / ((a : ℝ) + 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG 0)
  have hA1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  by_cases hab : a + 1 ≤ b
  · -- invariant `R b`: `D b - G (b+1) / b + G (a+1) / (a+1)` stays within `M (1/(a+1) - 1/b)`
    have hR : ∀ c : ℕ, a + 1 ≤ c →
        |(∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
          G (a + 1) / ((a : ℝ) + 1)| ≤ M * (1 / ((a : ℝ) + 1) - 1 / c) := by
      intro c hc
      induction c, hc using Nat.le_induction with
      | base =>
        have h : Ioc a (a + 1) = {a + 1} := Nat.Ioc_succ_singleton a
        rw [h, sum_singleton, sum_singleton]
        push_cast
        simp
      | succ c hc ih =>
        have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
        rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
        have hstep : (∑ n ∈ Ioc a c, G (n + 1) / n + G (c + 1 + 1) / ((c + 1 : ℕ) : ℝ)
            - (∑ n ∈ Ioc a c, G n / n + G (c + 1) / ((c + 1 : ℕ) : ℝ))) -
            G (c + 1 + 1) / ((c + 1 : ℕ) : ℝ) + G (a + 1) / ((a : ℝ) + 1) =
            ((∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
              G (a + 1) / ((a : ℝ) + 1)) +
              G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hstep]
        have hgc : |G (c + 1)| ≤ M := hG _
        have hdiff : 0 ≤ 1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ) := by
          push_cast
          rw [sub_nonneg]
          apply one_div_le_one_div_of_le hc0
          linarith
        have hmul : |G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ))| ≤
            M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right hgc hdiff
        have hR_eq : M * (1 / ((a : ℝ) + 1) - 1 / ((c + 1 : ℕ) : ℝ)) =
            M * (1 / ((a : ℝ) + 1) - 1 / (c : ℝ)) + M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          push_cast
          ring
        rw [hR_eq]
        calc _ ≤ |(∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
              G (a + 1) / ((a : ℝ) + 1)| + |G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ))| :=
              abs_add_le _ _
          _ ≤ M * (1 / ((a : ℝ) + 1) - 1 / c) + M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) :=
              add_le_add ih hmul
          _ = _ := by push_cast; ring
    set D := ∑ n ∈ Ioc a b, G (n + 1) / n - ∑ n ∈ Ioc a b, G n / n with hDdef
    set Ga := G (a + 1) / ((a : ℝ) + 1) with hGa
    set Gb := G (b + 1) / (b : ℝ) with hGb
    have hb := hR b hab
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hgb : |Gb| ≤ M / b := by
      rw [hGb, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hG _) (Nat.cast_nonneg b)
    have hga : |Ga| ≤ M / ((a : ℝ) + 1) := by
      rw [hGa, abs_div, abs_of_pos hA1]
      exact div_le_div_of_nonneg_right (hG _) hA1.le
    have h4 : |D| ≤ |D - Gb + Ga| + |Gb| + |Ga| := by
      have key2 : |D| = |(D - Gb + Ga) + Gb + -Ga| := congrArg abs (by ring)
      rw [key2]
      have h5 := abs_add_le ((D - Gb + Ga) + Gb) (-Ga)
      have h6 := abs_add_le (D - Gb + Ga) Gb
      rw [abs_neg] at h5
      linarith
    calc |D| ≤ _ := h4
      _ ≤ M * (1 / ((a : ℝ) + 1) - 1 / b) + M / b + M / ((a : ℝ) + 1) := by linarith
      _ = 2 * M / ((a : ℝ) + 1) := by field_simp; ring
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
    simp only [sub_self, abs_zero]
    positivity

/-- `h` unit shifts: the window difference is at most `4 h M / lo`. -/
theorem shift_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (h : ℕ) (G : ℕ → ℝ) {M : ℝ}
    (hG : ∀ n, |G n| ≤ M) :
    |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + h) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤
      4 * h * M / lo := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG 0)
  have hlo0 : 0 < lo := by linarith
  induction h generalizing G with
  | zero => simp
  | succ h ih =>
    have hG' : ∀ n, |G (n + 1)| ≤ M := fun n => hG _
    have e : ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + (h + 1)) / n =
        ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 2
    rw [e]
    have hih := ih (fun m => G (m + 1)) hG'
    have hstep := shift_step ⌊lo⌋₊ ⌊hi⌋₊ G hG
    have hfl : (⌊lo⌋₊ : ℝ) + 1 > lo := Nat.lt_floor_add_one lo
    have h2 : 2 * M / ((⌊lo⌋₊ : ℝ) + 1) ≤ 4 * M / lo := by
      rw [div_le_div_iff₀ (by positivity) hlo0]
      nlinarith
    have hsplit : ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n -
        ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n =
        (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n -
          ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) n / n) +
        (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + 1) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hfin : 4 * ((h + 1 : ℕ) : ℝ) * M / lo = 4 * (h : ℝ) * M / lo + 4 * M / lo := by
      push_cast; ring
    rw [hfin]
    have hM4 : 4 * M / lo ≥ 0 := by positivity
    have hstep' : |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + 1) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤ 4 * M / lo :=
      hstep.trans h2
    linarith


/-- Dilation `n ↦ c n` on `(lo, hi]`: the sum of `G (c n) / n` is at most `c (∑ G n / n + log c + 1 / lo)`. -/
theorem mul_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (c * n) / n ≤
      c * (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n + (Real.log c + 1 / lo)) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hcn : 0 < c := hc
  have hlo0 : 0 < lo := by linarith
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  set a := ⌊lo⌋₊ with ha
  set b := ⌊hi⌋₊ with hb
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun n => c * n ≤ b)]
  have hU : ∑ n ∈ (Ioc a b).filter (fun n => c * n ≤ b), G (c * n) / (n : ℝ) ≤
      (c : ℝ) * ∑ n ∈ Ioc a b, G n / (n : ℝ) := by
    have e1 : ∀ n ∈ (Ioc a b).filter (fun n => c * n ≤ b),
        G (c * n) / (n : ℝ) = (c : ℝ) * (G (c * n) / ((c * n : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 0 < n := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        omega
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have hinj : Set.InjOn (fun n : ℕ => c * n) ((Ioc a b).filter (fun n => c * n ≤ b) : Set ℕ) :=
      fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hcn hxy
    rw [← Finset.sum_image (f := fun m : ℕ => G m / (m : ℝ)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hna, _⟩ := Finset.mem_Ioc.mp hn1
      rw [Finset.mem_Ioc]
      exact ⟨by nlinarith, hn2⟩
    · intro m _ _
      exact div_nonneg (h0 m) (Nat.cast_nonneg m)
  have hT : ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), G (c * n) / (n : ℝ) ≤
      Real.log c + c / lo := by
    set A := max a ⌊hi / c⌋₊ with hA
    have hsub : (Ioc a b).filter (fun n => ¬ c * n ≤ b) ⊆ Ioc A b := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn1
      rw [Finset.mem_Ioc]
      refine ⟨?_, hnb⟩
      have hfl : ⌊hi / c⌋₊ < n := by
        rw [Nat.floor_lt (div_nonneg (hlo0.le.trans hhi) hc0.le), div_lt_iff₀ hc0]
        have h3 : b + 1 ≤ c * n := by omega
        have h4 : hi < (b : ℝ) + 1 := Nat.lt_floor_add_one hi
        have h5 : ((b + 1 : ℕ) : ℝ) ≤ ((c * n : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at h5
        nlinarith
      exact max_lt hna hfl
    have hbound : ∑ n ∈ Ioc A b, (1 : ℝ) / n ≤ Real.log c + c / lo := by
      apply piece_bound hlo0 hc1 A b
      · have h1 : lo < (a : ℝ) + 1 := Nat.lt_floor_add_one lo
        have h2 : (a : ℝ) ≤ A := by exact_mod_cast le_max_left _ _
        have h3 : (A : ℝ) + 1 ≤ c * ((A : ℝ) + 1) := by nlinarith
        linarith
      · have h1 : hi < (c : ℝ) * ((A : ℝ) + 1) := by
          have h2 := Nat.lt_floor_add_one (hi / c)
          have h3 : (⌊hi / c⌋₊ : ℝ) ≤ A := by exact_mod_cast le_max_right _ _
          have h4 : hi / c < (A : ℝ) + 1 := by linarith
          rwa [div_lt_iff₀ hc0, mul_comm] at h4
        have h2 : (b : ℝ) ≤ hi := Nat.floor_le (hlo0.le.trans hhi)
        linarith
    calc ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), G (c * n) / (n : ℝ)
        ≤ ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), (1 : ℝ) / n :=
          Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 _) (Nat.cast_nonneg n)
      _ ≤ ∑ n ∈ Ioc A b, (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := hbound
  have hlogle : Real.log c ≤ c * Real.log c := by nlinarith
  have e : (c : ℝ) * (∑ n ∈ Ioc a b, G n / (n : ℝ) + (Real.log c + 1 / lo)) =
      (c : ℝ) * ∑ n ∈ Ioc a b, G n / (n : ℝ) + ((c : ℝ) * Real.log c + (c : ℝ) * (1 / lo)) := by
    ring
  rw [e]
  have e2 : (c : ℝ) / lo = (c : ℝ) * (1 / lo) := by ring
  linarith [hU, hT, hlogle, e2]

end L17Aux
end E424
