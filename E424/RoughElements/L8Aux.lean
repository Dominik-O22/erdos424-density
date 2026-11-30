module

public import E424.Tools.T1

@[expose] public section

/-!
# Auxiliary lemmas for Lemma 8: additive characters, reduced fractions, the two large sieve sums
-/

set_option linter.style.header false
open Finset

namespace E424.LS

theorem ee_eq_one {x : ℝ} (h : ee x = 1) : ∃ k : ℤ, x = k := by
  unfold ee at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have h1 : (((2 * Real.pi * x : ℝ) : ℂ)) = ((2 * Real.pi * k : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
    push_cast
    ring
  have h2 : 2 * Real.pi * x = 2 * Real.pi * k := by exact_mod_cast h1
  exact mul_left_cancel₀ (by positivity) h2

theorem ee_zero : ee 0 = 1 := by simpa using ee_int 0

theorem ee_nat_mul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  induction n with
  | zero => simp [ee_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← ee_add]
    congr 1
    push_cast
    ring

/-- Orthogonality of additive characters. -/
theorem sum_ee_range {d : ℕ} (hd : 0 < d) (s : ℤ) :
    ∑ ξ ∈ range d, ee ((ξ : ℝ) / d * s) = if (d : ℤ) ∣ s then (d : ℂ) else 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hterm : ∀ ξ : ℕ, ee ((ξ : ℝ) / d * s) = ee ((s : ℝ) / d) ^ ξ := by
    intro ξ
    rw [← ee_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : (((d : ℤ) * t : ℤ) : ℝ) / d = (t : ℤ) := by push_cast; field_simp
    rw [this, ee_int]
    simp
  · have hne : ee ((s : ℝ) / d) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := ee_eq_one h1
      rw [div_eq_iff hd'] at hk
      exact h ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
    rw [geom_sum_eq hne, ← ee_nat_mul, mul_div_cancel₀ _ hd', ee_int, sub_self, zero_div]

/-- Grouping the fractions `ξ / d` by reduced denominator. -/
theorem sum_range_eq_sum_reduced {d : ℕ} (hd : 0 < d) (G : ℝ → ℂ) :
    ∑ ξ ∈ range d, G ((ξ : ℝ) / d) =
      ∑ e ∈ d.divisors, ∑ ξ ∈ range e with ξ.Coprime e, G ((ξ : ℝ) / e) := by
  have hmaps : ∀ ξ ∈ range d, d / ξ.gcd d ∈ d.divisors := fun ξ _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hd.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨⟨t, rfl⟩, -⟩ := Nat.mem_divisors.mp he
  have he0 : 0 < e := Nat.pos_of_mul_pos_right hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left hd
  have hfib : ∀ ξ ∈ (range (e * t)).filter (fun ξ => e * t / ξ.gcd (e * t) = e),
      ∃ η, ξ = η * t ∧ η < e ∧ η.Coprime e := by
    intro ξ hξ
    rw [mem_filter, mem_range] at hξ
    have hg0 : 0 < ξ.gcd (e * t) := Nat.gcd_pos_of_pos_right _ hd
    have hg : ξ.gcd (e * t) = t := by
      have := Nat.eq_mul_of_div_eq_left (Nat.gcd_dvd_right ξ (e * t)) hξ.2
      exact (Nat.eq_of_mul_eq_mul_left he0 this).symm
    obtain ⟨η, hη⟩ : t ∣ ξ := hg ▸ Nat.gcd_dvd_left ξ (e * t)
    rw [mul_comm] at hη
    subst hη
    refine ⟨η, rfl, Nat.lt_of_mul_lt_mul_right hξ.1, ?_⟩
    rw [Nat.gcd_mul_right] at hg
    exact Nat.eq_of_mul_eq_mul_right ht0 (by rw [hg, one_mul])
  refine sum_nbij' (fun ξ => ξ / t) (fun η => η * t) ?_ ?_ ?_ ?_ ?_
  · intro ξ hξ
    obtain ⟨η, rfl, h1, h2⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0, mem_filter, mem_range]
    exact ⟨h1, h2⟩
  · intro η hη
    rw [mem_filter, mem_range] at hη ⊢
    refine ⟨Nat.mul_lt_mul_of_pos_right hη.1 ht0, ?_⟩
    rw [Nat.gcd_mul_right, hη.2.gcd_eq_one, one_mul, Nat.mul_div_cancel _ ht0]
  · intro ξ hξ
    obtain ⟨η, rfl, -, -⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0]
  · intro η _
    exact Nat.mul_div_cancel _ ht0
  · intro ξ hξ
    obtain ⟨η, rfl, -, -⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0]
    congr 1
    have : (t : ℝ) ≠ 0 := by positivity
    push_cast
    exact mul_div_mul_right _ _ this

/-- `∑_{z ∈ S} e(zγ)`. -/
noncomputable def hat (S : Finset ℕ) (γ : ℝ) : ℂ := ∑ z ∈ S, ee (z * γ)

/-- A weight depending on `x mod P` costs only a sum over the characters mod `P`. -/
theorem bilinear_le {P : ℕ} (hP : 0 < P) (φ : ℕ → ℂ) (hφ : ∀ i, ‖φ i‖ ≤ 1) (β : ℝ)
    (Q : ℕ) (𝒵 𝒞 : Finset ℕ) (hQ : ∀ z ∈ 𝒵, ∀ c ∈ 𝒞, c ≤ Q * z) :
    ‖∑ p ∈ 𝒵 ×ˢ 𝒞, φ ((Q * p.1 - p.2) % P) * ee (β * (Q * p.1 - p.2 : ℕ))‖ ≤
      ∑ a ∈ range P, ‖hat 𝒵 (Q * (β + a / P))‖ * ‖hat 𝒞 (β + a / P)‖ := by
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  set φh : ℕ → ℂ := fun a => 1 / P * ∑ i ∈ range P, φ i * ee ((a : ℝ) / P * (-i : ℤ)) with hφh
  have hφh1 : ∀ a, ‖φh a‖ ≤ 1 := by
    intro a
    rw [hφh, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div,
      inv_mul_le_iff₀ (by exact_mod_cast hP), mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
    · rw [norm_mul, norm_ee, mul_one]; exact hφ i
    · simp
  have hexp : ∀ x : ℕ, φ (x % P) = ∑ a ∈ range P, φh a * ee ((a : ℝ) / P * x) := by
    intro x
    have h1 : ∀ a ∈ range P, φh a * ee ((a : ℝ) / P * x) =
        1 / P * ∑ i ∈ range P, φ i * ee ((a : ℝ) / P * (x - i : ℤ)) := by
      intro a _
      rw [hφh, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← ee_add]
      congr 2
      push_cast
      ring
    rw [sum_congr rfl h1, ← mul_sum, sum_comm]
    simp_rw [← mul_sum, sum_ee_range hP]
    rw [sum_eq_single (x % P)]
    · rw [if_pos]
      · field_simp
      · exact (Nat.modEq_iff_dvd.mp (Nat.mod_modEq x P))
    · intro i hi hne
      rw [if_neg, mul_zero]
      intro hdvd
      refine hne ?_
      have : i % P = x % P := Nat.modEq_iff_dvd.mpr hdvd
      rwa [Nat.mod_eq_of_lt (mem_range.mp hi)] at this
    · intro h
      exact absurd (mem_range.mpr (Nat.mod_lt _ hP)) h
  have hmain : ∑ p ∈ 𝒵 ×ˢ 𝒞, φ ((Q * p.1 - p.2) % P) * ee (β * (Q * p.1 - p.2 : ℕ)) =
      ∑ a ∈ range P, φh a * (hat 𝒵 (Q * (β + a / P)) * starRingEnd ℂ (hat 𝒞 (β + a / P))) := by
    simp_rw [hexp, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hat, hat, map_sum, sum_mul_sum, ← sum_product', mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_product] at hp
    rw [conj_ee, mul_assoc, ← ee_add, ← ee_add, Nat.cast_sub (hQ _ hp.1 _ hp.2)]
    congr 2
    push_cast
    ring
  rw [hmain]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul (φh a), norm_mul (hat _ _), Complex.norm_conj]
  exact mul_le_of_le_one_left (by positivity) (hφh1 a)

/-- Spacing of the points `uξ/e + va/R`. -/
theorem points_sep {E R u v e e' ξ ξ' a a' : ℕ} (he0 : 0 < e) (he0' : 0 < e') (hR : 0 < R)
    (he : e ≤ 2 * E) (he' : e' ≤ 2 * E) (heR : e.Coprime R) (heR' : e'.Coprime R)
    (hu : u.Coprime e) (hu' : u.Coprime e') (hv : v.Coprime R) (hξ : ξ < e) (hξ' : ξ' < e')
    (hξe : ξ.Coprime e) (hξe' : ξ'.Coprime e') (ha : a < R) (ha' : a' < R)
    (hne : ¬ (e = e' ∧ ξ = ξ' ∧ a = a')) (k : ℤ) :
    1 / (4 * (E : ℝ) ^ 2 * R) ≤
      |((u : ℝ) * ξ / e + (v : ℝ) * a / R) - ((u : ℝ) * ξ' / e' + (v : ℝ) * a' / R) - k| := by
  set num : ℤ := u * ξ * e' * R + v * a * e * e' - u * ξ' * e * R - v * a' * e * e' - k * e * e' * R
    with hnum
  have hnum0 : num ≠ 0 := by
    intro h0
    have key : ∀ {e e' ξ : ℕ}, e.Coprime R → u.Coprime e → ξ.Coprime e →
        (e : ℤ) ∣ u * ξ * e' * R → e ∣ e' := by
      intro e e' ξ h1 h2 h3 h4
      have h5 : e ∣ (u * ξ * R) * e' := by
        have : (e : ℤ) ∣ ((u * ξ * R * e' : ℕ) : ℤ) := by
          push_cast; convert h4 using 1; ring
        exact_mod_cast this
      exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right h2.symm h3.symm) h1).dvd_of_dvd_mul_left h5
    have h1 : e ∣ e' := key heR hu hξe ⟨u * ξ' * R + v * a' * e' + k * e' * R - v * a * e', by
      linear_combination h0⟩
    have h2 : e' ∣ e := key heR' hu' hξe' ⟨u * ξ * R + v * a * e - v * a' * e - k * e * R, by
      linear_combination -h0⟩
    obtain rfl := Nat.dvd_antisymm h1 h2
    have he0z : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    have h3 : (u : ℤ) * R * (ξ - ξ') = e * (k * R - v * (a - a')) := by
      refine mul_left_cancel₀ he0z ?_
      linear_combination h0
    have h4 : (e : ℤ) ∣ ξ - ξ' := by
      refine IsCoprime.dvd_of_dvd_mul_left (x := (e : ℤ)) (y := (u : ℤ) * R) ?_ ⟨_, h3⟩
      exact IsCoprime.mul_right (Nat.isCoprime_iff_coprime.mpr hu.symm)
        (Nat.isCoprime_iff_coprime.mpr heR)
    have h5 : ξ' = ξ := by
      have := Nat.modEq_iff_dvd.mpr h4
      exact Nat.ModEq.eq_of_lt_of_lt this hξ' hξ
    subst h5
    have h6 : (v : ℤ) * (a - a') = R * k := by
      rw [sub_self, mul_zero] at h3
      have := (mul_eq_zero.mp h3.symm).resolve_left he0z
      linear_combination -this
    have h7 : (R : ℤ) ∣ a - a' :=
      IsCoprime.dvd_of_dvd_mul_left (x := (R : ℤ)) (y := (v : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hv.symm) ⟨_, h6⟩
    have h8 : a' = a := Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.mpr h7) ha' ha
    exact hne ⟨rfl, rfl, h8.symm⟩
  have hepos : (0 : ℝ) < e := by exact_mod_cast he0
  have hepos' : (0 : ℝ) < e' := by exact_mod_cast he0'
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have heq : ((u : ℝ) * ξ / e + (v : ℝ) * a / R) - ((u : ℝ) * ξ' / e' + (v : ℝ) * a' / R) - k =
      (num : ℝ) / (e * e' * R) := by
    rw [hnum]
    push_cast
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e * e' * R)]
  have hone : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum0
  have hle : (e : ℝ) * e' * R ≤ 4 * (E : ℝ) ^ 2 * R := by
    have h1 : (e : ℝ) ≤ 2 * E := by exact_mod_cast he
    have h2 : (e' : ℝ) ≤ 2 * E := by exact_mod_cast he'
    refine mul_le_mul_of_nonneg_right ?_ hRpos.le
    nlinarith
  exact div_le_div₀ (abs_nonneg _) hone (by positivity) hle

/-- The index set of reduced fractions with denominator in `(E, 2E]`, coprime to `6P`. -/
def fracs (E P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Ioc E (2 * E)).filter fun e => e.Coprime (6 * P)).sigma fun e =>
    (range e).filter fun ξ => ξ.Coprime e

/-- The large sieve for the points `uξ/e + va/R`, `R ∣ P`. -/
theorem sieve_sum {C1 : ℝ} (hT1 : ∀ (ι : Type) (s : Finset ι) (γ : ι → ℝ) (δ : ℝ), 0 < δ →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, δ ≤ |γ i - γ j - k|) →
    ∀ (M : ℤ) (N : ℕ) (a : ℤ → ℂ),
    ∑ i ∈ s, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ ^ 2 ≤
      C1 * (N + 1 / δ) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2)
    {E P R u v : ℕ} (hE : 1 ≤ E) (hR : 0 < R) (hRP : R ∣ P) (hv : v.Coprime R)
    (hu : ∀ e, e.Coprime (6 * P) → u.Coprime e) (S : Finset ℕ) (L : ℕ) (hS : ∀ z ∈ S, z < L) :
    ∑ i ∈ fracs E P, ∑ a ∈ range R, ‖hat S ((u : ℝ) * i.2 / i.1 + (v : ℝ) * a / R)‖ ^ 2 ≤
      C1 * (L + 4 * (E : ℝ) ^ 2 * R) * S.card := by
  classical
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h := hT1 ((Σ _ : ℕ, ℕ) × ℕ) (fracs E P ×ˢ range R)
    (fun p => (u : ℝ) * p.1.2 / p.1.1 + (v : ℝ) * p.2 / R) (1 / (4 * (E : ℝ) ^ 2 * R))
    (by positivity) ?_ 0 L (fun n => if n.toNat ∈ S then 1 else 0)
  · have hconv : ∀ γ : ℝ, ∑ n ∈ Ico (0 : ℤ) (0 + L),
        (if n.toNat ∈ S then (1 : ℂ) else 0) * ee (n * γ) = hat S γ := by
      intro γ
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← sum_filter, hat]
      refine sum_nbij' (fun n => n.toNat) (fun z => (z : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro n hn; exact (mem_filter.mp hn).2
      · intro z hz
        have := hS z hz
        rw [mem_filter, mem_Ico]
        refine ⟨by omega, by simpa using hz⟩
      · intro n hn
        have := (mem_Ico.mp (mem_filter.mp hn).1).1
        exact Int.toNat_of_nonneg this
      · intro z _; simp
      · intro n hn
        have := (mem_Ico.mp (mem_filter.mp hn).1).1
        have h2 : ((n.toNat : ℤ) : ℝ) = n := by rw [Int.toNat_of_nonneg this]
        rw [← h2]
        norm_cast
    have hcard : ∑ n ∈ Ico (0 : ℤ) (0 + L), ‖(if n.toNat ∈ S then (1 : ℂ) else 0)‖ ^ 2 =
        S.card := by
      have h1 : ∀ n : ℤ, ‖(if n.toNat ∈ S then (1 : ℂ) else 0)‖ ^ 2 =
          if n.toNat ∈ S then (1 : ℝ) else 0 := fun n => by split_ifs <;> simp
      have h2 := hconv 0
      simp only [mul_zero, ee_zero, mul_one, hat, sum_const, nsmul_eq_mul] at h2
      have h3 : ((∑ n ∈ Ico (0 : ℤ) (0 + L), (if n.toNat ∈ S then (1 : ℝ) else 0) : ℝ) : ℂ) =
          ((S.card : ℝ) : ℂ) := by
        push_cast
        rw [← h2]
        refine sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
      rw [sum_congr rfl fun n _ => h1 n]
      exact_mod_cast h3
    simp_rw [hconv] at h
    rw [hcard, one_div_one_div, sum_product] at h
    exact h
  · rintro ⟨⟨e, ξ⟩, a⟩ hp ⟨⟨e', ξ'⟩, a'⟩ hp' hne k
    simp only [fracs, mem_product, mem_sigma, mem_filter, mem_Ioc, mem_range] at hp hp'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩ := hp
    obtain ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4', h5'⟩, h6'⟩ := hp'
    have hc : ∀ {e : ℕ}, e.Coprime (6 * P) → e.Coprime R := fun h =>
      h.coprime_dvd_right (hRP.mul_left 6)
    refine points_sep (by omega) (by omega) hR h2 h2' (hc h3) (hc h3') (hu _ h3) (hu _ h3') hv h4 h4'
      h5 h5' h6 h6' ?_ k
    rintro ⟨rfl, rfl, rfl⟩
    exact hne rfl

theorem sum_range_periodic (g : ℕ → ℝ) (R : ℕ) (hg : ∀ m x, g (m * R + x) = g x) (m : ℕ) :
    ∑ a ∈ range (m * R), g a = m * ∑ a ∈ range R, g a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_congr rfl fun x _ => hg m x]
    push_cast
    ring

end E424.LS
