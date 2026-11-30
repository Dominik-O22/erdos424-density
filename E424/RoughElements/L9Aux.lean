module

public import E424.ToolDefs

@[expose] public section

/-!
# Lemma 9 auxiliaries (E424, section 3)

Three pure lemmas used by `L9`:
- `V_lower`: lower bound for the Mertens product `∏_{u<p≤v} (1 - 1/p)`, from its upper bound on the inverse.
- `pow_card_primeFactors_le`: `C ^ ω(e) ≤ e ^ (1/4)` when every prime factor of `e` is at least `C ^ 4`.
- `dyadic_bound`: `∑ v e * e ^ (-3/4)` over `e > K0`, when each dyadic block `2^j < e ≤ 2^(j+1)` has
  weight at most `B`; the bound is `B` times a geometric constant times `(K0/2)^(-3/4)`.
-/

set_option linter.style.header false
open Finset

namespace E424.L9Aux

/-- Lower bound for the Mertens product, from the upper bound `hT` on the product of inverses. -/
theorem V_lower {C : ℝ} (hC : 0 < C) {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hT : ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u) :
    Real.log u / (C * Real.log v) ≤ ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := by
  have hpos : ∀ p ∈ primesIoc u v, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hP : 0 < ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := Finset.prod_pos hpos
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := lt_of_lt_of_le hlu (Real.log_le_log (by linarith) huv)
  have hCv : 0 < C * Real.log v := mul_pos hC hlv
  rw [Finset.prod_inv_distrib] at hT
  have h1 : 1 ≤ (∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))) * (C * Real.log v / Real.log u) := by
    have := mul_le_mul_of_nonneg_left hT hP.le
    rwa [mul_inv_cancel₀ hP.ne'] at this
  have hx : 0 < C * Real.log v / Real.log u := div_pos hCv hlu
  calc Real.log u / (C * Real.log v) = 1 / (C * Real.log v / Real.log u) := by
        field_simp
    _ ≤ (∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))) * (C * Real.log v / Real.log u) /
          (C * Real.log v / Real.log u) := by gcongr
    _ = ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := by field_simp

/-- `C ^ ω(e) ≤ e ^ (1/4)` when every prime factor of `e` is at least `C ^ 4`. -/
theorem pow_card_primeFactors_le {C : ℝ} (hC : 0 ≤ C) {e : ℕ} (he : e ≠ 0)
    (hp : ∀ p ∈ e.primeFactors, C ^ 4 ≤ (p : ℝ)) :
    C ^ e.primeFactors.card ≤ (e : ℝ) ^ (1 / 4 : ℝ) := by
  rw [← Finset.prod_const]
  have h2 : ∏ _p ∈ e.primeFactors, C ≤ ∏ p ∈ e.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) := by
    apply Finset.prod_le_prod₀ (fun _ _ => hC)
    intro p hpm
    calc C = (C ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
          norm_num
      _ ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hC 4) (hp p hpm) (by norm_num)
  have h3 : ∏ p ∈ e.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) =
      (∏ p ∈ e.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) :=
    (Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) _)
  have h4 : ∏ p ∈ e.primeFactors, (p : ℝ) ≤ (e : ℝ) := by
    have : (∏ p ∈ e.primeFactors, p) ≤ e :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero he) (Nat.prod_primeFactors_dvd e)
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have h5 : (∏ p ∈ e.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) ≤ (e : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) h4 (by norm_num)
  rw [h3] at h2
  exact h2.trans h5

/-- Dyadic summation. Weight `e ^ (-3/4)` on `e ∈ T`, where `T ⊆ (K0, Y]`. Each dyadic fiber
`{e | ⌊log₂ (e-1)⌋ = j}` (that is `2^j < e ≤ 2^(j+1)`) carries mass at most `B` in `v`, as long as
`2^j < Y`. The total is `B` times a geometric constant times `(K0/2)^(-3/4)`. -/
theorem dyadic_bound {v : ℕ → ℝ} (hv : ∀ e, 0 ≤ v e) {K0 : ℕ} (hK0 : 1 ≤ K0) {Y B : ℝ}
    (hB0 : 0 ≤ B) (T : Finset ℕ) (hT : ∀ e ∈ T, K0 < e ∧ (e : ℝ) ≤ Y)
    (hB : ∀ j : ℕ, (2 : ℝ) ^ j < Y → ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), v e ≤ B) :
    ∑ e ∈ T, v e * (e : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      B * ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ))) := by
  set s : ℝ := -(3 / 4 : ℝ) with hs
  set r : ℝ := (2 : ℝ) ^ s with hr
  set L : ℕ → ℕ := fun e => Nat.log 2 (e - 1) with hL
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ s = r ^ j := by
    intro j
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  -- every `e ∈ T` lies strictly above its fiber's `2^j`
  have hgt : ∀ e ∈ T, (2 : ℝ) ^ (L e) < e := by
    intro e he
    have hK := (hT e he).1
    have h1 : 2 ^ (L e) ≤ e - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (L e) < e := by omega
    exact_mod_cast h2
  have hsup : ∀ e ∈ T, K0 ≤ e - 1 ∧ e - 1 < 2 ^ ((L e) + 1) := by
    intro e he
    have hK := (hT e he).1
    refine ⟨by omega, ?_⟩
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (e - 1)
    exact this
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := T.image L)
    (fun e he => Finset.mem_image_of_mem L he)]
  -- each fiber
  have hfiber : ∀ j ∈ T.image L, ∑ e ∈ T.filter (fun e => L e = j), v e * (e : ℝ) ^ s ≤
      B * r ^ j := by
    intro j hj
    obtain ⟨e0, he0, hLe0⟩ := Finset.mem_image.mp hj
    have hYj : (2 : ℝ) ^ j < Y := by
      have h1 := hgt e0 he0
      rw [hLe0] at h1
      exact h1.trans_le (hT e0 he0).2
    calc ∑ e ∈ T.filter (fun e => L e = j), v e * (e : ℝ) ^ s
        ≤ ∑ e ∈ T.filter (fun e => L e = j), v e * r ^ j := by
          refine Finset.sum_le_sum fun e he => ?_
          have hle := Finset.mem_filter.mp he
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hjle : (2 : ℝ) ^ j ≤ e := by
            have := hgt e hle.1
            rw [hle.2] at this
            exact this.le
          rw [← hpow]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hpos hjle (by norm_num [hs])) (hv e)
      _ = (∑ e ∈ T.filter (fun e => L e = j), v e) * r ^ j := by rw [Finset.sum_mul]
      _ ≤ B * r ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact hB j hYj
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  -- the fibers live in `[j0, N)`, `j0 = ⌊log₂ K0⌋`
  set j0 := Nat.log 2 K0 with hj0
  set N := (T.image L).sup id + 1 with hN
  have hsub : T.image L ⊆ Finset.Ico j0 N := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · have h1 := (hsup e he).2
      have hK0 : K0 < 2 ^ (L e + 1) := by have := (hsup e he).1; omega
      have := Nat.log_lt_of_lt_pow (by omega : K0 ≠ 0) hK0
      omega
    · have := Finset.le_sup (f := id) (Finset.mem_image_of_mem L he)
      simp only [id] at this
      omega
  have hK0lt : K0 < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) K0
  have hK0R : (K0 : ℝ) < 2 ^ (j0 + 1) := by exact_mod_cast hK0lt
  have hhalf : (K0 : ℝ) / 2 ≤ (2 : ℝ) ^ j0 := by rw [pow_succ] at hK0R; linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) / 2 := by
    have : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
    linarith
  have hrj : r ^ j0 ≤ ((K0 : ℝ) / 2) ^ s := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hK0pos hhalf (by norm_num [hs])
  calc ∑ j ∈ T.image L, r ^ j ≤ ∑ j ∈ Finset.Ico j0 N, r ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ r ^ j0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = (1 - r)⁻¹ * r ^ j0 := by rw [div_eq_inv_mul]
    _ ≤ (1 - r)⁻¹ * ((K0 : ℝ) / 2) ^ s :=
        mul_le_mul_of_nonneg_left hrj (inv_nonneg.2 (by linarith))

/-- Sieve counting: the weighted sum `∑_{d ∣ P} lm d · #{p | d ∣ S p}` is at most the number of pairs
whose value is coprime to `P`, provided the Brun-Hooley weights satisfy `∑_{d ∣ (S p, P)} lm d ≤ [(S p, P) = 1]`. -/
theorem sieve_count (pairs : Finset (ℕ × ℕ)) (S : ℕ × ℕ → ℕ) (P : ℕ) (lm : ℕ → ℝ)
    (hlm : ∀ p ∈ pairs, ∑ d ∈ P.divisors with d ∣ S p, lm d ≤ if (S p).Coprime P then 1 else 0) :
    ∑ d ∈ P.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) ≤
      ((pairs.filter fun p => (S p).Coprime P).card : ℝ) := by
  classical
  have hL : ∑ d ∈ P.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) =
      ∑ p ∈ pairs, ∑ d ∈ P.divisors with d ∣ S p, lm d := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hR : ((pairs.filter fun p => (S p).Coprime P).card : ℝ) =
      ∑ p ∈ pairs, if (S p).Coprime P then 1 else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hL, hR]
  exact Finset.sum_le_sum hlm

/-- Expanding `∑_d lm d · N_d` when `N_d = (M + ∑_{e ∣ d, e > 1} w e) / d` for every `d ∣ P`:
the main term `M ∑ lm d / d` and the error `∑_{e > 1} w e ∑_{e ∣ d} lm d / d`. -/
theorem sieve_expand (P : ℕ) (lm w : ℕ → ℝ) (M : ℝ) (N : ℕ → ℝ)
    (hN : ∀ d ∈ P.divisors, N d = (M + ∑ e ∈ d.divisors.erase 1, w e) / d) :
    ∑ d ∈ P.divisors, lm d * N d = M * ∑ d ∈ P.divisors, lm d / d +
      ∑ e ∈ P.divisors.erase 1, w e * ∑ d ∈ P.divisors with e ∣ d, lm d / d := by
  classical
  rw [Finset.sum_congr rfl fun d hd => by rw [hN d hd]]
  have h1 : ∀ d ∈ P.divisors, lm d * ((M + ∑ e ∈ d.divisors.erase 1, w e) / d) =
      M * (lm d / d) + ∑ e ∈ d.divisors.erase 1, (lm d / d) * w e := by
    intro d _
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := P.divisors.erase 1) (s' := fun e => P.divisors.filter fun d => e ∣ d)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, mul_comm]
  · intro d e
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, ne_eq]
    have hdvd : ∀ x y : ℕ, y ∣ x → x ∣ P → y ∣ P := fun _ _ h1 h2 => h1.trans h2
    have hne : ∀ x : ℕ, x ∣ P → P ≠ 0 → x ≠ 0 := fun _ h1 h2 => by
      rintro rfl
      exact h2 (zero_dvd_iff.mp h1)
    constructor <;> intro h <;> aesop

/-- Choice of `K0`: large, above `KT`, `7` and `B`, with `m · (K0/2)^(-3/4) ≤ t`. -/
theorem exists_K0 (KT : ℕ) {m t B : ℝ} (hm : 0 < m) (ht : 0 < t) :
    ∃ K0 : ℕ, KT ≤ K0 ∧ 7 ≤ K0 ∧ B ≤ K0 ∧ m * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) ≤ t := by
  have hT : Filter.Tendsto (fun K : ℕ => ((K : ℝ) / 2) ^ (-(3 / 4 : ℝ))) Filter.atTop
      (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h1 : ∀ᶠ K : ℕ in Filter.atTop, ((K : ℝ) / 2) ^ (-(3 / 4 : ℝ)) < t / m :=
    (tendsto_order.1 hT).2 _ (div_pos ht hm)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨K1 + KT + 7 + ⌈B⌉₊, by omega, by omega, ?_, ?_⟩
  · have hB : B ≤ ⌈B⌉₊ := Nat.le_ceil B
    have hc : ⌈B⌉₊ ≤ K1 + KT + 7 + ⌈B⌉₊ := by omega
    have hc' : (⌈B⌉₊ : ℝ) ≤ ((K1 + KT + 7 + ⌈B⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    linarith
  · have h := hK1 (K1 + KT + 7 + ⌈B⌉₊) (by omega)
    have h' := (lt_div_iff₀ hm).1 h
    rw [mul_comm]
    exact h'.le

/-- Eventually in `X`, the size conditions of `L9` hold. With `t = X^(1/3)` and `z = X^(1/100)`. -/
theorem eventually_params {α x0 Cq K0r P : ℝ} :
    ∃ X0 : ℝ, ∀ X ≥ X0, 1 < X ∧ K0r ≤ X ^ (1 / 100 : ℝ) ∧ x0 ≤ X ^ (1 / 3 : ℝ) ∧
      32 / α ≤ X ^ (1 / 3 : ℝ) ∧ 4 / α ≤ X ^ (1 / 3 : ℝ) ∧ Cq ≤ X ^ (1 / 3 : ℝ) ∧
      8 * P / α ≤ X ^ (7 / 75 : ℝ) := by
  have h1 : ∀ᶠ X in Filter.atTop, K0r ≤ X ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop K0r
  have h2 : ∀ᶠ X in Filter.atTop, x0 ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop x0
  have h3 : ∀ᶠ X in Filter.atTop, 32 / α ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h4 : ∀ᶠ X in Filter.atTop, 4 / α ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h5 : ∀ᶠ X in Filter.atTop, Cq ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Cq
  have h6 : ∀ᶠ X in Filter.atTop, 8 * P / α ≤ X ^ (7 / 75 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h7 : ∀ᶠ X : ℝ in Filter.atTop, 1 < X := Filter.eventually_gt_atTop 1
  have hall : ∀ᶠ X in Filter.atTop, 1 < X ∧ K0r ≤ X ^ (1 / 100 : ℝ) ∧ x0 ≤ X ^ (1 / 3 : ℝ) ∧
      32 / α ≤ X ^ (1 / 3 : ℝ) ∧ 4 / α ≤ X ^ (1 / 3 : ℝ) ∧ Cq ≤ X ^ (1 / 3 : ℝ) ∧
      8 * P / α ≤ X ^ (7 / 75 : ℝ) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with X e1 e2 e3 e4 e5 e6 e7
    exact ⟨e7, e1, e2, e3, e4, e5, e6⟩
  exact Filter.eventually_atTop.1 hall

/-- `(z, c) ↦ Q z - c` is injective on pairs with `0 < c < Q`, `1 ≤ Q z - c`. -/
theorem qz_inj {Q z1 z2 c1 c2 : ℕ} (hc1 : c1 < Q) (hc2 : c2 < Q)
    (h : Q * z1 - c1 = Q * z2 - c2) (hx : 1 ≤ Q * z1 - c1) : z1 = z2 ∧ c1 = c2 := by
  have e1 : c1 ≤ Q * z1 := by omega
  have e2 : c2 ≤ Q * z2 := by omega
  have hz : z1 = z2 := by
    rcases lt_trichotomy z1 z2 with h12 | h12 | h12
    · have h3 : Q * (z1 + 1) ≤ Q * z2 := Nat.mul_le_mul_left Q h12
      rw [mul_add, mul_one] at h3
      omega
    · exact h12
    · have h3 : Q * (z2 + 1) ≤ Q * z1 := Nat.mul_le_mul_left Q h12
      rw [mul_add, mul_one] at h3
      omega
  subst hz
  exact ⟨rfl, by omega⟩

end E424.L9Aux
