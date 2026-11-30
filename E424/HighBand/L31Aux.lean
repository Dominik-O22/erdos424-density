module

public import E424.Defs

@[expose] public section

/-!
# Lemma 31 auxiliaries: coefficients of powers of a cell polynomial

For a finite set `S` of positive integers and `ℓ : ℕ`, the `ℓ`-th power of `∑_{s ∈ S} s^{-1-it}` is a
Dirichlet polynomial `∑_n (c(n)/n) n^{-it}`, where `c(n)` counts ordered `ℓ`-tuples in `S` with product `n`.
* `cardFactors_le_of_isFam`: a θ-family element has at most `200` prime factors.
* `card_divisors_cardFactors_le`: `#{d ∣ n : Ω d ≤ k} ≤ (Ω n + 1)^k`.
* `tupleCount_le`: `c(n) ≤ #{s ∈ S : s ∣ n}^(ℓ-1)`.
* `pow_sum_nit`: the expansion of the power.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `z^{length L} ≤ ∏ L` when every entry of `L` is at least `z ≥ 0`. -/
theorem pow_length_le_prod_of_forall_le {z : ℝ} (hz : 0 ≤ z) :
    ∀ L : List ℕ, (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ (L.prod : ℝ)
  | [], _ => by simp
  | p :: L, h => by
    have hp : z ≤ p := h p (by simp)
    have ih := pow_length_le_prod_of_forall_le hz L fun q hq => h q (by simp [hq])
    rw [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    exact mul_le_mul hp ih (pow_nonneg hz _) (le_trans hz hp)

/-- Every element of a θ-family (`IsFam z`, `z ≥ 3`) has at most `200` prime factors, counted with
multiplicity, because each prime factor exceeds `z` and the element is at most `z^200`. -/
theorem cardFactors_le_of_isFam {z : ℝ} (hz : 3 ≤ z) {s : ℕ} (hs : z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s) :
    ArithmeticFunction.cardFactors s ≤ 200 := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  have hL : ∀ p ∈ s.primeFactorsList, z ≤ p := fun p hp =>
    (h3 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).le
  have hpow := pow_length_le_prod_of_forall_le (by linarith) s.primeFactorsList hL
  rw [Nat.prod_primeFactorsList hs0] at hpow
  rw [ArithmeticFunction.cardFactors_apply]
  have hle : z ^ s.primeFactorsList.length ≤ z ^ 200 := hpow.trans h2
  exact_mod_cast (pow_le_pow_iff_right₀ (by linarith : (1 : ℝ) < z)).1 hle

/-- The divisors of `n` with at most `k` prime factors (with multiplicity) number at most
`(Ω n + 1)^k`. Each such `d ≠ 1` is `p * d'` with `p` a prime factor of `n` and `d'` of one fewer. -/
theorem card_divisors_cardFactors_le (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    ((n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).card ≤
      (ArithmeticFunction.cardFactors n + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : n.divisors.filter (fun d => ArithmeticFunction.cardFactors d ≤ 0) ⊆ {1} := by
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hk⟩ := hd
      have h0 : ArithmeticFunction.cardFactors d = 0 := by omega
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.1 h0 with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdn)) (fun h' => hn h')
      · simp [h]
    simpa using (card_le_card hsub)
  | succ k ih =>
    set M := ArithmeticFunction.cardFactors n
    have hsub : n.divisors.filter (fun d => ArithmeticFunction.cardFactors d ≤ k + 1) ⊆
        insert 1 ((n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).image
          fun x => x.1 * x.2) := by
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hk⟩ := hd
      by_cases h1 : d = 1
      · simp [h1]
      have hd0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdn))
      set p := d.minFac with hp_def
      have hpp : p.Prime := Nat.minFac_prime h1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpd.trans hdn, hn⟩
      have hdiv : d / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hdn
      have hdp0 : d / p ≠ 0 := fun h => hd0 (by
        rcases Nat.div_eq_zero_iff.1 h with h' | h'
        · exact absurd h' hpp.pos.ne'
        · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega))
      have hcard : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p +
          ArithmeticFunction.cardFactors (d / p) := by
        rw [← ArithmeticFunction.cardFactors_mul hpp.ne_zero hdp0, Nat.mul_div_cancel' hpd]
      rw [ArithmeticFunction.cardFactors_apply_prime hpp] at hcard
      have hk' : ArithmeticFunction.cardFactors (d / p) ≤ k := by omega
      refine mem_insert_of_mem (mem_image.2 ⟨(p, d / p), mem_product.2 ⟨hpn, ?_⟩, Nat.mul_div_cancel' hpd⟩)
      exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdiv, hn⟩, hk'⟩
    have hprime : n.primeFactors.card ≤ M :=
      (List.toFinset_card_le _).trans (le_of_eq ArithmeticFunction.cardFactors_apply.symm)
    calc _ ≤ (insert 1 ((n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).image
          fun x => x.1 * x.2)).card := card_le_card hsub
      _ ≤ 1 + (n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).card := by
          exact (card_insert_le _ _).trans (by
            rw [add_comm 1]; exact Nat.add_le_add_right card_image_le 1)
      _ = 1 + n.primeFactors.card * (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k).card := by
          rw [card_product]
      _ ≤ 1 + M * (M + 1) ^ k := by
          exact Nat.add_le_add_left (Nat.mul_le_mul hprime ih) 1
      _ ≤ (M + 1) ^ (k + 1) := by
          have h1 : 1 ≤ (M + 1) ^ k := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ]
          nlinarith

/-- The number of ordered `ℓ`-tuples of `S` with product `n ≠ 0` (with `S` positive). -/
noncomputable def tupleCount (S : Finset ℕ) (ℓ n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin ℓ => S).filter fun f => ∏ i, f i = n).card

/-- `c(n) ≤ #{s ∈ S : s ∣ n}^(ℓ - 1)`: the last entry of an `ℓ`-tuple with product `n` is determined by the
others. Stated with `ℓ + 1` entries. -/
theorem tupleCount_le (S : Finset ℕ) (hS : ∀ s ∈ S, s ≠ 0) (ℓ n : ℕ) :
    tupleCount S (ℓ + 1) n ≤ ((S.filter (· ∣ n)).card) ^ ℓ := by
  unfold tupleCount
  have hmaps : ∀ f ∈ (Fintype.piFinset fun _ : Fin (ℓ + 1) => S).filter (fun f => ∏ i, f i = n),
      (fun i : Fin ℓ => f i.castSucc) ∈ Fintype.piFinset fun _ : Fin ℓ => S.filter (· ∣ n) := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨Fintype.mem_piFinset.1 hf1 _, ?_⟩
    rw [← hf2]
    exact Finset.dvd_prod_of_mem f (mem_univ _)
  have hinj : Set.InjOn (fun f : Fin (ℓ + 1) → ℕ => fun i : Fin ℓ => f i.castSucc)
      ↑((Fintype.piFinset fun _ : Fin (ℓ + 1) => S).filter (fun f => ∏ i, f i = n)) := by
    intro f hf g hg hfg
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hf hg
    have hfg' : ∀ i : Fin ℓ, f i.castSucc = g i.castSucc := fun i => congrFun hfg i
    have hP : (∏ i : Fin ℓ, f i.castSucc) = ∏ i : Fin ℓ, g i.castSucc :=
      Finset.prod_congr rfl fun i _ => hfg' i
    have hlast : f (Fin.last ℓ) = g (Fin.last ℓ) := by
      have hf' := hf.2
      have hg' := hg.2
      rw [Fin.prod_univ_castSucc] at hf' hg'
      rw [hP] at hf'
      have hpos : (∏ i : Fin ℓ, g i.castSucc) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => hS _ (hg.1 _)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos) (hf'.trans hg'.symm)
    funext i
    refine Fin.lastCases ?_ (fun j => hfg' j) i
    exact hlast
  have := card_le_card_of_injOn _ hmaps hinj
  simpa [Fintype.card_piFinset, Finset.prod_const] using this

/-- `nit` turns a product of nonzero naturals into the product of the `nit` values. -/
theorem nit_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) (t : ℝ) :
    nit (∏ i ∈ s, f i) t = ∏ i ∈ s, nit (f i) t := by
  unfold nit
  rw [Nat.cast_prod, Real.log_prod (fun i hi => by exact_mod_cast hf i hi), ← Complex.exp_sum]
  congr 1
  push_cast
  simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]

/-- The `ℓ`-th power of the cell sum `∑_{s ∈ S} s^{-1} s^{-it}` is the Dirichlet polynomial
`∑_n (c(n)/n) n^{-it}`, `c(n) = tupleCount S ℓ n` counting ordered `ℓ`-tuples with product `n`. -/
theorem pow_sum_nit (S : Finset ℕ) (hS : ∀ s ∈ S, s ≠ 0) (ℓ : ℕ) (t : ℝ) :
    (∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ ℓ =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin ℓ => S).image (fun f => ∏ i, f i),
        ((tupleCount S ℓ n : ℕ) : ℂ) / (n : ℂ) * nit n t := by
  set P := Fintype.piFinset fun _ : Fin ℓ => S with hP
  have hnz : ∀ x ∈ P, ∀ i, x i ≠ 0 := fun x hx i => hS _ (Fintype.mem_piFinset.1 hx i)
  have hpow : (∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ ℓ =
      ∏ _i : Fin ℓ, ∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t := by
    simp [Finset.prod_const]
  have key : ∀ x ∈ P, ∏ i, ((1 / (x i : ℝ) : ℝ) : ℂ) * nit (x i) t =
      (1 / ((∏ i, x i : ℕ) : ℂ)) * nit (∏ i, x i) t := by
    intro x hx
    rw [nit_prod _ _ (fun i _ => hnz x hx i), Finset.prod_mul_distrib]
    congr 1
    push_cast
    simp
  rw [hpow, Finset.prod_univ_sum, Finset.sum_congr rfl key,
    ← Finset.sum_fiberwise_of_maps_to (g := fun f => ∏ i, f i)
      (t := P.image fun f => ∏ i, f i) fun x hx => mem_image_of_mem _ hx]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : ∀ x ∈ P.filter (fun f => ∏ i, f i = n),
      (1 / ((∏ i, x i : ℕ) : ℂ)) * nit (∏ i, x i) t = (1 / (n : ℂ)) * nit n t := by
    intro x hx
    rw [(mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, tupleCount]
  rw [hP]
  ring

/-- The elements of a θ-family dividing `n` number at most `(Ω n + 1)^200`. -/
theorem card_filter_dvd_le {z : ℝ} (hz : 3 ≤ z) {S : Finset ℕ} (hS : IsFam z S) {n : ℕ} (hn : n ≠ 0) :
    (S.filter (· ∣ n)).card ≤ (ArithmeticFunction.cardFactors n + 1) ^ 200 :=
  (card_le_card fun s hs => by
    obtain ⟨hsS, hsn⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hsn, hn⟩, cardFactors_le_of_isFam hz (hS s hsS)⟩).trans
    (card_divisors_cardFactors_le n hn 200)

/-- Main coefficient bound for Lemma 31: for a θ-family `S` at `z ≥ 3`, the number of ordered
`(ℓ+1)`-tuples in `S` with product `n` is at most `((Ω n + 1)^200)^ℓ`. -/
theorem tupleCount_le_isFam {z : ℝ} (hz : 3 ≤ z) {S : Finset ℕ} (hS : IsFam z S) (ℓ : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    tupleCount S (ℓ + 1) n ≤ ((ArithmeticFunction.cardFactors n + 1) ^ 200) ^ ℓ := by
  have hS0 : ∀ s ∈ S, s ≠ 0 := fun s hs h0 => by
    have := (hS s hs).1
    rw [h0] at this
    norm_num at this
    linarith
  exact (tupleCount_le S hS0 ℓ n).trans (Nat.pow_le_pow_left (card_filter_dvd_le hz hS hn) ℓ)

end E424
