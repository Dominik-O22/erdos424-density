module

public import E424.Tools.T10

@[expose] public section

/-!
# Section 3 helpers for L12

`rough_mass`: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K` (Euler product, via T10).
`card_divisors_rough`: a rough integer `n ≤ z^K` has at most `2^K` divisors.
`sum_inv_le_of_fiber`: a sum of `1/g i` is at most the fiber size times the sum over the image of `g`.
`card_fiber_lcm2`, `card_fiber_lcm4`: tuples from a set with a fixed lcm are divisor tuples of that lcm.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Mass bound: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K`. -/
theorem rough_mass : ∃ A > 0, ∀ z : ℝ, 2 ≤ z → ∀ K : ℕ, 1 ≤ K → ∀ D : Finset ℕ,
    (∀ n ∈ D, 0 < n ∧ (n : ℝ) ≤ z ^ K ∧ Rough z n) → ∑ n ∈ D, 1 / (n : ℝ) ≤ A * K := by
  obtain ⟨A, hA, hT⟩ := T10_mertens_prod
  refine ⟨A, hA, fun z hz K hK D hD => ?_⟩
  have hz0 : 0 < z := by linarith
  have hzl : 0 < Real.log z := Real.log_pos (by linarith)
  set P := primesIoc z (z ^ K) with hP
  set M := ⌊z ^ K⌋₊ + 1 with hM
  have hprime : ∀ a ∈ P, a.Prime := fun a ha => by
    rw [hP, primesIoc, mem_filter] at ha
    exact ha.2
  have hPge : ∀ a ∈ P, (2 : ℝ) ≤ a := fun a ha => by exact_mod_cast (hprime a ha).two_le
  -- every prime factor of an element of D lies in P
  have hPmem : ∀ n ∈ D, ∀ p, p.Prime → p ∣ n → p ∈ P := by
    intro n hn p hp hpn
    obtain ⟨hn0, hle, hr⟩ := hD n hn
    have hzp : z < p := hr p hp hpn
    have hpk : (p : ℝ) ≤ z ^ K :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hpn) hle
    rw [hP, primesIoc, mem_filter, mem_Ioc]
    exact ⟨⟨(Nat.floor_lt hz0.le).2 hzp, Nat.le_floor hpk⟩, hp⟩
  have hzero : ∀ n ∈ D, ∀ p, p ∉ P → n.factorization p = 0 := by
    intro n hn p hp
    by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun h => hp (hPmem n hn p hpp h)
    · exact Nat.factorization_eq_zero_of_not_prime n hpp
  -- exponent vectors indexed by P, and the weight of such a vector
  let F : ℕ → (∀ a ∈ P, ℕ) := fun n a _ => n.factorization a
  let W : (∀ a ∈ P, ℕ) → ℝ := fun x => ∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ x a.1 a.2
  have hW : ∀ n ∈ D, W (F n) = 1 / (n : ℝ) := by
    intro n hn
    obtain ⟨hn0, -, -⟩ := hD n hn
    have hsupp : n.factorization.support ⊆ P := by
      intro a ha
      rw [Nat.support_factorization] at ha
      exact hPmem n hn a (Nat.prime_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors ha)
    have hnP : n = ∏ a ∈ P, a ^ n.factorization a := by
      have h := Nat.prod_factorization_pow_eq_self hn0.ne'
      rw [Finsupp.prod_of_support_subset _ hsupp _ (fun i _ => pow_zero i)] at h
      exact h.symm
    have hreal : (n : ℝ) = ∏ a ∈ P, (a : ℝ) ^ n.factorization a := by
      exact_mod_cast hnP
    show (∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ n.factorization a.1) = 1 / (n : ℝ)
    rw [Finset.prod_attach P (fun a => (1 / (a : ℝ)) ^ n.factorization a), hreal, one_div,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [one_div, inv_pow]
  have hFmem : ∀ n ∈ D, F n ∈ P.pi (fun _ => range M) := by
    intro n hn
    obtain ⟨hn0, hle, -⟩ := hD n hn
    rw [Finset.mem_pi]
    intro a ha
    rw [mem_range]
    have hdvd : a ^ n.factorization a ∣ n := Nat.ordProj_dvd n a
    have hpow : n.factorization a < a ^ n.factorization a :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hprime a ha).two_le _)
    have hnk : n ≤ ⌊z ^ K⌋₊ := Nat.le_floor hle
    have hle' : a ^ n.factorization a ≤ n := Nat.le_of_dvd hn0 hdvd
    rw [hM]
    exact Nat.lt_succ_of_le ((hpow.le.trans hle').trans hnk)
  have hinj : Set.InjOn F D := by
    intro n hn m hm hnm
    obtain ⟨hn0, -, -⟩ := hD n hn
    obtain ⟨hm0, -, -⟩ := hD m hm
    refine Nat.eq_of_factorization_eq hn0.ne' hm0.ne' fun p => ?_
    by_cases hp : p ∈ P
    · have := congrArg (fun f => f p hp) hnm
      simpa [F] using this
    · rw [hzero n hn p hp, hzero m hm p hp]
  have hWnn : ∀ x, 0 ≤ W x := fun x =>
    Finset.prod_nonneg fun a _ => pow_nonneg (by have := hPge a a.2; positivity) _
  -- a finite geometric series is at most its infinite sum
  have hgeom : ∀ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ (1 - 1 / (a : ℝ))⁻¹ := by
    intro a ha
    have hr0 : 0 ≤ 1 / (a : ℝ) := by have := hPge a ha; positivity
    have hr1 : 1 / (a : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (hPge a ha)
    have hpos : 0 < 1 - 1 / (a : ℝ) := by linarith
    have h := geom_sum_mul_neg (1 / (a : ℝ)) M
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith [pow_nonneg hr0 M]
  have hprod_geom : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k = ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.prod_sum P (fun _ => range M) (fun a k => (1 / (a : ℝ)) ^ k)
  have hsum_img : ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n hn => (hW n hn).symm
  have hsub : ∑ x ∈ D.image F, W x ≤ ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
        exact hFmem n hn)
      (fun x _ _ => hWnn x)
  have hgeomprod : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ :=
    Finset.prod_le_prod₀ (fun a ha => Finset.sum_nonneg fun k _ => by
      have := hPge a ha
      have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
      exact pow_nonneg this _) hgeom
  have hzK : z ≤ z ^ K := le_self_pow₀ (by linarith) (by omega)
  have hTP := (hT z (z ^ K) hz hzK).1
  have hlog : A * Real.log (z ^ K) / Real.log z = A * K := by
    rw [Real.log_pow]
    field_simp
  calc ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := hsum_img
    _ ≤ ∑ x ∈ P.pi (fun _ => range M), W x := hsub
    _ = ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k := hprod_geom.symm
    _ ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ := hgeomprod
    _ ≤ A * Real.log (z ^ K) / Real.log z := hTP
    _ = A * K := hlog

/-- A rough integer `n ≤ z^K` (with `z ≥ 2`) has at most `2^K` divisors. -/
theorem card_divisors_rough {z : ℝ} (hz : 2 ≤ z) {K : ℕ} {n : ℕ} (hn : n ≠ 0)
    (hr : Rough z n) (hle : (n : ℝ) ≤ z ^ K) : n.divisors.card ≤ 2 ^ K := by
  have hz0 : 0 < z := by linarith
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p ≤ K := by
    have h1 : z ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ (n : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      conv_rhs => rw [hprod]
      push_cast
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hz0.le _) fun p hp => pow_le_pow_left₀ hz0.le ?_ _
      exact (hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
    exact (pow_le_pow_iff_right₀ (by linarith)).1 (h1.trans hle)
  calc n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p _ => Nat.lt_two_pow_self
    _ = 2 ^ ∑ p ∈ n.primeFactors, n.factorization p := (Finset.prod_pow_eq_pow_sum _ _ _)
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hsum

/-- Fiber sums: `∑ 1/g i` is at most the largest fiber times the sum of `1/j` over the image. -/
theorem sum_inv_le_of_fiber {ι : Type*} (s : Finset ι) (g : ι → ℕ) {B : ℝ}
    (hB : ∀ j ∈ s.image g, ((s.filter fun i => g i = j).card : ℝ) ≤ B) :
    ∑ i ∈ s, 1 / (g i : ℝ) ≤ B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by
  calc ∑ i ∈ s, 1 / (g i : ℝ)
      = ∑ j ∈ s.image g, ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) (fun i => 1 / (g i : ℝ))).symm
    _ ≤ ∑ j ∈ s.image g, B * (1 / (j : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ)
            = ∑ i ∈ s.filter (fun i => g i = j), 1 / (j : ℝ) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hB j hj) (by positivity)
    _ = B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by rw [Finset.mul_sum]

theorem lcm_le_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a.lcm b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

theorem rough_lcm {z : ℝ} {a b : ℕ} (ha : Rough z a) (hb : Rough z b) : Rough z (a.lcm b) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))) with h | h
  · exact ha p hp h
  · exact hb p hp h

/-- The pairs of `S` with a fixed lcm `j` are pairs of divisors of `j`. -/
theorem card_fiber_lcm2 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card ≤ j.divisors.card ^ 2 := by
  calc ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card
      ≤ (j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        have h1 : x.1 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_right _ _
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩⟩
    _ = j.divisors.card ^ 2 := by rw [card_product, sq]

/-- The 4-tuples of `S` with a fixed lcm `j` are 4-tuples of divisors of `j`. -/
theorem card_fiber_lcm4 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
      x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card ≤ j.divisors.card ^ 4 := by
  calc ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card
      ≤ (j.divisors ×ˢ j.divisors ×ˢ j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        obtain ⟨-, hx⟩ := hx
        have h1 : x.1 ∣ j := by rw [← hx]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2.1 ∣ j := by
          rw [← hx]; exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
        have h3 : x.2.2.1 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        have h4 : x.2.2.2 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩, ⟨h3, hj⟩, h4, hj⟩
    _ = j.divisors.card ^ 4 := by rw [card_product, card_product, card_product]; ring

end E424
