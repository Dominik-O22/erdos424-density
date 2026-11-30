module

public import E424.ToolDefs
public import E424.Tools.T10
public import E424.Tools.T2Aux

@[expose] public section

/-!
# Erdős 424: tool T2. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset

namespace E424

namespace BH

lemma mem_primesIoc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} :
    p ∈ primesIoc u v ↔ u < p ∧ (p : ℝ) ≤ v ∧ p.Prime := by
  simp [primesIoc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

lemma fact_bound (l : ℕ) :
    4 * ((3 / 4 : ℝ) ^ (2 * l + 2 + 1) / ((2 * l + 2 + 1).factorial : ℝ)) ≤ 9 / 32 / 2 ^ l := by
  have h1 : 6 * 2 ^ l ≤ (2 * l + 2 + 1).factorial := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show 2 * (l + 1) + 2 + 1 = (2 * l + 2 + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ]
      generalize (2 * l + 2 + 1).factorial = F at *
      calc 6 * (2 ^ l * 2) = 2 * (1 * (6 * 2 ^ l)) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ih)
  have h1' : (6 : ℝ) * 2 ^ l ≤ ((2 * l + 2 + 1).factorial : ℝ) := by exact_mod_cast h1
  have h2 : (3 / 4 : ℝ) ^ (2 * l + 2 + 1) ≤ 27 / 64 := by
    rw [show 2 * l + 2 + 1 = 3 + 2 * l by ring, pow_add]
    have : (3 / 4 : ℝ) ^ (2 * l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  calc _ ≤ 4 * ((27 / 64 : ℝ) / (6 * 2 ^ l)) := by gcongr
    _ = _ := by field_simp; norm_num

lemma exists_sys {K0 : ℕ} (hK : 2 ≤ K0)
    (hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4) :
    ∀ (n l : ℕ) (z : ℝ), 1 ≤ z → z ≤ (K0 : ℝ) ^ (2 ^ n) → ∃ lp lm : Finset ℕ → ℝ,
      Sys (fun p => 1 / (p : ℝ)) (primesIoc K0 z) (9 / 16 / 2 ^ l) (z ^ (4 * l + 8))
        (z ^ (4 * l + 9)) lp lm := by
  have hK' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK
  intro n
  induction n with
  | zero =>
    intro l z hz hzK
    have he : primesIoc K0 z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      rw [mem_primesIoc (by linarith) (by linarith)] at hp
      simp only [pow_zero, pow_one] at hzK
      linarith [hp.1, hp.2.1]
    rw [he]
    exact ⟨_, _, sys_empty _ (by positivity) (one_le_pow₀ hz) (one_le_pow₀ hz)⟩
  | succ n ih =>
    intro l z hz hzK
    set r := √z with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hz
    have hrr : r ^ 2 = z := Real.sq_sqrt (by linarith)
    have hrz : r ≤ z := by nlinarith
    have hrK : r ≤ (K0 : ℝ) ^ (2 ^ n) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul, ← pow_succ]
      exact hzK
    obtain ⟨lp, lm, hs⟩ := ih (l + 1) r hr1 hrK
    set u := max (K0 : ℝ) r with hu
    have hu0 : 0 ≤ u := le_max_of_le_right (by linarith)
    have hT : ∀ p ∈ primesIoc u z, u < p ∧ (p : ℝ) ≤ z ∧ p.Prime := fun p hp =>
      (mem_primesIoc hu0 (by linarith)).1 hp
    have hS : ∀ p ∈ primesIoc K0 r, (K0 : ℝ) < p ∧ (p : ℝ) ≤ r ∧ p.Prime := fun p hp =>
      (mem_primesIoc (by linarith) (by linarith)).1 hp
    have hun : primesIoc K0 z = primesIoc K0 r ∪ primesIoc u z := by
      ext p
      rw [mem_union, mem_primesIoc (by linarith) (by linarith),
        mem_primesIoc (by linarith) (by linarith), mem_primesIoc hu0 (by linarith), hu, max_lt_iff]
      rcases le_or_gt (p : ℝ) r with h | h
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inl ⟨a, h, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, h.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inr ⟨⟨a, h⟩, b, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, b.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
    have hd : Disjoint (primesIoc K0 r) (primesIoc u z) := by
      refine disjoint_left.2 fun p h1 h2 => ?_
      have := (hT p h2).1
      have := (hS p h1).2.1
      have : r ≤ u := le_max_right _ _
      linarith
    have hx01 : ∀ p : ℕ, p.Prime → 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩
    have hL : ∑ p ∈ primesIoc u z, 1 / (p : ℝ) ≤ 3 / 4 := by
      rcases le_or_gt u z with h | h
      · refine hM u z (le_max_left _ _) h ?_
        rw [← hrr]
        exact pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
      · have : primesIoc u z = ∅ := eq_empty_of_forall_notMem fun p hp => by
          have := hT p hp
          linarith [this.1, this.2.1]
        rw [this]; norm_num
    have hl := layer_tr (fun p => 1 / (p : ℝ)) (primesIoc u z) (fun p hp => hx01 p (hT p hp).2.2)
      hL (b := 2 * l + 2) ⟨l + 1, by ring⟩ hz (fun p hp => (hT p hp).2.1) (fact_bound l)
    have e1 : r ^ (4 * (l + 1) + 8) = z ^ (2 * l + 6) := by
      rw [← hrr, ← pow_mul]; congr 1; ring
    have key := sys_step hd (fun p hp => ?_) (by positivity) (by positivity) (by positivity) hs hl
      (Qm' := z ^ (4 * l + 9)) ?_ ?_
    · rw [hun]
      have e2 : r ^ (4 * (l + 1) + 8) * z ^ (2 * l + 2) = z ^ (4 * l + 8) := by
        rw [e1, ← pow_add]; congr 1; ring
      have e3 : (9 / 16 / 2 ^ (l + 1) + 9 / 32 / 2 ^ l : ℝ) = 9 / 16 / 2 ^ l := by
        rw [pow_succ]; field_simp; norm_num
      rw [e2, e3] at key
      exact ⟨_, _, key⟩
    · rcases mem_union.1 hp with h | h
      · exact hx01 p (hS p h).2.2
      · exact hx01 p (hT p h).2.2
    · calc r ^ (4 * (l + 1) + 9) * z ^ (2 * l + 2) = z ^ (2 * l + 6) * r * z ^ (2 * l + 2) := by
            rw [← e1]; ring
        _ ≤ z ^ (2 * l + 6) * z * z ^ (2 * l + 2) := by gcongr
        _ = _ := by ring
    · rw [e1]; apply le_of_eq; ring

variable {S : Finset ℕ}

lemma primeFactors_P (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod hS

lemma squarefree_P (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa := hS a (mem_insert_self a s)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun p hp => ?_, hpa.prime.squarefree, ih hs⟩
    exact (Nat.coprime_primes hpa (hs p hp)).2 fun h => ha (h ▸ hp)

lemma sum_div (hS : ∀ p ∈ S, p.Prime) (G : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, G d = ∑ D ∈ S.powerset, G (∏ p ∈ D, p) := by
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
  refine sum_nbij' (fun d => d.primeFactors) (fun D => ∏ p ∈ D, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_powerset]
    have := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP
    rwa [primeFactors_P hS] at this
  · intro D hD
    exact Nat.mem_divisors.2 ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hD), hP⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro D hD
    exact primeFactors_P fun p hp => hS p (mem_powerset.1 hD hp)
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

/-- The weight on integers belonging to a weight on sets of primes. -/
noncomputable def wt (S : Finset ℕ) (f : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ S, p then f d.primeFactors else 0

lemma wt_prod (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {D : Finset ℕ} (hD : D ⊆ S) :
    wt S f (∏ p ∈ D, p) = f D := by
  rw [wt, if_pos (prod_dvd_prod_of_subset _ _ _ hD), primeFactors_P fun p hp => hS p (hD hp)]

lemma sum_wt_dvd (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with d ∣ n, wt S f d =
      ∑ D ∈ (S.filter (· ∣ n)).powerset, f D := by
  rw [sum_filter, sum_div hS]
  have : (S.filter (· ∣ n)).powerset = S.powerset.filter (fun D => ∏ p ∈ D, p ∣ n) := by
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      refine ⟨h.trans (filter_subset _ _), ?_⟩
      exact prod_primes_dvd n (fun p hp => (hS p (mem_filter.1 (h hp)).1).prime)
        fun p hp => (mem_filter.1 (h hp)).2
    · rintro ⟨h1, h2⟩ p hp
      exact mem_filter.2 ⟨h1 hp, (dvd_prod_of_mem _ hp).trans h2⟩
  rw [this, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  rw [wt_prod hS f (mem_powerset.1 hD)]

lemma sum_wt_div (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {e : ℕ} (he : e ∣ ∏ p ∈ S, p) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with e ∣ d, wt S f d / d =
      cs (fun p => 1 / (p : ℝ)) S f e.primeFactors := by
  have hesq := (squarefree_P hS).squarefree_of_dvd he
  rw [sum_filter, sum_div hS, cs, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  have hD' := mem_powerset.1 hD
  rw [wt_prod hS f hD']
  have h1 : e ∣ ∏ p ∈ D, p ↔ e.primeFactors ⊆ D := by
    constructor
    · intro h
      have := Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp => (hS p (hD' hp)).ne_zero)
      rwa [primeFactors_P fun p hp => hS p (hD' hp)] at this
    · intro h
      rw [← Nat.prod_primeFactors_of_squarefree hesq]
      exact prod_dvd_prod_of_subset _ _ _ h
  simp only [h1, one_div, prod_inv_distrib, Nat.cast_prod]
  simp only [div_eq_mul_inv]

lemma sum_wt_div_all (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, wt S f d / d = cs (fun p => 1 / (p : ℝ)) S f ∅ := by
  have := sum_wt_div hS f (one_dvd _)
  simpa using this

lemma wt_supp {f : Finset ℕ → ℝ} (hS : ∀ p ∈ S, p.Prime) {Q : ℝ}
    (hf : ∀ D ⊆ S, f D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Q) {d : ℕ} (hd : Q < d) : wt S f d = 0 := by
  unfold wt
  split_ifs with h
  · by_contra hne
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have h1 := Nat.primeFactors_mono h hP
    rw [primeFactors_P hS] at h1
    have h2 := hf _ h1 hne
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd h)] at h2
    linarith
  · rfl

end BH

open BH

/-- **T2**, Brun-Hooley in dimension 1 (Hooley's lower sieve with the coefficient bound).
`|λ⁺| ≤ 1` is not in v2 but T3 needs it. -/
theorem T2_brun_hooley : ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 1 ≤ C ∧ 2 ≤ K ∧
    ∀ (K0 : ℕ) (z : ℝ), K ≤ K0 → (K0 : ℝ) ≤ z → ∃ lm lp : ℕ → ℝ,
      (∀ d : ℕ, z ^ 12 < d → lm d = 0 ∧ lp d = 0) ∧ (∀ d, |lp d| ≤ 1) ∧
      (∀ n : ℕ,
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lm d ≤
          (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then 1 else 0) ∧
        (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then (1 : ℝ) else 0) ≤
          ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lp d) ∧
      c * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ≤
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lm d / d ∧
      ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lp d / d ≤
        C * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ∧
      ∀ e ∈ (∏ p ∈ primesIoc K0 z, p).divisors,
        |∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with e ∣ d, lm d / d| ≤
          C * (∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ))) * C ^ e.primeFactors.card / e := by
  obtain ⟨A, hA, hMert⟩ := T10_mertens
  refine ⟨7 / 16, 24, ⌈Real.exp (20 * A)⌉₊ + 2, by norm_num, by norm_num, by omega, ?_⟩
  intro K0 z hK0 hz
  have hK2 : 2 ≤ K0 := by omega
  have hK2' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK2
  have hKe : Real.exp (20 * A) ≤ K0 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4 := by
    intro u v hu huv hvu
    have h1 := (abs_le.1 (hMert u v (by linarith) huv)).2
    have hlu : 20 * A ≤ Real.log u := (Real.le_log_iff_exp_le (by linarith)).2 (hKe.trans hu)
    have hlu0 : 0 < Real.log u := by linarith
    have h2 : A / Real.log u ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hlu0 (by norm_num)]; linarith
    have h3 : Real.log v / Real.log u ≤ 2 := by
      rw [div_le_iff₀ hlu0]
      calc Real.log v ≤ Real.log (u ^ 2) := Real.log_le_log (by linarith) hvu
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlv : 0 < Real.log v := Real.log_pos (by linarith)
    have h4 := Real.log_le_log (by positivity) h3
    linarith [Real.log_two_lt_d9]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z (show (1 : ℝ) < K0 by linarith)
  have hn' : z ≤ (K0 : ℝ) ^ (2 ^ n) :=
    hn.le.trans (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self.le)
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨lp, lm, hs⟩ := exists_sys hK2 hM n 0 z hz1 hn'
  set S := primesIoc K0 z with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.1 hp).2
  simp only [pow_zero, div_one, mul_zero, zero_add] at hs
  have hV := hs.V_le
  have hV2 := hs.le_V
  have hr := hs.ratio
  refine ⟨wt S lm, wt S lp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have q1 : z ^ 9 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    have q2 : z ^ 8 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    exact ⟨wt_supp hS hs.supp_m (q1.trans_lt hd), wt_supp hS hs.supp_p (q2.trans_lt hd)⟩
  · intro d
    unfold wt
    split_ifs
    · exact hs.abs_lp _
    · simp
  · intro n
    rw [sum_wt_dvd hS, sum_wt_dvd hS]
    have hc : n.Coprime (∏ p ∈ S, p) ↔ S.filter (· ∣ n) = ∅ := by
      rw [Nat.coprime_prod_right_iff, filter_eq_empty_iff]
      refine forall₂_congr fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).coprime_iff_not_dvd]
    simp only [hc]
    exact ⟨hs.lo _ (filter_subset _ _), hs.hi _ (filter_subset _ _)⟩
  · rw [sum_wt_div_all hS]
    linarith
  · rw [sum_wt_div_all hS]
    have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    linarith
  · intro e he
    have hed := Nat.dvd_of_mem_divisors he
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    rw [sum_wt_div hS lm hed]
    have hsub := Nat.primeFactors_mono hed hP
    rw [primeFactors_P hS] at hsub
    have h1 := hs.coef_m _ hsub
    have h2 : ∏ p ∈ e.primeFactors, 1 / (p : ℝ) = 1 / e := by
      simp only [one_div, prod_inv_distrib]
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
        ((squarefree_P hS).squarefree_of_dvd hed)]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : (1 + 9 / 16) * cs (fun p => 1 / (p : ℝ)) S lp ∅ ≤
        24 * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
        have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      linarith
    calc _ ≤ (24 * ∏ p ∈ S, (1 - 1 / (p : ℝ))) * (24 ^ #e.primeFactors * (1 / (e : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

end E424
