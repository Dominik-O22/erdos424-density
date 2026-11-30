module

public import E424.DivisorMoments.L13
public import E424.DivisorMoments.MomentsAux
public import E424.RoughElements.L12

@[expose] public section

/-!
# Lemma 16 (fourth moment over blocks): algebraic part

The window sum of `∏ i, (1_{s i ∣ n} - 1/s i)` is `len * Gt s` up to `16/lo`, `Gt s` vanishes when some
`s i` is coprime to the others, and `|Gt s| ≤ 16 / lcm`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Product of divisibility indicators over a subset is the indicator of the lcm dividing `n`. -/
theorem prod_ind_dvd (I : Finset (Fin 4)) (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i ∈ I, ind (s i ∣ n) = ind (I.lcm s ∣ n) := by
  classical
  unfold ind
  have := Finset.prod_boole (M₀ := ℝ) (p := fun i => s i ∣ n) (s := I)
  convert this using 2
  · congr!
  · exact Finset.lcm_dvd_iff (α := ℕ)

/-- The coefficient of `ind (I.lcm s ∣ n)` in the expansion of `∏ i, (ind (s i ∣ n) - 1/s i)`. -/
noncomputable def coefG (s : Fin 4 → ℕ) (I : Finset (Fin 4)) : ℝ :=
  (1 / ((I.lcm s : ℕ) : ℝ)) * ∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))

/-- The window average of `∏ i, (1_{s i ∣ n} - 1/s i)` per unit of log-length (up to `16/lo`). -/
noncomputable def Gt (s : Fin 4 → ℕ) : ℝ := ∑ I ∈ (univ : Finset (Fin 4)).powerset, coefG s I

theorem prod_expand (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ)) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset, (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
        ind (I.lcm s ∣ n) := by
  have := Finset.prod_add (fun i => ind (s i ∣ n)) (fun i => -(1 / (s i : ℝ))) univ
  simp only [← sub_eq_add_neg, prod_ind_dvd] at this
  rw [this]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

theorem coefG_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) :
    |∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]
  have : (1 : ℝ) ≤ s k := by exact_mod_cast hs k
  rw [div_le_one (by linarith)]
  exact this

theorem lcm_pos' (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) : 0 < I.lcm s := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, -, hx⟩
  exact (hs x).ne' hx

/-- Window sum of the centred product: `len * Gt s` up to `16/lo`. -/
theorem tuple_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
    |W.sum (fun n => ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ))) - W.len * Gt s| ≤ 16 / W.lo := by
  have h1 : W.sum (fun n => ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ))) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset, (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
        W.sum (fun n => ind (I.lcm s ∣ n)) := by
    simp only [prod_expand]
    rw [Win.sum_finset_sum]
    exact Finset.sum_congr rfl fun I _ => Win.sum_const_mul _
  have h2 : W.len * Gt s = ∑ I ∈ (univ : Finset (Fin 4)).powerset,
      (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) * (W.len / ((I.lcm s : ℕ) : ℝ)) := by
    unfold Gt coefG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ I ∈ (univ : Finset (Fin 4)).powerset, ((∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
          W.sum (fun n => ind (I.lcm s ∣ n)) -
        (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) * (W.len / ((I.lcm s : ℕ) : ℝ)))|
      ≤ ∑ I ∈ (univ : Finset (Fin 4)).powerset, 1 / W.lo := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        rw [← mul_sub, abs_mul]
        have hL := L13 W hlo hhi (I.lcm s) 0 (lcm_pos' s hs I)
        have key : W.sum (fun n => ind (I.lcm s ∣ n)) = W.sum (fun n => ind (n ≡ 0 [MOD I.lcm s])) := by
          simp only [Nat.modEq_zero_iff_dvd]
        rw [key]
        calc _ ≤ 1 * (1 / W.lo) :=
              mul_le_mul (coefG_abs_le s hs I) hL (abs_nonneg _) zero_le_one
          _ = 1 / W.lo := one_mul _
    _ = 16 / W.lo := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- `Gt s = 0` when `s i` is coprime to all other entries (pair `I` with `I ∪ {i}`). -/
theorem Gt_eq_zero (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (i : Fin 4)
    (hcop : ∀ k, k ≠ i → Nat.Coprime (s i) (s k)) : Gt s = 0 := by
  have hi : i ∉ (univ : Finset (Fin 4)).erase i := Finset.notMem_erase i _
  have huniv : (univ : Finset (Fin 4)) = insert i (univ.erase i) := (Finset.insert_erase (mem_univ i)).symm
  unfold Gt
  rw [huniv, Finset.sum_powerset_insert hi]
  have hneg : ∀ t ∈ (univ.erase i).powerset, coefG s (insert i t) = -coefG s t := by
    intro t ht
    rw [mem_powerset] at ht
    have hit : i ∉ t := fun h => hi (ht h)
    have hcl : Nat.Coprime (s i) (t.lcm s) := by
      refine Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod t s) (Nat.Coprime.prod_right fun k hk => ?_)
      exact hcop k (fun h => hit (h ▸ hk))
    have hlcm : (insert i t).lcm s = s i * t.lcm s := by
      rw [Finset.lcm_insert, lcm_eq_nat_lcm]
      exact hcl.lcm_eq_mul
    have hmem : i ∈ univ \ t := by simp [hit]
    have hprod : ∏ k ∈ univ \ t, (-(1 / (s k : ℝ))) =
        (-(1 / (s i : ℝ))) * ∏ k ∈ univ \ insert i t, (-(1 / (s k : ℝ))) := by
      rw [Finset.sdiff_insert]
      exact (Finset.mul_prod_erase (univ \ t) (fun k => (-(1 / (s k : ℝ)))) hmem).symm
    have h0 : (s i : ℝ) ≠ 0 := by exact_mod_cast (hs i).ne'
    have h1 : ((t.lcm s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (lcm_pos' s hs t).ne'
    unfold coefG
    rw [hlcm, hprod]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring

/-- The lcm of all four entries divides `lcm_I * ∏_{k ∉ I} s k`. -/
theorem lcm_univ_dvd (s : Fin 4 → ℕ) (I : Finset (Fin 4)) :
    (univ : Finset (Fin 4)).lcm s ∣ I.lcm s * ∏ k ∈ univ \ I, s k := by
  refine Finset.lcm_dvd fun k _ => ?_
  by_cases hk : k ∈ I
  · exact (Finset.dvd_lcm hk).trans (dvd_mul_right _ _)
  · exact (Finset.dvd_prod_of_mem s (by simp [hk] : k ∈ univ \ I)).trans (dvd_mul_left _ _)

/-- `|Gt s| ≤ 16 / lcm(s)`. -/
theorem Gt_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
    |Gt s| ≤ 16 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
  have hL : 0 < (univ : Finset (Fin 4)).lcm s := lcm_pos' s hs _
  have hL' : (0 : ℝ) < (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by exact_mod_cast hL
  calc |Gt s| ≤ ∑ I ∈ (univ : Finset (Fin 4)).powerset,
        1 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        unfold coefG
        have hI : 0 < I.lcm s := lcm_pos' s hs I
        have hP : (0 : ℝ) < ∏ k ∈ univ \ I, (s k : ℝ) :=
          Finset.prod_pos fun k _ => by exact_mod_cast hs k
        have hI' : (0 : ℝ) < ((I.lcm s : ℕ) : ℝ) := by exact_mod_cast hI
        have hdvd := lcm_univ_dvd s I
        have hle : (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) ≤
            ((I.lcm s : ℕ) : ℝ) * ∏ k ∈ univ \ I, (s k : ℝ) := by
          have := Nat.le_of_dvd (Nat.mul_pos hI (Finset.prod_pos fun k _ => hs k)) hdvd
          exact_mod_cast this
        have habs : |∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))| = 1 / ∏ k ∈ univ \ I, (s k : ℝ) := by
          rw [Finset.abs_prod]
          simp only [abs_neg, abs_div, abs_one, Nat.abs_cast]
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rw [abs_mul, habs, abs_of_nonneg (by positivity)]
        calc 1 / ((I.lcm s : ℕ) : ℝ) * (1 / ∏ k ∈ univ \ I, (s k : ℝ))
            = 1 / (((I.lcm s : ℕ) : ℝ) * ∏ k ∈ univ \ I, (s k : ℝ)) := by
              rw [one_div_mul_one_div]
          _ ≤ _ := one_div_le_one_div_of_le hL' hle
    _ = 16 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem lcm_univ_eq (a b c d : ℕ) :
    (univ : Finset (Fin 4)).lcm ![a, b, c, d] = a.lcm (b.lcm (c.lcm d)) := by
  have hb : b ∣ a.lcm (b.lcm (c.lcm d)) := (Nat.dvd_lcm_left b _).trans (Nat.dvd_lcm_right a _)
  have hc : c ∣ a.lcm (b.lcm (c.lcm d)) :=
    ((Nat.dvd_lcm_left c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _)
  have hd : d ∣ a.lcm (b.lcm (c.lcm d)) :=
    ((Nat.dvd_lcm_right c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _)
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => ?_) ?_
  · fin_cases i
    · exact Nat.dvd_lcm_left _ _
    · exact hb
    · exact hc
    · exact hd
  · refine Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 0))
      (Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 1))
        (Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 2))
          (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 3))))

/- ### Block combinatorics -/

/-- Pairs of integers in the same block. -/
def Pset (J : ℕ) (S : ℕ → Finset ℕ) : Finset (ℕ × ℕ) := (range J).biUnion fun j => S j ×ˢ S j

theorem mem_Pset {J : ℕ} {S : ℕ → Finset ℕ} {a b : ℕ} :
    (a, b) ∈ Pset J S ↔ ∃ j < J, a ∈ S j ∧ b ∈ S j := by
  simp [Pset, Finset.mem_biUnion, Finset.mem_product]

/-- Elements of distinct blocks are coprime. -/
theorem cross_cop {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    {j k : ℕ} (hj : j < J) (hk : k < J) (hjk : j ≠ k) {s s' : ℕ} (hs : s ∈ S j) (hs' : s' ∈ S k) :
    Nat.Coprime s s' := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact cross_gcd J z S hblk hc j k h hk hs hs'
  · exact (Nat.coprime_comm).1 (cross_gcd J z S hblk hc k j h hj hs' hs)

/-- A function `Fin 4 → ℕ` without an isolated index pairs up its indices. -/
theorem pairing_of_noiso (j : Fin 4 → ℕ) (h : ∀ i, ∃ k, k ≠ i ∧ j i = j k) :
    (j 0 = j 1 ∧ j 2 = j 3) ∨ (j 0 = j 2 ∧ j 1 = j 3) ∨ (j 0 = j 3 ∧ j 1 = j 2) := by
  obtain ⟨k0, hk0, e0⟩ := h 0
  obtain ⟨k1, hk1, e1⟩ := h 1
  obtain ⟨k2, hk2, e2⟩ := h 2
  obtain ⟨k3, hk3, e3⟩ := h 3
  fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases k3 <;> simp at hk0 hk1 hk2 hk3 e0 e1 e2 e3 <;> omega

/-- A nonzero `Gt` forces the four entries (in `T`) to pair up inside blocks. -/
theorem Gt_pair {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    {a b c d : ℕ} (ha : a ∈ (range J).biUnion S) (hb : b ∈ (range J).biUnion S)
    (hc' : c ∈ (range J).biUnion S) (hd : d ∈ (range J).biUnion S)
    (hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i) (hG : Gt ![a, b, c, d] ≠ 0) :
    ((a, b) ∈ Pset J S ∧ (c, d) ∈ Pset J S) ∨ ((a, c) ∈ Pset J S ∧ (b, d) ∈ Pset J S) ∨
      ((a, d) ∈ Pset J S ∧ (b, c) ∈ Pset J S) := by
  simp only [Finset.mem_biUnion, Finset.mem_range] at ha hb hc' hd
  obtain ⟨ja, hja, ha⟩ := ha
  obtain ⟨jb, hjb, hb⟩ := hb
  obtain ⟨jc, hjc, hc'⟩ := hc'
  obtain ⟨jd, hjd, hd⟩ := hd
  have hmem : ∀ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i ∈ S ((![ja, jb, jc, jd] : Fin 4 → ℕ) i) ∧
      (![ja, jb, jc, jd] : Fin 4 → ℕ) i < J := by
    intro i; fin_cases i <;> simp [ha, hb, hc', hd, hja, hjb, hjc, hjd]
  have hnoiso : ∀ i : Fin 4, ∃ k, k ≠ i ∧ (![ja, jb, jc, jd] : Fin 4 → ℕ) i = (![ja, jb, jc, jd] : Fin 4 → ℕ) k := by
    intro i
    by_contra h
    push Not at h
    apply hG
    refine Gt_eq_zero _ hpos i fun k hk => ?_
    by_contra hnc
    exact h k hk (by
      by_contra hne
      exact hnc (cross_cop hblk hc (hmem i).2 (hmem k).2 hne (hmem i).1 (hmem k).1))
  rcases pairing_of_noiso _ hnoiso with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at e1 e2
  · left; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hb⟩, mem_Pset.2 ⟨jc, hjc, hc', e2 ▸ hd⟩⟩
  · right; left; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hc'⟩, mem_Pset.2 ⟨jb, hjb, hb, e2 ▸ hd⟩⟩
  · right; right; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hd⟩, mem_Pset.2 ⟨jb, hjb, hb, e2 ▸ hc'⟩⟩

theorem Pset_disj {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    (↑(range J) : Set ℕ).PairwiseDisjoint fun j => S j ×ˢ S j := by
  intro j hj k hk hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro ⟨s, s'⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  have hj' : j < J := by simpa using hj
  have hk' : k < J := by simpa using hk
  have hcp := cross_cop hblk hc hj' hk' hne h1.1 h2.1
  have h1s : s = 1 := (Nat.coprime_self s).1 hcp
  have := ((hblk j hj').2 s h1.1).1
  rw [h1s] at this
  have h3 := (hblk j hj').1
  norm_num at this
  linarith

/-- `1/lcm = gcd/(a b)`. -/
theorem inv_lcm_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / ((Nat.lcm a b : ℕ) : ℝ) = (Nat.gcd a b : ℝ) / ((a : ℝ) * b) := by
  have hL : (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) = (a : ℝ) * b := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm a b)
  have hL0 : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hb).ne'
  have hs0 : (a : ℝ) * b ≠ 0 := by positivity
  rw [← hL]
  field_simp

theorem block_pair_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    (C4 CG : ℝ) (hC4 : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C4)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG)
    (hC40 : 0 ≤ C4) (hCG0 : 0 ≤ CG) {j k : ℕ} (hj : j < J) (hk : k < J) :
    ∑ p ∈ S j ×ˢ S j, ∑ q ∈ S k ×ˢ S k, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) ≤
      C4 + CG ^ 2 := by
  simp only [Finset.sum_product]
  have hpos : ∀ j, j < J → ∀ s ∈ S j, 0 < s := fun j hj s hs => by
    have := ((hblk j hj).2 s hs).1
    have h3 := (hblk j hj).1
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  by_cases hjk : j = k
  · subst hjk
    have := hC4 (z j) (by linarith [(hblk j hj).1]) (S j) (hblk j hj).2
    nlinarith [sq_nonneg CG]
  · have hterm : ∀ a ∈ S j, ∀ b ∈ S j, ∀ c ∈ S k, ∀ d ∈ S k,
        1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ) ≤
          ((Nat.gcd a b : ℝ) / ((a : ℝ) * b)) * ((Nat.gcd c d : ℝ) / ((c : ℝ) * d)) := by
      intro a ha b hb c hc' d hd
      have pa := hpos j hj a ha
      have pb := hpos j hj b hb
      have pc := hpos k hk c hc'
      have pd := hpos k hk d hd
      rw [← inv_lcm_eq pa pb, ← inv_lcm_eq pc pd, one_div_mul_one_div]
      have hcop : Nat.Coprime (a * b) (c * d) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_left (cross_cop hblk hc hj hk hjk ha hc')
          (cross_cop hblk hc hj hk hjk hb hc'))
          (Nat.Coprime.mul_left (cross_cop hblk hc hj hk hjk ha hd) (cross_cop hblk hc hj hk hjk hb hd))
      have hcop' : Nat.Coprime (a.lcm b) (c.lcm d) :=
        Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul c d) (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul a b) hcop)
      have hdvd : a.lcm b * c.lcm d ∣ a.lcm (b.lcm (c.lcm d)) := by
        refine hcop'.mul_dvd_of_dvd_of_dvd ?_ ?_
        · exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
            ((Nat.dvd_lcm_left b _).trans (Nat.dvd_lcm_right a _))
        · exact Nat.lcm_dvd (((Nat.dvd_lcm_left c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _))
            (((Nat.dvd_lcm_right c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _))
      have hle := Nat.le_of_dvd (Nat.lcm_pos pa (Nat.lcm_pos pb (Nat.lcm_pos pc pd))) hdvd
      have hle' : ((a.lcm b : ℕ) : ℝ) * ((c.lcm d : ℕ) : ℝ) ≤ ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hp : (0 : ℝ) < ((a.lcm b : ℕ) : ℝ) * ((c.lcm d : ℕ) : ℝ) := by
        have := Nat.lcm_pos pa pb
        have := Nat.lcm_pos pc pd
        positivity
      exact one_div_le_one_div_of_le hp hle'
    calc ∑ a ∈ S j, ∑ b ∈ S j, ∑ c ∈ S k, ∑ d ∈ S k, 1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ)
        ≤ ∑ a ∈ S j, ∑ b ∈ S j, ∑ c ∈ S k, ∑ d ∈ S k,
          ((Nat.gcd a b : ℝ) / ((a : ℝ) * b)) * ((Nat.gcd c d : ℝ) / ((c : ℝ) * d)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
            Finset.sum_le_sum fun d hd => hterm a ha b hb c hc' d hd
      _ = (∑ a ∈ S j, ∑ b ∈ S j, (Nat.gcd a b : ℝ) / ((a : ℝ) * b)) *
          (∑ c ∈ S k, ∑ d ∈ S k, (Nat.gcd c d : ℝ) / ((c : ℝ) * d)) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ ≤ CG * CG := by
          have h1 := hCG (z j) (by linarith [(hblk j hj).1]) (S j) (hblk j hj).2
          have h2 := hCG (z k) (by linarith [(hblk k hk).1]) (S k) (hblk k hk).2
          have n1 : 0 ≤ ∑ a ∈ S j, ∑ b ∈ S j, (Nat.gcd a b : ℝ) / ((a : ℝ) * b) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hCG0
      _ ≤ C4 + CG ^ 2 := by nlinarith

/-- Pairs of same-block pairs: the pairing sum of Lemma 16. -/
theorem Pset_sum_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    (C4 CG : ℝ) (hC4 : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C4)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG)
    (hC40 : 0 ≤ C4) (hCG0 : 0 ≤ CG) :
    ∑ p ∈ Pset J S, ∑ q ∈ Pset J S, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) ≤
      (J : ℝ) ^ 2 * (C4 + CG ^ 2) := by
  have hd := Pset_disj hblk hc
  unfold Pset
  rw [Finset.sum_biUnion hd]
  simp only [Finset.sum_biUnion hd]
  calc ∑ j ∈ range J, ∑ p ∈ S j ×ˢ S j, ∑ k ∈ range J, ∑ q ∈ S k ×ˢ S k,
        1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ)
      = ∑ j ∈ range J, ∑ k ∈ range J, ∑ p ∈ S j ×ˢ S j, ∑ q ∈ S k ×ˢ S k,
        1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ j ∈ range J, ∑ k ∈ range J, (C4 + CG ^ 2) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          block_pair_le hblk hc C4 CG hC4 hCG hC40 hCG0 (by simpa using hj) (by simpa using hk)
    _ = (J : ℝ) ^ 2 * (C4 + CG ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Sum over `T^4` of the same-block pairing indicator is the sum over pairs of same-block pairs. -/
theorem S4_eq_Pset (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : P ⊆ T ×ˢ T) (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (if (a, b) ∈ P ∧ (c, d) ∈ P then g a b c d else 0) =
      ∑ p ∈ P, ∑ q ∈ P, g p.1 p.2 q.1 q.2 := by
  have e : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (if (a, b) ∈ P ∧ (c, d) ∈ P then g a b c d else 0) =
      ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, (if p ∈ P ∧ q ∈ P then g p.1 p.2 q.1 q.2 else 0) := by
    simp only [Finset.sum_product]
  have inner : ∀ p : ℕ × ℕ, ∑ q ∈ T ×ˢ T, (if p ∈ P ∧ q ∈ P then g p.1 p.2 q.1 q.2 else 0) =
      if p ∈ P then ∑ q ∈ P, g p.1 p.2 q.1 q.2 else 0 := by
    intro p
    by_cases hp : p ∈ P
    · simp only [hp, true_and, if_true]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hP]
    · simp [hp]
  rw [e, Finset.sum_congr rfl fun p _ => inner p, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hP]

theorem S4_swap23 (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem S4_rot (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- **Lemma 16**, fourth moment over blocks. -/
theorem L16_dev : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => (rc T n - ms T) ^ 4) ≤
      C * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo := by
  obtain ⟨C4, hC4pos, hC4⟩ := L12_lcm4
  obtain ⟨CG, hCG0, hCG⟩ := L12_gcd
  refine ⟨48 * (C4 + CG ^ 2), by positivity, fun J T hT W hlo hhi => ?_⟩
  obtain ⟨z, S, hblk, hc, rfl⟩ := hT
  set T : Finset ℕ := (range J).biUnion S with hTdef
  set P : Finset (ℕ × ℕ) := Pset J S with hPdef
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hposT := blocks_coprime (T := T) ⟨z, S, hblk, hc, rfl⟩
  -- the fourth power as a sum over 4-tuples
  have hrc : ∀ n, rc T n - ms T = ∑ s ∈ T, (ind (s ∣ n) - 1 / (s : ℝ)) := by
    intro n
    rw [rc_eq_ind, Finset.sum_sub_distrib]
    rfl
  have h4 : ∀ n : ℕ, (rc T n - ms T) ^ 4 = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
      ∏ i : Fin 4, (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) -
        1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ)) := by
    intro n
    rw [hrc n, show ∀ x : ℝ, x ^ 4 = x * x * x * x from fun x => by ring]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_four]
    ring
  have hsum : W.sum (fun n => (rc T n - ms T) ^ 4) = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
      W.sum (fun n => ∏ i : Fin 4, (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) -
        1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ))) := by
    simp only [h4, Win.sum_finset_sum]
  -- the pairing weights
  let w : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => 1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ)
  let f : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => if (a, b) ∈ P ∧ (c, d) ∈ P then w a b c d else 0
  have hw0 : ∀ a b c d, 0 ≤ w a b c d := fun a b c d => by positivity
  have hf0 : ∀ a b c d, 0 ≤ f a b c d := fun a b c d => by
    simp only [f]; split_ifs
    · exact hw0 _ _ _ _
    · exact le_rfl
  have hw2 : ∀ a b c d, w a c b d = w a b c d := fun a b c d => by
    simp only [w]
    rw [show c.lcm (b.lcm d) = b.lcm (c.lcm d) by
      rw [← Nat.lcm_assoc, Nat.lcm_comm c b, Nat.lcm_assoc]]
  have hw3 : ∀ a b c d, w a d b c = w a b c d := fun a b c d => by
    simp only [w, Nat.lcm_comm d, Nat.lcm_assoc]
  have hmemT : ∀ {a j}, j < J → a ∈ S j → a ∈ T := fun hj ha => by
    simp only [hTdef, Finset.mem_biUnion, Finset.mem_range]; exact ⟨_, hj, ha⟩
  have hPsub : P ⊆ T ×ˢ T := by
    rintro ⟨a, b⟩ hab
    obtain ⟨j, hj, ha, hb⟩ := mem_Pset.1 hab
    exact Finset.mem_product.2 ⟨hmemT hj ha, hmemT hj hb⟩
  -- pointwise bound on `|Gt|`
  have hG : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      |Gt ![a, b, c, d]| ≤ 16 * (f a b c d + f a c b d + f a d b c) := by
    intro a ha b hb c hc' d hd
    have hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i := by
      intro i
      fin_cases i
      · exact (hposT a ha).2
      · exact (hposT b hb).2
      · exact (hposT c hc').2
      · exact (hposT d hd).2
    have hnn := hf0 a b c d
    have hnn2 := hf0 a c b d
    have hnn3 := hf0 a d b c
    by_cases hG0 : Gt ![a, b, c, d] = 0
    · rw [hG0, abs_zero]; linarith
    · have hbd := Gt_abs_le _ hpos
      rw [lcm_univ_eq] at hbd
      have hb' : |Gt ![a, b, c, d]| ≤ 16 * w a b c d := by
        refine hbd.trans (le_of_eq ?_)
        simp only [w]; ring
      rcases Gt_pair hblk hc ha hb hc' hd hpos hG0 with h | h | h
      · have : f a b c d = w a b c d := by simp only [f]; rw [if_pos h]
        linarith
      · have : f a c b d = w a b c d := by simp only [f]; rw [if_pos h, hw2]
        linarith
      · have : f a d b c = w a b c d := by simp only [f]; rw [if_pos h, hw3]
        linarith
  have hGsum : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]| ≤
      48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 := by
    have hB := Pset_sum_le hblk hc C4 CG hC4 hCG hC4pos.le hCG0.le
    have e1 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d =
        ∑ p ∈ P, ∑ q ∈ P, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) :=
      S4_eq_Pset T P hPsub w
    have e2 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d =
        ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := S4_swap23 T f
    have e3 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c =
        ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := S4_rot T f
    calc ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]|
        ≤ ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, 16 * (f a b c d + f a c b d + f a d b c) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
            Finset.sum_le_sum fun d hd => hG a ha b hb c hc' d hd
      _ = 16 * ((∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d) +
            (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d) +
            (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 := by
          rw [e2, e3, e1]
          nlinarith [hB]
  -- combine
  rw [hsum]
  calc ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, W.sum (fun n => ∏ i : Fin 4,
        (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) - 1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ)))
      ≤ ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (W.len * |Gt ![a, b, c, d]| + 16 / W.lo) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
          Finset.sum_le_sum fun d hd => ?_
        have hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i := by
          intro i
          fin_cases i
          · exact (hposT a ha).2
          · exact (hposT b hb).2
          · exact (hposT c hc').2
          · exact (hposT d hd).2
        have h := (abs_le.mp (tuple_bound W hlo0 hhi _ hpos)).2
        have := mul_le_mul_of_nonneg_left (le_abs_self (Gt ![a, b, c, d])) hlen
        linarith
    _ = W.len * (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]|) +
          (T.card : ℝ) ^ 4 * (16 / W.lo) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo := by
        have := mul_le_mul_of_nonneg_left hGsum hlen
        have e : (T.card : ℝ) ^ 4 * (16 / W.lo) = 16 * (T.card : ℝ) ^ 4 / W.lo := by ring
        linarith

end E424
