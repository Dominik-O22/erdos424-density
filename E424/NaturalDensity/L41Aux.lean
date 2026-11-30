module

public import E424.RoughElements.L12
public import E424.Tools.T3

@[expose] public section

/-!
# Section 10: helpers for Lemma 41 (Turán-Kubilius in natural density)

Counting multiples in `(X, 2X]`, expanding the second moment of `rc T - ms T` over pairs of divisors,
and the gcd structure of blocks (distinct blocks are coprime, since each block is rough at a scale below the
next block).
-/

set_option linter.style.header false
open Finset

namespace E424

/-- The integers of `(X, 2X]` divisible by `d` are within 1 of `X/d`. -/
lemma card_dvd_Ioc_bounds {X : ℝ} (hX : 0 ≤ X) {d : ℕ} (hd : 0 < d) :
    X * (1 / (d : ℝ)) - 1 ≤ ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => d ∣ n)).card ∧
    ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => d ∣ n)).card ≤ X * (1 / (d : ℝ)) + 1 := by
  have h0 := abs_card_multiples_le hX hX hd
  rw [← two_mul] at h0
  have h := abs_le.1 h0
  have e : X * (1 / (d : ℝ)) = X / d := by ring
  rw [e]
  constructor <;> linarith [h.1, h.2]

/-- Expanding the second moment over `I`: a pair `s, t` contributes the multiples of `lcm s t`. -/
lemma sum_sq_expand (I T : Finset ℕ) :
    ∑ n ∈ I, (rc T n - ms T) ^ 2 =
      ∑ s ∈ T, ∑ t ∈ T, ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ)
        - 2 * ms T * ∑ s ∈ T, ((I.filter fun n => s ∣ n).card : ℝ)
        + ((I.filter fun n => 1 ∣ n).card : ℝ) * ms T ^ 2 := by
  have hpt : ∀ n : ℕ, (rc T n - ms T) ^ 2 =
      ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
        - 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0) + ms T ^ 2 := by
    intro n
    have hA : (∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)) ^ 2 =
        ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0) := by
      rw [sq, sum_mul_sum]
    rw [rc_eq_sum]
    calc _ = (∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)) ^ 2
          - 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0) + ms T ^ 2 := by ring
      _ = _ := by rw [hA]
  have hlcm : ∀ s t : ℕ, ∑ n ∈ I, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
      = ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ) := by
    intro s t
    rw [← sum_boole (fun n => Nat.lcm s t ∣ n) I]
    refine sum_congr rfl fun n _ => ?_
    by_cases h1 : s ∣ n <;> by_cases h2 : t ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
  have hdiv : ∀ s : ℕ, ∑ n ∈ I, (if s ∣ n then (1 : ℝ) else 0)
      = ((I.filter fun n => s ∣ n).card : ℝ) := fun s => by
    rw [← sum_boole (fun n => s ∣ n) I]
  have h1 : ∑ n ∈ I, ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
      = ∑ s ∈ T, ∑ t ∈ T, ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => hlcm s t
  have h2 : ∑ n ∈ I, 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)
      = 2 * ms T * ∑ s ∈ T, ((I.filter fun n => s ∣ n).card : ℝ) := by
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun s _ => hdiv s
  have h3 : ∑ n ∈ I, ms T ^ 2 = ((I.filter fun n => 1 ∣ n).card : ℝ) * ms T ^ 2 := by
    rw [filter_true_of_mem fun n _ => one_dvd n, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun n _ => hpt n, sum_add_distrib, sum_sub_distrib, h1, h2, h3]

/-- `1/lcm s t` splits as `1/(s t) + gcd/(s t)` when `gcd > 1`, and equals `1/(s t)` otherwise. -/
lemma one_div_lcm_le (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    1 / (Nat.lcm s t : ℝ) ≤
      1 / ((s : ℝ) * t) + (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
  have hgl : (Nat.gcd s t : ℝ) * (Nat.lcm s t : ℝ) = (s : ℝ) * t := by
    exact_mod_cast Nat.gcd_mul_lcm s t
  have hg : 0 < Nat.gcd s t := Nat.gcd_pos_of_pos_left t hs
  have hst : (0 : ℝ) < (s : ℝ) * t := by positivity
  have hl : (0 : ℝ) < Nat.lcm s t := by exact_mod_cast Nat.lcm_pos hs ht
  have h1st : (0 : ℝ) ≤ 1 / ((s : ℝ) * t) := by positivity
  split_ifs with h1
  · have e : 1 / (Nat.lcm s t : ℝ) = (Nat.gcd s t : ℝ) / ((s : ℝ) * t) := by
      rw [div_eq_div_iff hl.ne' hst.ne']
      linarith [hgl]
    rw [e]
    have : (0 : ℝ) ≤ 1 / ((s : ℝ) * t) := by positivity
    linarith
  · have hg1 : Nat.gcd s t = 1 := by omega
    have hl' : (Nat.lcm s t : ℝ) = (s : ℝ) * t := by
      rw [hg1] at hgl
      push_cast at hgl
      linarith [hgl]
    rw [hl', add_zero]

/-- Block scales increase: `z j ^ 200 ≤ z k` for `j < k < J`. -/
lemma blocks_scale {J : ℕ} {z : ℕ → ℝ} (hz : ∀ j < J, 3 ≤ z j)
    (hmono : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    ∀ j k, j < k → k < J → z j ^ 200 ≤ z k := by
  intro j k hjk
  have hjk' : j + 1 ≤ k := hjk
  clear hjk
  induction k, hjk' using Nat.le_induction with
  | base => intro hkJ; exact hmono j hkJ
  | succ k hjk ih =>
    intro hkJ
    have hk : k < J := by omega
    have h1 : z k ≤ z k ^ 200 := le_self_pow₀ (by linarith [hz k hk]) (by norm_num)
    exact (ih hk).trans (h1.trans (hmono k hkJ))

/-- Two different blocks are coprime: a number of block `j` is at most `z j ^ 200 ≤ z k`,
below every prime factor of a number of block `k`, which is `z k`-rough. -/
lemma gcd_eq_one_of_blocks {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hz : ∀ j < J, 3 ≤ z j) (hfam : ∀ j < J, IsFam (z j) (S j))
    (hscale : ∀ j k, j < k → k < J → z j ^ 200 ≤ z k)
    {j k : ℕ} (hjk : j < k) (hk : k < J) {s t : ℕ} (hs : s ∈ S j) (ht : t ∈ S k) :
    Nat.gcd s t = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_left s t)
  have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_right s t)
  obtain ⟨hzs, hsz, -⟩ := hfam j (by omega) s hs
  obtain ⟨-, -, hrt⟩ := hfam k hk t ht
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith [hz j (by omega)]
    exact_mod_cast this
  have h2 : (p : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd hs0 hps
  have h1 : z k < p := hrt p hp hpt
  linarith [hscale j k hjk hk]

/-- Every element of a union of blocks lies in one block. -/
lemma exists_block_of_mem {J : ℕ} {S : ℕ → Finset ℕ} {T : Finset ℕ} (hT : T = (range J).biUnion S)
    {s : ℕ} (hs : s ∈ T) : ∃ j < J, s ∈ S j := by
  rw [hT, mem_biUnion] at hs
  obtain ⟨j, hj, hsj⟩ := hs
  exact ⟨j, mem_range.1 hj, hsj⟩

/-- Sum over pairs of `T` restricted to `B × B`, for `B ⊆ T`, is at most the sum over `B × B`. -/
lemma sum_ite_block_le (T B : Finset ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ s t, 0 ≤ g s t) :
    ∑ s ∈ T, ∑ t ∈ T, (if s ∈ B ∧ t ∈ B then g s t else 0) ≤ ∑ s ∈ B, ∑ t ∈ B, g s t := by
  rw [← sum_product' (f := fun s t => if s ∈ B ∧ t ∈ B then g s t else 0),
    ← sum_product' (f := g), ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hg p.1 p.2
  intro p hp
  simp only [mem_filter, mem_product] at hp
  exact mem_product.2 hp.2

/-- Swap the order of a triple sum over `T × T × range J`. -/
lemma sum_swap_block (T : Finset ℕ) (J : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J, f s t j = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T, f s t j := by
  calc ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J, f s t j = ∑ s ∈ T, ∑ j ∈ range J, ∑ t ∈ T, f s t j :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T, f s t j := sum_comm

/-- The gcd part of the second moment: pairs with `gcd > 1` lie in a single block, so their
total weight is at most the sum of the `J` block sums. -/
lemma sum_gcd_gt_le {J : ℕ} {S : ℕ → Finset ℕ} {C : ℝ} {T : Finset ℕ} (hT : T = (range J).biUnion S)
    (hblk : ∀ j < J, ∑ s ∈ S j, ∑ t ∈ S j, (Nat.gcd s t : ℝ) / ((s : ℝ) * t) ≤ C)
    (hcop : ∀ j k, j < J → k < J → j ≠ k → ∀ s ∈ S j, ∀ t ∈ S k, Nat.gcd s t = 1) :
    ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
      ≤ J * C := by
  have hpair : ∀ s ∈ T, ∀ t ∈ T,
      (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) ≤
        ∑ j ∈ range J, (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
    intro s hs t ht
    split_ifs with hg
    · obtain ⟨j1, hj1, hs1⟩ := exists_block_of_mem hT hs
      obtain ⟨j2, hj2, ht2⟩ := exists_block_of_mem hT ht
      have hj : j1 = j2 := by
        by_contra hne
        have h1 := hcop j1 j2 hj1 hj2 hne s hs1 t ht2
        rw [h1] at hg
        omega
      subst hj
      calc _ = (if s ∈ S j1 ∧ t ∈ S j1 then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
            (if_pos ⟨hs1, ht2⟩).symm
        _ ≤ _ := single_le_sum (f := fun j => if s ∈ S j ∧ t ∈ S j then
              (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
            (fun j _ => by split_ifs <;> positivity) (mem_range.2 hj1)
    · exact sum_nonneg fun j _ => by split_ifs <;> positivity
  have hg : ∀ s t : ℕ, 0 ≤ (Nat.gcd s t : ℝ) / ((s : ℝ) * t) := fun s t => by positivity
  calc ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
      ≤ ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J,
          (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
        sum_le_sum fun s hs => sum_le_sum fun t ht => hpair s hs t ht
    _ = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T,
          (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
        sum_swap_block T J (fun s t j =>
          if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
    _ ≤ ∑ j ∈ range J, C := sum_le_sum fun j hj =>
        (sum_ite_block_le T (S j) (fun s t => (Nat.gcd s t : ℝ) / ((s : ℝ) * t)) hg).trans
          (hblk j (mem_range.1 hj))
    _ = J * C := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

end E424
