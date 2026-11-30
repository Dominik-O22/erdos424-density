module

public import E424.DivisorMoments.L13

@[expose] public section

/-!
# Helpers for Section 4 (Moments)

Products of divisibility indicators, the expansion of `rc S n ^ 4` into tuples, and the bound on
rough divisors of `n ≤ z^k`.
-/

set_option linter.style.header false
open Finset

namespace E424

theorem ind_mul4_dvd (a b c d n : ℕ) :
    ind (a ∣ n) * ind (b ∣ n) * ind (c ∣ n) * ind (d ∣ n) = ind (a.lcm (b.lcm (c.lcm d)) ∣ n) := by
  unfold ind
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> by_cases hc : c ∣ n <;> by_cases hd : d ∣ n <;>
    simp [ha, hb, hc, hd, Nat.lcm_dvd_iff]

theorem rc_eq_ind (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, ind (s ∣ n) := by
  rw [rc_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ind
  split_ifs <;> rfl

theorem rc_pow4 (S : Finset ℕ) (n : ℕ) :
    rc S n ^ 4 = ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S,
      ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n) := by
  simp only [pow_succ, pow_zero, one_mul, rc_eq_ind, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
    Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun s₄ _ => ?_
  rw [ind_mul4_dvd]
  congr 2
  ac_rfl

open scoped Classical in
/-- Rough divisors of `n` number at most `2^k` when `n ≤ z^k`. Each prime `p > z` dividing `n` at
most doubles the count, since `s ↦ s / p` injects the divisible rough divisors into those of `n / p`. -/
theorem rough_divisors_card (z : ℝ) (hz : 2 ≤ z) (k n : ℕ) (hn : 1 ≤ n) (hnk : (n : ℝ) ≤ z ^ k) :
    (n.divisors.filter (Rough z)).card ≤ 2 ^ k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  by_cases hp : ∃ p, p.Prime ∧ p ∣ n ∧ z < p
  · obtain ⟨p, hpr, hpn, hzp⟩ := hp
    have hp2 := hpr.two_le
    have hpos : 0 < p := hpr.pos
    set m := n / p with hm_def
    have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [hnm, h, mul_zero] at hn; omega
      · exact h
    have hmn : m < n := by
      rw [hnm]; nlinarith
    -- the exponent drops by one
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero =>
        exfalso
        have : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hpn
        simp at hnk
        linarith
      | succ k' => exact ⟨k', rfl⟩
    have hmz : (m : ℝ) ≤ z ^ k' := by
      have hcast : (n : ℝ) = p * m := by exact_mod_cast hnm
      have hz0 : (0 : ℝ) < z := by linarith
      have h1 : (m : ℝ) * z ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_left (by exact_mod_cast hzp.le) (by positivity)
      have h2 : (m : ℝ) * z ≤ z ^ k' * z := by
        rw [pow_succ] at hnk; nlinarith
      exact le_of_mul_le_mul_right h2 hz0
    have ihm := ih m hmn k' hm1 hmz
    have hsub : n.divisors.filter (Rough z) ⊆
        m.divisors.filter (Rough z) ∪ (m.divisors.filter (Rough z)).image (· * p) := by
      intro s hs
      rw [mem_filter, Nat.mem_divisors] at hs
      obtain ⟨⟨hsn, -⟩, hsr⟩ := hs
      by_cases hps : p ∣ s
      · obtain ⟨t, rfl⟩ := hps
        rw [mem_union, mem_image]
        right
        refine ⟨t, ?_, mul_comm _ _⟩
        rw [mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, by omega⟩, fun q hq hqt => hsr q hq (dvd_mul_of_dvd_right hqt p)⟩
        rw [hnm] at hsn
        exact Nat.dvd_of_mul_dvd_mul_left hpos hsn
      · rw [mem_union]
        left
        rw [mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, by omega⟩, hsr⟩
        have hcop : Nat.Coprime s p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hps))
        rw [hnm] at hsn
        exact hcop.dvd_of_dvd_mul_left hsn
    calc (n.divisors.filter (Rough z)).card
        ≤ (m.divisors.filter (Rough z) ∪ (m.divisors.filter (Rough z)).image (· * p)).card :=
          card_le_card hsub
      _ ≤ (m.divisors.filter (Rough z)).card + ((m.divisors.filter (Rough z)).image (· * p)).card :=
          card_union_le _ _
      _ ≤ (m.divisors.filter (Rough z)).card + (m.divisors.filter (Rough z)).card :=
          Nat.add_le_add_left card_image_le _
      _ ≤ 2 ^ k' + 2 ^ k' := by omega
      _ = 2 ^ (k' + 1) := by ring
  · simp only [not_exists, not_and, not_lt] at hp
    have : n.divisors.filter (Rough z) ⊆ {1} := by
      intro s hs
      rw [mem_filter, Nat.mem_divisors] at hs
      obtain ⟨⟨hsn, -⟩, hsr⟩ := hs
      rw [mem_singleton]
      by_contra hne
      obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hne
      exact absurd (hp q hq (hqs.trans hsn)) (not_le.mpr (hsr q hq hqs))
    exact (card_le_card this).trans (by simp [Nat.one_le_two_pow])




/-- Product of indicators is the indicator of the conjunction. -/
theorem ind_and_eq (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  unfold ind
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `(s - a % s) + a` is a multiple of `s`, so `n ≡ s - a % s` is the class where `s ∣ n + a`. -/
theorem neg_mod_add_dvd (s a : ℕ) (hs : 0 < s) : (s - a % s + a) % s = 0 := by
  have h1 := Nat.mod_add_div a s
  have h2 := Nat.mod_lt a hs
  have h3 : s - a % s + a = s * (1 + a / s) := by
    rw [mul_add, mul_one]
    generalize s * (a / s) = t at *
    omega
  rw [h3, Nat.mul_mod_right]

/-- Two divisibility indicators with shifts `a`, `b`: the window sum is at most `len · gcd/(s s')` plus
`1/lo` when `a ≡ b` mod `gcd s s'` (Chinese remainder), and `0` otherwise. -/
theorem pair_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s s' : ℕ} (hs : 0 < s) (hs' : 0 < s')
    (a b : ℕ) :
    W.sum (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) ≤
      ind (a ≡ b [MOD Nat.gcd s s']) * (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) := by
  by_cases hc : a ≡ b [MOD Nat.gcd s s']
  · rw [ind_true hc, one_mul]
    have hs_pos : 0 < Nat.lcm s s' := Nat.lcm_pos hs hs'
    -- residues `c ≡ -a` mod s and `c' ≡ -b` mod s', compatible mod gcd
    have hc1 := neg_mod_add_dvd s a hs
    have hc2 := neg_mod_add_dvd s' b hs'
    have e1 : (s - a % s + a) ≡ 0 [MOD Nat.gcd s s'] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_left s s') (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc1))
    have e2 : (s' - b % s' + b) ≡ 0 [MOD Nat.gcd s s'] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_right s s') (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc2))
    have hc12 : (s - a % s) ≡ (s' - b % s') [MOD Nat.gcd s s'] :=
      Nat.ModEq.add_right_cancel' a ((e1.trans e2.symm).trans (Nat.ModEq.add_left (s' - b % s') hc.symm))
    obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≡ s - a % s [MOD s] ∧ k ≡ s' - b % s' [MOD s'] :=
      ⟨_, (Nat.chineseRemainder' hc12).2⟩
    have hka : k + a ≡ 0 [MOD s] := (Nat.ModEq.add_right a hk1).trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc1))
    have hkb : k + b ≡ 0 [MOD s'] := (Nat.ModEq.add_right b hk2).trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc2))
    have key : ∀ n, (s ∣ n + a ∧ s' ∣ n + b) ↔ n ≡ k [MOD Nat.lcm s s'] := by
      intro n
      have ks : s ∣ n + a ↔ n ≡ k [MOD s] := by
        rw [← Nat.modEq_zero_iff_dvd]
        constructor
        · intro h; exact Nat.ModEq.add_right_cancel' a (h.trans hka.symm)
        · intro h; exact (Nat.ModEq.add_right a h).trans hka
      have ks' : s' ∣ n + b ↔ n ≡ k [MOD s'] := by
        rw [← Nat.modEq_zero_iff_dvd]
        constructor
        · intro h; exact Nat.ModEq.add_right_cancel' b (h.trans hkb.symm)
        · intro h; exact (Nat.ModEq.add_right b h).trans hkb
      rw [ks, ks']
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.mod_lcm h1 h2
      · intro h; exact ⟨Nat.ModEq.of_dvd (Nat.dvd_lcm_left s s') h, Nat.ModEq.of_dvd (Nat.dvd_lcm_right s s') h⟩
    have hfun : (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) = fun n => ind (n ≡ k [MOD Nat.lcm s s']) :=
      funext fun n => by rw [ind_and_eq]; exact ind_congr (key n)
    rw [hfun]
    have h13 := abs_le.mp (L13 W hlo hhi (Nat.lcm s s') k hs_pos)
    have hL : (Nat.lcm s s' : ℝ) * (Nat.gcd s s' : ℝ) = (s : ℝ) * s' := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm s s')
    have hlen : W.len / (Nat.lcm s s' : ℝ) = W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) := by
      have hL0 : (Nat.lcm s s' : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      have hs0 : (s : ℝ) * s' ≠ 0 := by positivity
      rw [← hL]
      field_simp
    linarith [h13.2]
  · rw [ind_false hc, zero_mul]
    have hz : ∀ n, ind (s ∣ n + a) * ind (s' ∣ n + b) = 0 := by
      intro n
      unfold ind
      split_ifs with h1 h2 <;> try simp
      exfalso
      apply hc
      have g1 : Nat.gcd s s' ∣ n + a := (Nat.gcd_dvd_left s s').trans h1
      have g2 : Nat.gcd s s' ∣ n + b := (Nat.gcd_dvd_right s s').trans h2
      have e1 : n + a ≡ 0 [MOD Nat.gcd s s'] := Nat.modEq_zero_iff_dvd.2 g1
      have e2 : n + b ≡ 0 [MOD Nat.gcd s s'] := Nat.modEq_zero_iff_dvd.2 g2
      exact Nat.ModEq.add_left_cancel' n (e1.trans e2.symm)
    have : W.sum (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) = 0 := by
      simp only [hz]
      simp [Win.sum]
    rw [this]



/-- Among `i' ∈ [1, H]`, those with `h1 * i ≡ h1 * i'` mod `g` (with `g` coprime to `h1`) are at most `H / g + 1`. -/
theorem count_row (H g h1 i : ℕ) (hcop : Nat.Coprime g h1) :
    ((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card ≤ H / g + 1 := by
  have hcop' : Nat.gcd g h1 = 1 := hcop
  calc ((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card
      ≤ (range (H / g + 1)).card := by
        refine card_le_card_of_injOn (fun x => x / g) ?_ ?_
        · intro x hx
          rw [mem_coe, mem_filter, mem_Icc] at hx
          rw [mem_coe, mem_range, Nat.lt_succ_iff]
          exact Nat.div_le_div_right hx.1.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_filter] at hx hy
          have hmod : x ≡ y [MOD g] := by
            apply Nat.ModEq.cancel_left_of_coprime hcop'
            exact hx.2.symm.trans hy.2
          simp only at hxy
          have h1' := Nat.div_add_mod x g
          have h2' := Nat.div_add_mod y g
          unfold Nat.ModEq at hmod
          rw [hxy, hmod] at h1'
          omega
    _ = H / g + 1 := card_range _

/-- Per-pair bound used in Lemma 15: the compatible pairs over the shifts `h1 i` contribute at most
`1/(s s')`, plus `g/(H s s')` when `g > 1`. -/
theorem pair_count (H : ℕ) (hH : 1 ≤ H) (h1 g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime g h1) (s s' : ℝ)
    (hs : 0 < s) (hs' : 0 < s') :
    (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g])) *
        ((g : ℝ) / (s * s')) ≤
      1 / (s * s') + (if 1 < g then (g : ℝ) / ((H : ℝ) * (s * s')) else 0) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hrow : ∀ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) ≤ ((H / g + 1 : ℕ) : ℝ) := by
    intro i _
    have : ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) =
        (((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card : ℝ) := by
      unfold ind
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i' _ => ?_
      split_ifs <;> rfl
    rw [this]
    exact_mod_cast count_row H g h1 i hcop
  have hcard : ((Icc 1 H).card : ℝ) = H := by simp
  have hC : ∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) ≤
      (H : ℝ) * ((H / g + 1 : ℕ) : ℝ) := by
    calc _ ≤ ∑ i ∈ Icc 1 H, ((H / g + 1 : ℕ) : ℝ) := sum_le_sum hrow
      _ = (H : ℝ) * ((H / g + 1 : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul, hcard]
  have hss : 0 < s * s' := mul_pos hs hs'
  have hdiv : (0 : ℝ) ≤ (g : ℝ) / (s * s') := by positivity
  by_cases hg1 : 1 < g
  · rw [if_pos hg1]
    have hq : ((H / g : ℕ) : ℝ) * g ≤ H := by exact_mod_cast Nat.div_mul_le_self H g
    have hstep : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g])) *
        ((g : ℝ) / (s * s')) ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) * ((H / g + 1 : ℕ) : ℝ)) * ((g : ℝ) / (s * s')) := by
      gcongr
    have heq : (1 / (H : ℝ) ^ 2) * ((H : ℝ) * ((H / g + 1 : ℕ) : ℝ)) * ((g : ℝ) / (s * s')) =
        (((H / g : ℕ) : ℝ) * g + g) / ((H : ℝ) * (s * s')) := by
      push_cast
      field_simp
    have hfin : (((H / g : ℕ) : ℝ) * g + g) / ((H : ℝ) * (s * s')) ≤
        1 / (s * s') + (g : ℝ) / ((H : ℝ) * (s * s')) := by
      have hsum : 1 / (s * s') + (g : ℝ) / ((H : ℝ) * (s * s')) = ((H : ℝ) + g) / ((H : ℝ) * (s * s')) := by
        have hH0 : (H : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hsum]
      gcongr
    linarith
  · rw [if_neg hg1]
    have hg_one : g = 1 := by omega
    subst hg_one
    have hC1 : ∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD 1]) ≤ (H : ℝ) * H := by
      calc _ ≤ ∑ i ∈ Icc 1 H, (H : ℝ) := sum_le_sum fun i _ =>
            (sum_le_sum fun i' _ => ind_le_one _).trans (by simp)
        _ = (H : ℝ) * H := by rw [sum_const, nsmul_eq_mul, hcard]
    have hH2 : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
    have : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD 1])) *
        (((1 : ℕ) : ℝ) / (s * s')) ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) * H) * (((1 : ℕ) : ℝ) / (s * s')) := by
      gcongr
    have heq : (1 / (H : ℝ) ^ 2) * ((H : ℝ) * H) * (((1 : ℕ) : ℝ) / (s * s')) = 1 / (s * s') := by
      have hH0 : (H : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    linarith



/-- Along a chain of blocks, `z j ^ 200 ≤ z j'` for `j < j'`. -/
theorem chain_lt (J : ℕ) (z : ℕ → ℝ) (hz : ∀ j, j < J → 1 ≤ z j)
    (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    ∀ j j', j < j' → j' < J → z j ^ 200 ≤ z j' := by
  intro j j' hjj' hj'J
  induction j' with
  | zero => omega
  | succ k ih =>
    by_cases hk : j < k
    · have h1 := ih hk (by omega)
      have h2 : z k ≤ z k ^ 200 := le_self_pow₀ (hz k (by omega)) (by norm_num)
      have h3 := hc k hj'J
      linarith
    · have : j = k := by omega
      subst this
      exact hc j hj'J

/-- Distinct blocks are coprime: a common prime would be `> z j'` and `≤ z j ^ 200`. -/
theorem cross_gcd (J : ℕ) (z : ℕ → ℝ) (S : ℕ → Finset ℕ) (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j))
    (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) (j j' : ℕ) (hjj : j < j') (hj' : j' < J)
    {s s' : ℕ} (hs : s ∈ S j) (hs' : s' ∈ S j') : Nat.gcd s s' = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_left _ _)
  have hps' : p ∣ s' := hpg.trans (Nat.gcd_dvd_right _ _)
  have hsz := (hblk j (by omega)).2
  have hsz' := (hblk j' hj').2
  have hj3 := (hblk j (by omega)).1
  have hspos : 0 < s := by
    have := (hsz s hs).1
    exact_mod_cast (by linarith : (0 : ℝ) < s)
  have h1 : (p : ℝ) ≤ z j ^ 200 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hspos hps)).trans (hsz s hs).2.1
  have h2 : z j' < p := (hsz' s' hs').2.2 p hp hps'
  have h3 := chain_lt J z (fun k hk => by linarith [(hblk k hk).1]) hc j j' hjj hj'
  linarith

/-- Summed over pairs in `T`, the gcd weights `gcd/(s s')` with `gcd > 1` total at most `J` times the
single-family bound: only pairs inside one block contribute. -/
theorem block_gcd_sum (J : ℕ) (T : Finset ℕ) (hT : IsBlocks J T) (CG : ℝ)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG) :
    ∑ s ∈ T, ∑ s' ∈ T, (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) ≤ J * CG := by
  obtain ⟨z, S, hblk, hc, rfl⟩ := hT
  have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint S := by
    intro j hj j' hj' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    have hj1 : j < J := by simpa using hj
    have hj2 : j' < J := by simpa using hj'
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := cross_gcd J z S hblk hc j j' h hj2 hs hs'
      rw [Nat.gcd_self] at h1
      subst h1
      have := ((hblk j hj1).2 1 hs).1
      norm_num at this
      linarith [(hblk j hj1).1]
    · have h1 := cross_gcd J z S hblk hc j' j h hj1 hs' hs
      rw [Nat.gcd_self] at h1
      subst h1
      have := ((hblk j' hj2).2 1 hs').1
      norm_num at this
      linarith [(hblk j' hj2).1]
  calc ∑ s ∈ (range J).biUnion S, ∑ s' ∈ (range J).biUnion S,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0)
      = ∑ j ∈ range J, ∑ s ∈ S j, ∑ s' ∈ (range J).biUnion S,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) :=
        sum_biUnion hdisj
    _ = ∑ j ∈ range J, ∑ s ∈ S j, ∑ s' ∈ S j,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
        refine sum_congr rfl fun j hj => sum_congr rfl fun s hs => ?_
        rw [sum_biUnion hdisj, sum_eq_single j]
        · intro j' hj' hne
          apply sum_eq_zero
          intro s' hs'
          have hj1 : j < J := by simpa using hj
          have hj2 : j' < J := by simpa using hj'
          have hg : Nat.gcd s s' = 1 := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact (Nat.gcd_comm _ _).trans (cross_gcd J z S hblk hc j' j h hj1 hs' hs)
            · exact cross_gcd J z S hblk hc j j' h hj2 hs hs'
          simp [hg]
        · intro hj_not
          exact absurd hj hj_not
    _ ≤ ∑ j ∈ range J, CG := by
        refine sum_le_sum fun j hj => ?_
        have hj1 : j < J := by simpa using hj
        calc _ ≤ ∑ s ∈ S j, ∑ s' ∈ S j, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') := by
              refine sum_le_sum fun s _ => sum_le_sum fun s' _ => ?_
              split_ifs
              · exact le_rfl
              · positivity
          _ ≤ CG := hCG (z j) (by linarith [(hblk j hj1).1]) (S j) (hblk j hj1).2
    _ = J * CG := by simp

/-- `s ∣ n + a` is the single residue class `n ≡ s - a % s` mod `s`. -/
theorem single_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 0 < s) (a : ℕ) :
    W.len / s - 1 / W.lo ≤ W.sum (fun n => ind (s ∣ n + a)) := by
  have hk := neg_mod_add_dvd s a hs
  have hka : (s - a % s) + a ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hk)
  have key : ∀ n, s ∣ n + a ↔ n ≡ s - a % s [MOD s] := by
    intro n
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h; exact Nat.ModEq.add_right_cancel' a (h.trans hka.symm)
    · intro h; exact (Nat.ModEq.add_right a h).trans hka
  have hfun : (fun n => ind (s ∣ n + a)) = fun n => ind (n ≡ s - a % s [MOD s]) :=
    funext fun n => ind_congr (key n)
  rw [hfun]
  have h13 := abs_le.mp (L13 W hlo hhi s (s - a % s) hs)
  linarith [h13.1]

/-- Rough integers at `z ≥ 3` are coprime to `54`. -/
theorem rough_coprime54 {z : ℝ} (hz : 3 ≤ z) {s : ℕ} (hs : Rough z s) : Nat.Coprime s 54 := by
  have h2 : ¬ 2 ∣ s := fun h => by have := hs 2 Nat.prime_two h; norm_num at this; linarith
  have h3 : ¬ 3 ∣ s := fun h => by have := hs 3 Nat.prime_three h; norm_num at this; linarith
  have c2 : Nat.Coprime s 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  have c3 : Nat.Coprime s 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
  rw [this]
  exact Nat.Coprime.mul_right c2 (Nat.Coprime.pow_right 3 c3)

/-- Members of a union of blocks are coprime to `54` and positive. -/
theorem blocks_coprime {J : ℕ} {T : Finset ℕ} (hT : IsBlocks J T) :
    ∀ s ∈ T, Nat.Coprime s 54 ∧ 0 < s := by
  obtain ⟨z, S, hblk, -, rfl⟩ := hT
  intro s hs
  rw [mem_biUnion] at hs
  obtain ⟨j, hj, hsj⟩ := hs
  have hj' : j < J := by simpa using hj
  obtain ⟨h3, hfam⟩ := hblk j hj'
  obtain ⟨hz, -, hr⟩ := hfam s hsj
  refine ⟨rough_coprime54 h3 hr, ?_⟩
  have h0 : (0 : ℝ) < s := by linarith
  exact_mod_cast h0

/-- Expansion of the squared block average into products of divisibility indicators. -/
theorem sq_expand (T I : Finset ℕ) (H : ℕ) (hH : 1 ≤ H) (M : ℝ) (n h1 : ℕ) :
    ((∑ i ∈ I, rc T (n + h1 * i)) / H - M) ^ 2 =
      (1 / (H : ℝ) ^ 2) * (∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T,
          ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j)) -
        (2 * M / H) * (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) + M ^ 2 := by
  have hH0 : (H : ℝ) ≠ 0 := by
    have : (0 : ℝ) < H := by exact_mod_cast hH
    exact this.ne'
  simp only [rc_eq_ind]
  have e1 : (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_mul_sum]
  have e2 : ((∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) / H - M) ^ 2 =
      (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) ^ 2 / (H : ℝ) ^ 2 -
        (2 * M / H) * (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) + M ^ 2 := by
    field_simp
    ring
  rw [e2, e1]
  ring

/-- Swap the two index pairs of a four-fold sum, so the divisor pair `(s, s')` is outermost. -/
theorem sum_swap4 (I T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, f i j s s' =
      ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' := by
  calc ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, f i j s s'
      = ∑ i ∈ I, ∑ s ∈ T, ∑ j ∈ I, ∑ s' ∈ T, f i j s s' :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ s ∈ T, ∑ i ∈ I, ∑ j ∈ I, ∑ s' ∈ T, f i j s s' := sum_comm
    _ = ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' :=
        sum_congr rfl fun s _ => by
          calc ∑ i ∈ I, ∑ j ∈ I, ∑ s' ∈ T, f i j s s'
              = ∑ i ∈ I, ∑ s' ∈ T, ∑ j ∈ I, f i j s s' :=
                sum_congr rfl fun i _ => sum_comm
            _ = ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' := sum_comm

end E424
