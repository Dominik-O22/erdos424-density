module

public import E424.Tools.T2
public import E424.Tools.T10

@[expose] public section

/-!
# Erdős 424: tool T3. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Multiples of `d` in `(⌊x⌋, ⌊x+y⌋]`. -/
lemma abs_card_multiples_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    |(#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) - y / d| ≤ 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : #{n ∈ Ioc 0 ⌊x + y⌋₊ | d ∣ n} =
      #{n ∈ Ioc 0 ⌊x⌋₊ | d ∣ n} + #{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} := by
    rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab]
    exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div, ← Nat.floor_div_natCast,
    ← Nat.floor_div_natCast] at h1
  have h2 : (⌊(x + y) / d⌋₊ : ℝ) =
      ⌊x / d⌋₊ + (#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) := by exact_mod_cast h1
  have a1 := Nat.floor_le (show 0 ≤ x / d by positivity)
  have a2 := Nat.lt_floor_add_one (x / d)
  have b1 := Nat.floor_le (show 0 ≤ (x + y) / d by positivity)
  have b2 := Nat.lt_floor_add_one ((x + y) / d)
  rw [add_div] at b1 b2
  rw [← add_div] at b1 b2
  have e : (x + y) / d = x / d + y / d := add_div _ _ _
  rw [abs_le]
  constructor <;> linarith

/-- **T3**, rough numbers in intervals. -/
theorem T3_rough_interval : ∃ C > 0, ∀ z y x : ℝ, 2 ≤ z → z ≤ y → 0 ≤ x →
    ∀ s : Finset ℕ, (∀ n ∈ s, x < n ∧ (n : ℝ) ≤ x + y ∧ Rough z n) →
    (s.card : ℝ) ≤ C * y / Real.log z := by
  obtain ⟨c, C, K, -, hC, hK, hT2⟩ := T2_brun_hooley
  obtain ⟨A, hA, hT10⟩ := T10_mertens_prod
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  refine ⟨48 * Real.log K + 24 * C * A * Real.log K + 2, by positivity, ?_⟩
  intro z y x hz hzy hx s hs
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy : 0 ≤ y := by linarith
  set I := Ioc ⌊x⌋₊ ⌊x + y⌋₊ with hI
  have hsI : s ⊆ I := fun n hn => by
    obtain ⟨h1, h2, -⟩ := hs n hn
    exact mem_Ioc.2 ⟨(Nat.floor_lt hx).2 h1, Nat.le_floor h2⟩
  set w := z ^ ((1 : ℝ) / 24) with hw
  have hw24 : w ^ 24 = z := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hlw : Real.log z = 24 * Real.log w := by
    rw [← hw24, Real.log_pow]; norm_num
  rw [le_div_iff₀ hlz]
  rcases lt_or_ge w K with hwK | hwK
  · have h1 : Real.log w ≤ Real.log K := Real.log_le_log (by linarith) hwK.le
    have h2 : (#s : ℝ) ≤ 2 * y := by
      have := abs_card_multiples_le hx hy one_pos
      have h3 := (abs_le.1 this).2
      simp only [one_dvd, filter_true, Nat.cast_one, div_one] at h3
      have h4 : (#s : ℝ) ≤ #I := by exact_mod_cast card_le_card hsI
      linarith
    calc (#s : ℝ) * Real.log z ≤ 2 * y * (24 * Real.log K) := by
          rw [hlw]; exact mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = (48 * Real.log K) * y := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 24 * C * A * Real.log K := by positivity
          linarith
  · obtain ⟨lm, lp, hsupp, habs, hpt, -, hM, -⟩ := hT2 K w le_rfl hwK
    set S := primesIoc K w with hSdef
    set P := ∏ p ∈ S, p with hP
    have hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ w := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨h2, (Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 h1).2⟩
    have hlw0 : 0 < Real.log w := by linarith
    have hV := (hT10 K w hK' hwK).2
    set q := w ^ 12 with hq
    have hqq : q * q = z := by rw [hq, ← hw24]; ring
    have hwz : w ≤ z := by rw [← hw24]; exact le_self_pow₀ hw1 (by norm_num)
    have hcop : ∀ n ∈ s, n.Coprime P := fun n hn => by
      refine Nat.Coprime.prod_right fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).1.coprime_iff_not_dvd]
      intro hpn
      have := (hs n hn).2.2 p (hS p hp).1 hpn
      linarith [(hS p hp).2]
    have h1 : (#s : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d := by
      calc (#s : ℝ) = ∑ n ∈ s, if n.Coprime P then (1 : ℝ) else 0 := by
            rw [sum_congr rfl fun n hn => if_pos (hcop n hn)]; simp
        _ ≤ ∑ n ∈ I, if n.Coprime P then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg hsI fun n _ _ => by split_ifs <;> norm_num
        _ ≤ _ := sum_le_sum fun n _ => (hpt n).2
    have h2 : ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d =
        ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) ≤
        y * (∑ d ∈ P.divisors, lp d / d) + ∑ d ∈ P.divisors, if (d : ℝ) ≤ q then 1 else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      split_ifs with hdq
      · have e := abs_card_multiples_le hx hy (Nat.pos_of_mem_divisors hd)
        have : lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) ≤ 1 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (habs d) (abs_nonneg _) e
        calc _ = y * (lp d / d) + lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) := by ring
          _ ≤ _ := by linarith
      · rw [(hsupp d (not_le.1 hdq)).2]; simp
    have hq0 : 0 < q := by positivity
    have h4 : (∑ d ∈ P.divisors, if (d : ℝ) ≤ q then (1 : ℝ) else 0) ≤ q := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : #(P.divisors.filter fun d : ℕ => (d : ℝ) ≤ q) ≤ #(Ioc 0 ⌊q⌋₊) := card_le_card fun d hd => by
        obtain ⟨a, b⟩ := mem_filter.1 hd
        exact mem_Ioc.2 ⟨Nat.pos_of_mem_divisors a, Nat.le_floor b⟩
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hq0.le)
    have h5 : q * Real.log z ≤ 2 * y := by
      have e1 : Real.log z = 2 * Real.log q := by
        rw [← hqq, Real.log_mul hq0.ne' hq0.ne']; ring
      have e2 := Real.log_le_sub_one_of_pos hq0
      nlinarith
    have h6 : (y * ∑ d ∈ P.divisors, lp d / d) * Real.log z ≤ 24 * C * A * Real.log K * y := by
      calc _ ≤ (y * (C * (A * Real.log K / Real.log w))) * Real.log z := by
            gcongr
            exact hM.trans (by gcongr)
        _ = _ := by rw [hlw]; field_simp
    calc (#s : ℝ) * Real.log z ≤ (y * (∑ d ∈ P.divisors, lp d / d) + q) * Real.log z := by
          gcongr; linarith
      _ ≤ 24 * C * A * Real.log K * y + 2 * y := by rw [add_mul]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hlK.le hy]

end E424
