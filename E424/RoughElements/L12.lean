module

public import E424.Setup
public import E424.Tools.T3
public import E424.Tools.T10
public import E424.RoughElements.L12Aux

@[expose] public section

/-!
# Section 3 of the outline: L12
-/

set_option linter.style.header false
open Finset

namespace E424

/-- Members of a θ-family are positive, at most `z^200`, and z-rough. -/
theorem isFam_mem {z : ℝ} {S : Finset ℕ} (hz : 2 ≤ z) (hS : IsFam z S) {s : ℕ} (hs : s ∈ S) :
    0 < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s := by
  obtain ⟨h1, h2, h3⟩ := hS s hs
  refine ⟨?_, h2, h3⟩
  have : (0 : ℝ) < s := by linarith
  exact_mod_cast this

/-- **Lemma 12(b)**, four-fold lcm sum over a θ-family. -/
theorem L12_lcm4 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hsum : ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ)
      = ∑ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 1 / ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) := by
    simp only [Finset.sum_product]
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 0 < x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) ∧
      ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) ≤ z ^ 800 ∧
      Rough z (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS a1
    obtain ⟨p2, pb, rb⟩ := isFam_mem hz hS a2
    obtain ⟨p3, pc, rc⟩ := isFam_mem hz hS a3
    obtain ⟨p4, pd, rd⟩ := isFam_mem hz hS a4
    have hcd := lcm_le_mul_nat p3 p4
    have hbcd := (lcm_le_mul_nat p2 (Nat.lcm_pos p3 p4)).trans (Nat.mul_le_mul_left x.2.1 hcd)
    have habcd := (lcm_le_mul_nat p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4))).trans
      (Nat.mul_le_mul_left x.1 hbcd)
    refine ⟨Nat.lcm_pos p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4)), ?_,
      rough_lcm ra (rough_lcm rb (rough_lcm rc rd))⟩
    have hreal : ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ)
        ≤ (x.1 : ℝ) * ((x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ))) := by
      exact_mod_cast habcd
    calc _ ≤ _ := hreal
      _ ≤ z ^ 200 * (z ^ 200 * (z ^ 200 * z ^ 200)) := by
        gcongr
      _ = z ^ 800 := by ring
  have hB : ∀ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
      (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))),
      ((((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 800) ^ 4 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))).divisors.card ≤ 2 ^ 800 :=
      card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm4 S hpos.ne').trans (Nat.pow_le_pow_left hd 4)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S ×ˢ S ×ˢ S)
    (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) hB
  have hmass' := hmass z hz 800 (by norm_num)
    ((S ×ˢ S ×ˢ S ×ˢ S).image (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 800) ^ 4 * ∑ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
        (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))), 1 / (j : ℝ) := hfib
    _ ≤ ((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(b)**, mass. (Directly: `∑ 1/s ≤ ∏_{z<p≤z^200} (1-1/p)⁻¹`.) -/
theorem L12_mass : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ms S ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨A * ((200 : ℕ) : ℝ), mul_pos hA (by norm_num), fun z hz S hS => ?_⟩
  exact hmass z hz 200 (by norm_num) S fun s hs => isFam_mem hz hS hs

/-- **Lemma 12(b)**, gcd sum (`gcd/(s s') = 1/lcm`). -/
theorem L12_gcd : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s') ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hgcd : ∀ s ∈ S, ∀ s' ∈ S, (s.gcd s' : ℝ) / (s * s') = 1 / ((s.lcm s' : ℕ) : ℝ) := by
    intro s hs s' hs'
    obtain ⟨hpos, -, -⟩ := isFam_mem hz hS hs
    obtain ⟨hpos', -, -⟩ := isFam_mem hz hS hs'
    have hm : ((s.gcd s' : ℕ) : ℝ) * ((s.lcm s' : ℕ) : ℝ) = (s : ℝ) * s' := by
      exact_mod_cast Nat.gcd_mul_lcm s s'
    have hl : (0 : ℝ) < ((s.lcm s' : ℕ) : ℝ) := by exact_mod_cast Nat.lcm_pos hpos hpos'
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hpos
    have hs0' : (0 : ℝ) < s' := by exact_mod_cast hpos'
    rw [div_eq_div_iff (mul_pos hs0 hs0').ne' hl.ne']
    linear_combination hm
  have hsum : ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s')
      = ∑ x ∈ S ×ˢ S, 1 / ((x.1.lcm x.2 : ℕ) : ℝ) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => hgcd s hs s' hs'
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S, 0 < x.1.lcm x.2 ∧ ((x.1.lcm x.2 : ℕ) : ℝ) ≤ z ^ 400 ∧
      Rough z (x.1.lcm x.2) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS hx.1
    obtain ⟨q1, qb, rb⟩ := isFam_mem hz hS hx.2
    refine ⟨Nat.lcm_pos p1 q1, ?_, rough_lcm ra rb⟩
    have hnat : x.1.lcm x.2 ≤ x.1 * x.2 := lcm_le_mul_nat p1 q1
    have hreal : ((x.1.lcm x.2 : ℕ) : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hnat
    calc _ ≤ (x.1 : ℝ) * (x.2 : ℝ) := hreal
      _ ≤ z ^ 200 * z ^ 200 := by gcongr
      _ = z ^ 400 := by ring
  have hB : ∀ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2),
      ((((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 400) ^ 2 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm x.2).divisors.card ≤ 2 ^ 400 := card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm2 S hpos.ne').trans (Nat.pow_le_pow_left hd 2)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S) (fun x : ℕ × ℕ => x.1.lcm x.2) hB
  have hmass' := hmass z hz 400 (by norm_num) ((S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 400) ^ 2 * ∑ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2), 1 / (j : ℝ) :=
        hfib
    _ ≤ ((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(c)**, short intervals. -/
theorem L12_short : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ x l : ℝ, 0 < x →
    z ≤ x * l → ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ) ≤ C * l / Real.log z := by
  obtain ⟨C, hC, hT3⟩ := T3_rough_interval
  refine ⟨C, hC, fun z hz S hS x l hx hzl => ?_⟩
  have hlog : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hF : ∀ s ∈ S.filter (fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)),
      x < (s : ℝ) ∧ (s : ℝ) ≤ x + x * l ∧ Rough z s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have e : x * (1 + l) = x + x * l := by ring
    exact ⟨hs.2.1, le_of_le_of_eq hs.2.2 e, (isFam_mem hz hS hs.1).2.2⟩
  have hcard := hT3 z (x * l) x hz hzl hx.le _ hF
  calc ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ)
      ≤ ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / x :=
        Finset.sum_le_sum fun s hs => one_div_le_one_div_of_le hx (Finset.mem_filter.1 hs).2.1.le
    _ = ((S.filter fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)).card : ℝ) * (1 / x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (x * l) / Real.log z) * (1 / x) :=
        mul_le_mul_of_nonneg_right hcard (one_div_pos.2 hx).le
    _ = C * l / Real.log z := by
        field_simp

end E424
