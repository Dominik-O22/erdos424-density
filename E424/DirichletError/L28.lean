module

public import E424.DirichletError.Basic

@[expose] public section

/-!
# Section 7 of the outline: L28
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- One dilated polynomial as a sum over multiples of `s`. -/
theorem Fp_dilate (s : ℕ) (hs : 1 ≤ s) (N t : ℝ) (hN : 0 < N) :
    ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t = ∑ n ∈ Icc 1 ⌊4 * N⌋₊,
      if s ∣ n then ((gw (n / N) / n * F (n / s) : ℝ) : ℂ) * nit n t else 0 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← sum_filter, Fp, mul_sum]
  refine sum_bij' (fun m _ => s * m) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc, Nat.le_floor_iff (by positivity)] at hm
    rw [mem_filter, mem_Icc, Nat.le_floor_iff (by positivity)]
    refine ⟨⟨Nat.mul_pos hs hm.1, ?_⟩, dvd_mul_right s m⟩
    have := hm.2
    rw [mul_div_assoc', le_div_iff₀ hs0] at this
    push_cast; linarith
  · intro n hn
    rw [mem_filter, mem_Icc, Nat.le_floor_iff (by positivity)] at hn
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left m hs, mem_Icc, Nat.le_floor_iff (by positivity)]
    refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1, ?_⟩
    rw [mul_div_assoc', le_div_iff₀ hs0]
    push_cast at h2; linarith
  · intro m _; exact Nat.mul_div_cancel_left m hs
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m hm
    have hm1 := (mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [Nat.mul_div_cancel_left m hs, nit_mul s m hs hm1]
    have e : gw ((m : ℝ) / (N / s)) = gw (((s * m : ℕ) : ℝ) / N) := by
      congr 1; push_cast; field_simp
    have e2 : gw (((s * m : ℕ) : ℝ) / N) / ((s * m : ℕ) : ℝ) * F m =
        (1 / s) * (gw ((m : ℝ) / (N / s)) * F m / m) := by
      rw [e]; push_cast; field_simp
    rw [e2]; push_cast; ring

/-- **Lemma 28**, exact identity: `Err_N^S(t) = ∑ gw(n/N) e^S(n) n^{-1-it}` with
`e^S(n) = F n - m⁻¹ ∑_{s ∣ n} F(n/s)`. -/
theorem L28 (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (N t : ℝ) (hN : 0 < N) :
    Err S N t = ∑ n ∈ Icc 1 ⌊4 * N⌋₊,
      ((gw (n / N) / n * (F n - (ms S)⁻¹ * ∑ s ∈ S with s ∣ n, F (n / s)) : ℝ) : ℂ) * nit n t := by
  rw [Err, sum_congr rfl fun s hs => Fp_dilate s (hS s hs) N t hN, sum_comm, mul_sum, Fp,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum]
  push_cast; ring

end E424
