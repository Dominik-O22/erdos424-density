module

public import E424.ToolDefs
public import E424.Tools.T7Aux3

@[expose] public section

/-!
# Erdős 424: tool T7. Absolute existential constants; Mathlib only.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- **T7**, second derivative test for sums. `λ ≤ 1` is needed (v2 omits it): for `λ > 1` and a short
interval around one integer the bound fails. -/
theorem T7_second_derivative_sum : ∃ C > 0, ∀ (a b lam h G0 G1 : ℝ) (φ φ' φ'' G G' : ℝ → ℝ),
    0 ≤ a → a ≤ b → 0 < lam → lam ≤ 1 → 1 ≤ h → 0 ≤ G0 → 0 ≤ G1 →
    (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧
      lam ≤ φ'' x ∧ φ'' x ≤ h * lam) →
    (∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G x| ≤ G0 ∧ |G' x| ≤ G1) →
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (G n : ℂ) * ee (φ n)‖ ≤
      C * h * (G0 + G1 * (b - a)) * ((b - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  refine ⟨15, by norm_num, ?_⟩
  intro a b lam h G0 G1 φ φ' φ'' G G' ha hab hlam hlam1 hh hG0 hG1 hφ hG
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs1 : Real.sqrt lam ≤ 1 := by rw [Real.sqrt_le_one]; exact hlam1
  have hba : 0 ≤ b - a := by linarith
  set s := Real.sqrt lam with hsdef
  set Bd := (b - a) * s + 1 / s with hBd
  have hBd0 : 0 < Bd := by positivity
  have hGsum : 0 ≤ G0 + G1 * (b - a) := by positivity
  have hrhs : 0 ≤ 15 * h * (G0 + G1 * (b - a)) * Bd := by
    have : 0 ≤ h := by linarith
    positivity
  set m := ⌊a⌋₊ with hm
  set M := ⌊b⌋₊ with hM
  have hma : (m : ℝ) ≤ a := Nat.floor_le ha
  have ham : a < m + 1 := Nat.lt_floor_add_one a
  have hMb : (M : ℝ) ≤ b := Nat.floor_le (by linarith)
  rcases le_or_gt M m with hMm | hMm
  · rw [Ioc_eq_empty (by omega)]
    simp only [sum_empty, norm_zero]
    exact hrhs
  -- reindex
  obtain ⟨N, hN⟩ : ∃ N, N = M - m := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by omega
  have hNb : (N : ℝ) < b - a + 1 := by
    have : (N : ℝ) = M - m := by rw [hN, Nat.cast_sub hMm.le]
    linarith
  have hIoc : ∑ n ∈ Ioc m M, (G n : ℂ) * ee (φ n)
      = ∑ i ∈ range N, (G ((m + 1 + i : ℕ) : ℝ) : ℂ) * ee (φ ((m + 1 + i : ℕ) : ℝ)) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    have : M + 1 - (m + 1) = N := by omega
    rw [this]
  rw [hIoc]
  set y : ℕ → ℝ := fun i => φ ((m + 1 + i : ℕ) : ℝ) with hy
  set E : ℕ → ℂ := fun i => ee (y i) with hE
  set g : ℕ → ℂ := fun i => (G ((m + 1 + i : ℕ) : ℝ) : ℂ) with hg
  have hEn : ∀ i, ‖E i‖ = 1 := fun i => by
    simp only [hE, ee]; exact Complex.norm_exp_ofReal_mul_I _
  -- partial sums
  set B := 7 * h * (b - a) * s + 15 / s with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ h := by linarith
    positivity
  have hpart : ∀ r, r ≤ N → ‖∑ i ∈ range r, E i‖ ≤ B := by
    intro r hr
    rcases r with _ | q
    · simpa using hB0
    have hq : (q : ℝ) < b - a := by
      have : ((q + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hr
      push_cast at this
      linarith
    have hcast : ∀ j : ℕ, y (j + 1) = φ (((m + 1 + j : ℕ) : ℝ) + 1) := fun j => by
      simp only [hy]; congr 1; push_cast; ring
    have hbnd : ∀ i j, i ≤ j → j < q → (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)
        ≤ φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ)) ∧
        lam * ((j : ℝ) - i - 1) ≤ (φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ))
          - (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)) ∧
        (φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ))
          - (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)) ≤ h * lam * ((j : ℝ) - i + 1) := by
      intro i j hij hj
      have := incr_bounds hlam hφ (n := m + 1 + i) (n' := m + 1 + j) (by omega)
        (by push_cast; linarith)
        (by
          have : ((m + 1 + j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : m + 1 + j + 1 ≤ M)
          push_cast at this ⊢; linarith)
      push_cast at this ⊢
      convert this using 3 <;> ring
    have hcore := core_sum y q lam h hlam hlam1 hh
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).1)
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).2.1)
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).2.2)
    rw [sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    rw [hEn]
    have h1s : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have hh0 : 0 ≤ h := by linarith
    have : 7 * h * q * s ≤ 7 * h * (b - a) * s := by gcongr
    have h15 : 14 / s + 1 ≤ 15 / s := by
      have : 14 / s + 1 / s = 15 / s := by ring
      linarith
    simp only [hE]
    linarith
  -- Abel summation
  have habel := sum_range_by_parts g E N
  simp only [smul_eq_mul] at habel
  have hterm : ∀ i, g i * E i = (G ((m + 1 + i : ℕ) : ℝ) : ℂ) * ee (φ ((m + 1 + i : ℕ) : ℝ)) :=
    fun i => rfl
  have hfinal : ‖∑ i ∈ range N, g i * E i‖ ≤ G0 * B + ((N : ℝ) - 1) * (G1 * B) := by
    rw [habel]
    refine (norm_sub_le _ _).trans ?_
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hNpos]; simp
    have hlast : ‖g (N - 1)‖ ≤ G0 := by
      simp only [hg, Complex.norm_real, Real.norm_eq_abs]
      refine (hG _ ⟨?_, ?_⟩).2.1
      · push_cast; linarith
      · have : ((m + 1 + (N - 1) : ℕ) : ℝ) ≤ M := by
          exact_mod_cast (by omega : m + 1 + (N - 1) ≤ M)
        linarith
    have h1 : ‖g (N - 1) * ∑ i ∈ range N, E i‖ ≤ G0 * B := by
      rw [norm_mul]
      exact mul_le_mul hlast (hpart N le_rfl) (norm_nonneg _) hG0
    have h2 : ‖∑ i ∈ range (N - 1), (g (i + 1) - g i) * ∑ j ∈ range (i + 1), E j‖
        ≤ ((N - 1 : ℕ) : ℝ) * (G1 * B) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ range (N - 1), ‖(g (i + 1) - g i) * ∑ j ∈ range (i + 1), E j‖ ≤ G1 * B := by
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        have hd : ‖g (i + 1) - g i‖ ≤ G1 := by
          have hx : ((m + 1 + (i + 1) : ℕ) : ℝ) = ((m + 1 + i : ℕ) : ℝ) + 1 := by push_cast; ring
          simp only [hg]
          rw [hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine unit_incr_le (fun x hx => ⟨(hG x hx).1, (hG x hx).2.2⟩) (by push_cast; linarith) ?_
          have : ((m + 1 + i + 1 : ℕ) : ℝ) ≤ M := by
            exact_mod_cast (by omega : m + 1 + i + 1 ≤ M)
          push_cast at this ⊢; linarith
        exact mul_le_mul hd (hpart (i + 1) (by omega)) (norm_nonneg _) hG1
      refine (sum_le_card_nsmul _ _ _ this).trans ?_
      simp
    rw [hN1] at h2
    linarith
  have hNm : (N : ℝ) - 1 ≤ b - a := by linarith
  have hBle : B ≤ 15 * h * Bd := by
    have hh0 : 0 ≤ h := by linarith
    have e1 : 7 * h * (b - a) * s ≤ 15 * h * ((b - a) * s) := by
      have : 0 ≤ h * ((b - a) * s) := by positivity
      linarith
    have e2 : 15 / s ≤ 15 * h * (1 / s) := by
      have : 15 / s * 1 ≤ 15 / s * h := mul_le_mul_of_nonneg_left hh (by positivity)
      calc 15 / s = 15 / s * 1 := by ring
        _ ≤ 15 / s * h := this
        _ = 15 * h * (1 / s) := by ring
    simp only [hB, hBd]
    linarith
  have hG1B : 0 ≤ G1 * B := by positivity
  calc _ ≤ G0 * B + ((N : ℝ) - 1) * (G1 * B) := hfinal
    _ ≤ G0 * B + (b - a) * (G1 * B) := by gcongr
    _ = (G0 + G1 * (b - a)) * B := by ring
    _ ≤ (G0 + G1 * (b - a)) * (15 * h * Bd) := mul_le_mul_of_nonneg_left hBle hGsum
    _ = 15 * h * (G0 + G1 * (b - a)) * Bd := by ring

end E424
