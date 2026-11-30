module

public import E424.Calc

@[expose] public section

/-!
# Section 5: hypothesis bundles.
`x` is any upper bound for the unknowns `|Δ_a^ρ|`, `dp = x + J⁻² + edge` is v2's `δ'`.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- What section 5 needs of the block family `T = ⋃_j S_j^ρ`. `K` is absolute. -/
structure RigHyp (K : ℝ) (W : Win) (J ρ : ℕ) (T : Finset ℕ) : Prop where
  mem : ∀ s ∈ T, s ∈ A ∧ s % 54 = ρ ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))
  le_ms : (J : ℝ) ≤ K * ms T
  ms_le : ms T ≤ K * J
  m4 : W.E (fun n => (rc T n - ms T) ^ 4) ≤ K * (J : ℝ) ^ 2
  m2 : ∀ H : ℕ, 1 ≤ H → W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤
    K * J / H + W.lo ^ (-(0.01 : ℝ))

/-- `|Δ_a| = M⁻¹ |E_W[1_{n ≡ a} f(n-1) (M - R n)]|`. -/
noncomputable def Dl (W : Win) (T : Finset ℕ) (a : ℕ) : ℝ :=
  |W.E fun n => ind (n % 54 = a) * f (n - 1) * (ms T - rc T n)| / ms T

/-- `b(r) = E_W[f 1_{n ≡ r mod 54}]`. -/
noncomputable def bcl (W : Win) (r : ℕ) : ℝ := W.E fun n => ind (n % 54 = r) * f n

/-- The setting of section 5. -/
structure Setup (K η N0 : ℝ) (W : Win) (J : ℕ) (T : ℕ → Finset ℕ) (x : ℝ) : Prop where
  adm : W.Adm η N0
  three_le : 3 ≤ J
  J_le : (J : ℝ) ≤ K * Real.log (Real.log W.lo)
  rig : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ)
  x_nonneg : 0 ≤ x
  bound : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ a < 54, Dl W (T ρ) a ≤ x

/-- v2's `δ' = Δ + J⁻² + edge`. -/
noncomputable def dp (W : Win) (J : ℕ) (x : ℝ) : ℝ := x + 1 / (J : ℝ) ^ 2 + W.edge

theorem Setup.mono {K η N0 N0' : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ} (hN : N0' ≤ N0)
    (h : Setup K η N0 W J T x) : Setup K η N0' W J T x :=
  ⟨h.adm.mono hN, h.three_le, h.J_le, h.rig, h.x_nonneg, h.bound⟩

theorem Setup.dp_pos {K η N0 : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ}
    (h : Setup K η N0 W J T x) : 0 < dp W J x := by
  have := edge_pos h.adm
  have := h.x_nonneg
  unfold dp; positivity

theorem Setup.edge_le_dp {K η N0 : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ}
    (h : Setup K η N0 W J T x) : W.edge ≤ dp W J x := by
  have := h.x_nonneg
  have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
  unfold dp; linarith

end E424
