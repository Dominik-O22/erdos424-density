module

public import E424.HighBand.L35

@[expose] public section

/-!
# Section 9: definitions
`Y5 = lo^0.4`, `ell = log Y5`, `Lt = τ ell`, `Wy = W / Y5`,
`X_y = [0.6 log lo + 3, log (hi/Y5) - 3 - 2 Lt]`, `X = X_y + ell`, both of length `Xlen`.
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

noncomputable def ell (W : Win) : ℝ := 0.4 * Real.log W.lo

noncomputable def Lt (W : Win) (τ : ℝ) : ℝ := τ * ell W

noncomputable def Y5 (W : Win) : ℝ := W.lo ^ (0.4 : ℝ)

noncomputable def Wy (W : Win) : Win := W.div (Y5 W)

noncomputable def Xlen (W : Win) (τ : ℝ) : ℝ := W.len - 6 - 2 * Lt W τ

/-- `d(u) = |X_y|⁻¹ ∫_{X_y} |F̄_n(x+u) - F̄_y(x)| dx`. -/
noncomputable def dq (W : Win) (τ u : ℝ) : ℝ :=
  (∫ x in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
    |Fb (Qs W.lo) (x + u) - Fb (Qs (Wy W).lo) x|) / Xlen W τ

/-- `ρ(x, x') = |X|⁻¹ ∫_X |F̄_n(z+x) - F̄_n(z+x')| dz`. -/
noncomputable def rhoq (W : Win) (τ x x' : ℝ) : ℝ :=
  (∫ z in (Real.log W.lo + 3)..(Real.log W.hi - 3 - 2 * Lt W τ),
    |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + x')|) / Xlen W τ

/-- The thick set `U` of Lemma 38. -/
def Uset (W : Win) (τ v : ℝ) : Set ℝ :=
  {u | u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) ∧ dq W τ u ≤ 2 * Real.sqrt v}

end E424
