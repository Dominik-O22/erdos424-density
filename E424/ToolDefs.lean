module

public import Mathlib

@[expose] public section

/-!
# Erdős 424: definitions used by the tools
-/

set_option linter.style.header false
open Finset

namespace E424

/-- `n^{-it}` as `exp(-(t log n) i)`. -/
noncomputable def nit (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-(t * Real.log n : ℝ) * Complex.I)

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- Every prime factor of `n` exceeds `z`. (`0` is never rough for `z ≥ 2`, `1` always is.) -/
def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- The primes of `(u, v]` (`0 ≤ u`). -/
noncomputable def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

/-- The triangle kernel `ψ_Q(u) = Q (1 - Q|u|)_+`. -/
noncomputable def tri (Q u : ℝ) : ℝ := Q * max 0 (1 - Q * |u|)

end E424
