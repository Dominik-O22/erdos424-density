module

public import Mathlib

@[expose] public section

/-!
# Input, part 3: the controlled subdivision process

A *node* is a pair `(ν, N)`: an exponent vector `ν` with slope `Q = 2^e2 3^e3 5^e5 7^e7`, and `N : ℕ`.
It stands for the interval `[N, N+1) / (36 Q)`, for the state (cell) `N % 36`, and for the affine map
`x ↦ Q x - N / 36` (floor). One step picks the letter `a = act ν (N % 36)` and cuts the interval into
`a` equal parts: the children are `(ν · a, a N + r)`, `r < a`.
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

/-- Exponents of 2, 3, 5, 7. -/
@[ext] structure Ex where
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
deriving DecidableEq

namespace Ex

def slope (ν : Ex) : ℕ := 2 ^ ν.e2 * 3 ^ ν.e3 * 5 ^ ν.e5 * 7 ^ ν.e7

/-- Total number of prime factors: the clock. -/
def om (ν : Ex) : ℕ := ν.e2 + ν.e3 + ν.e5 + ν.e7

/-- Multiply by a letter. -/
def mul (ν : Ex) (a : ℕ) : Ex :=
  if a = 2 then { ν with e2 := ν.e2 + 1 }
  else if a = 3 then { ν with e3 := ν.e3 + 1 }
  else if a = 5 then { ν with e5 := ν.e5 + 1 }
  else if a = 9 then { ν with e3 := ν.e3 + 2 }
  else { ν with e2 := ν.e2 + 1, e7 := ν.e7 + 1 }

end Ex

/-- The three imbalances. They vanish at multiples of `(24, 27, 12, 2)`. -/
def h1 (ν : Ex) : ℤ := 2 * ν.e2 - 2 * ν.e3 + 2 * ν.e5 - 9 * ν.e7
def h2 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e3 + ν.e5 + 9 * ν.e7
def h3 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e5

/-- The signed imbalances `h1, -h1, h2, -h2, h3, -h3`. -/
def g (κ : Fin 6) (ν : Ex) : ℤ := ![h1 ν, -h1 ν, h2 ν, -h2 ν, h3 ν, -h3 ν] κ

/-- `Ω` of a letter. -/
def ell (a : ℕ) : ℕ := if a = 9 ∨ a = 14 then 2 else 1

/-- The letter used at state `j`. Only states 13, 20, 23 look at the imbalance. -/
def act (ν : Ex) (j : ℕ) : ℕ :=
  if j ≤ 4 then 14 else if j ≤ 7 then 9 else if j ≤ 12 then 5
  else if j = 13 then (if 0 < h1 ν then 3 else 5)
  else if j ≤ 19 then 3
  else if j = 20 then (if 0 < h2 ν then 3 else 2)
  else if j = 21 then 3
  else if j = 22 then 2
  else if j = 23 then (if 0 < h3 ν then 2 else 3)
  else 2

/-- The states. -/
def Alive (j : ℕ) : Prop := 3 ≤ j ∧ j < 36

/-- The stopped tree: subdivide (at most `n` times) until `Ω ≥ L`. -/
def leaves (L : ℕ) : ℕ → Ex → ℕ → Finset (Ex × ℕ)
  | 0, ν, N => {(ν, N)}
  | n + 1, ν, N =>
      if L ≤ ν.om then {(ν, N)}
      else (range (act ν (N % 36))).biUnion fun r =>
        leaves L n (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r)

end E424.Inp
