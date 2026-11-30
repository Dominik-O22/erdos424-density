module

public import E424.Input.Gen

@[expose] public section

/-!
# Input, part 2: words (needed downstream by `S2.L2` and `RoughElements/L6`)

`eval w x` applies the maps `y ↦ a y - 1`, first letter first. `evalInt` is the same over `ℤ`.
-/

set_option linter.style.header false

namespace E424.Inp

def eval : List ℕ → ℕ → ℕ
  | [], x => x
  | a :: w, x => eval w (a * x - 1)

def evalInt : List ℕ → ℤ → ℤ
  | [], x => x
  | a :: w, x => evalInt w (a * x - 1)

@[simp] theorem eval_cons (a : ℕ) (w : List ℕ) (x : ℕ) : eval (a :: w) x = eval w (a * x - 1) := rfl
@[simp] theorem evalInt_cons (a : ℕ) (w : List ℕ) (x : ℤ) :
    evalInt (a :: w) x = evalInt w (a * x - 1) := rfl

theorem eval_cast_eq_evalInt (w : List ℕ) {x : ℕ} (hx : 1 ≤ x) (hw : ∀ a ∈ w, 2 ≤ a) :
    (eval w x : ℤ) = evalInt w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      have ha : 2 ≤ a := hw a (by simp)
      have h1 : 2 * 1 ≤ a * x := Nat.mul_le_mul ha hx
      rw [eval_cons, evalInt_cons, ih (by omega) fun b hb => hw b (by simp [hb])]
      congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ a * x)]
      ring

/-- Words in the letters preserve the elements above 14 (v2, Lemma 2). -/
theorem eval_gen {x : ℕ} (hx : Gen x) (h14 : 14 < x) (w : List ℕ) (hw : ∀ a ∈ w, Letter a) :
    Gen (eval w x) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
      have ha := hw a (by simp)
      have h := (IsMap.one.step ha).2 x hx h14
      simp only [mul_one, mul_zero, zero_add] at h
      exact ih h.1 h.2 fun b hb => hw b (by simp [hb])

end E424.Inp
