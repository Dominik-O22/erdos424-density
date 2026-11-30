module

public import E424.Input.Gen
public import E424.Input.Cert

@[expose] public section

/-!
# Input, part 5: one step of the process (elementary identities)
-/

set_option linter.style.header false
open Finset

namespace E424.Inp

theorem act_letter (ν : Ex) (j : ℕ) : Letter (act ν j) := by
  unfold act Letter; split_ifs <;> omega

theorem slope_pos (ν : Ex) : 0 < ν.slope := by unfold Ex.slope; positivity

theorem slope_mul (ν : Ex) {a : ℕ} (ha : Letter a) : (ν.mul a).slope = a * ν.slope := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Ex.mul, Ex.slope, pow_succ] <;> ring

theorem om_mul (ν : Ex) {a : ℕ} (ha : Letter a) : (ν.mul a).om = ν.om + ell a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Ex.mul, Ex.om, ell] <;> omega

/-- `ed` is `10 +` the increment of `g`. -/
theorem g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    g κ (ν.mul a) + 10 = g κ ν + ed κ a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases κ <;>
    simp [Ex.mul, g, h1, h2, h3, ed] <;> omega

theorem ed_le (κ : Fin 6) {a : ℕ} (ha : Letter a) : ed κ a ≤ 20 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> revert κ <;> decide

/-- The image of an alive cell consists of alive cells. -/
theorem act_range (ν : Ex) {j : ℕ} (hj : Alive j) :
    39 ≤ act ν j * j ∧ act ν j * j + act ν j ≤ 72 := by
  obtain ⟨h3, h36⟩ := hj
  unfold act
  interval_cases j <;> simp <;> split_ifs <;> omega

theorem child_mod {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36)) :
    (act ν (N % 36) * N + r) % 36 = act ν (N % 36) * (N % 36) - 36 + r ∧
      (act ν (N % 36) * N + r) / 36 = act ν (N % 36) * (N / 36) + 1 := by
  have h := act_range ν hN
  set a := act ν (N % 36)
  have hdiv : a * N = a * (N % 36) + 36 * (a * (N / 36)) := by
    conv_lhs => rw [← Nat.mod_add_div N 36]
    ring
  constructor <;> omega

theorem child_alive {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36)) :
    Alive ((act ν (N % 36) * N + r) % 36) := by
  have h := act_range ν hN
  rw [(child_mod hN hr).1]
  unfold Alive
  omega

/-- Children of a valid node are valid maps. -/
theorem child_isMap {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36))
    (hm : IsMap ν.slope (N / 36)) :
    IsMap (ν.mul (act ν (N % 36))).slope ((act ν (N % 36) * N + r) / 36) := by
  rw [slope_mul _ (act_letter _ _), (child_mod hN hr).2]
  exact hm.step (act_letter _ _)

end E424.Inp
