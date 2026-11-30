module

public import E424.Setup

@[expose] public section

/-!
# Section 3 of the outline: L6

Words of affine maps `x ↦ a x - 1` with `a ∈ {2, 3}`. A block `[3, 2]` is `U1 : x ↦ 6x - 3`, a block
`[2, 3]` is `V1 : x ↦ 6x - 4`. A word of `k` blocks has slope `6^k`; its offset is read off the exponents.
-/

set_option linter.style.header false
open Finset

namespace E424

open Inp (evalInt evalInt_cons eval_cast_eq_evalInt Letter)

/-- Offset digit of a block: `3` for `U1`, `4` for `V1`. -/
def L6c (b : Bool) : ℕ := if b then 4 else 3

/-- `L6word bb n`: `n` blocks. Exponent `e` carries the block `bb e`; exponent `0` is the outermost
block, applied last. -/
def L6word (bb : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => L6word (fun e => bb (e + 1)) n ++ (if bb 0 then [2, 3] else [3, 2])

theorem evalInt_append (w v : List ℕ) (x : ℤ) :
    evalInt (w ++ v) x = evalInt v (evalInt w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, evalInt_cons, ih]

theorem L6word_letters (bb : ℕ → Bool) (n : ℕ) : ∀ a ∈ L6word bb n, a = 2 ∨ a = 3 := by
  induction n generalizing bb with
  | zero => simp [L6word]
  | succ n ih =>
      intro a ha
      simp only [L6word, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ih _ a ha
      · cases h : bb 0 <;> simp [h] at ha <;> omega

/-- Closed form of the affine map of a word. -/
theorem L6word_evalInt (n : ℕ) : ∀ (bb : ℕ → Bool) (x : ℤ),
    evalInt (L6word bb n) x = 6 ^ n * x - ∑ e ∈ range n, (L6c (bb e) : ℤ) * 6 ^ e := by
  induction n with
  | zero => intro bb x; simp [L6word, evalInt]
  | succ n ih =>
      intro bb x
      have hS : ∑ k ∈ range n, (L6c (bb (k + 1)) : ℤ) * 6 ^ (k + 1)
          = 6 * ∑ k ∈ range n, (L6c (bb (k + 1)) : ℤ) * 6 ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [L6word, evalInt_append, ih, Finset.sum_range_succ', hS]
      cases h : bb 0 <;> simp [evalInt, L6c, h] <;> ring

/-- The number of blocks: the exponents `e < P φ(P) + 2` carry the blocks. -/
def L6k (P : ℕ) : ℕ := P * Nat.totient P + 2

/-- Positions `e - 2` of the tail that carry `V1`: `t` multiples of `φ(P)`. Since `6^{2 + mφ} ≡ 36 mod P`,
choosing `t` of them shifts the offset by `36 t`. -/
def L6T (P t : ℕ) : Finset ℕ := (range t).image (fun m => m * Nat.totient P)

/-- Block choice at exponent `e`: exponent `0` is `top`, exponent `1` is `V1`, and the tail is `V1` exactly on
`L6T P t` (shifted by 2). -/
def L6bb (P : ℕ) (top : Bool) (t e : ℕ) : Bool :=
  if e = 0 then top else if e = 1 then true else decide (e - 2 ∈ L6T P t)

/-- The offset of the word `L6word (L6bb P top t) (L6k P)`: it evaluates to `6^k x - L6off`. -/
def L6off (P : ℕ) (top : Bool) (t : ℕ) : ℕ :=
  ∑ e ∈ range (L6k P), L6c (L6bb P top t e) * 6 ^ e

theorem L6c_le (b : Bool) : L6c b ≤ 4 := by cases b <;> simp [L6c]

/-- Digit sums with digits at most `4` stay below `6^n`. -/
theorem sum_digits_lt (c : ℕ → ℕ) (hc : ∀ e, c e ≤ 4) (n : ℕ) :
    5 * ∑ e ∈ range n, c e * 6 ^ e + 4 ≤ 4 * 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h : c n * 6 ^ n ≤ 4 * 6 ^ n := Nat.mul_le_mul_right _ (hc n)
      nlinarith

theorem L6off_lt (P : ℕ) (top : Bool) (t : ℕ) : L6off P top t < 6 ^ L6k P := by
  have h := sum_digits_lt (fun e => L6c (L6bb P top t e)) (fun e => L6c_le _) (L6k P)
  have hpos : 0 < 6 ^ L6k P := by positivity
  unfold L6off
  omega

theorem L6word_letters' (bb : ℕ → Bool) (n : ℕ) : ∀ a ∈ L6word bb n, Letter a := by
  intro a ha
  rcases L6word_letters bb n a ha with rfl | rfl <;> simp [Letter]

/-- Solve `36 t + a = 0` in `ZMod P` for some `t < P`, as `36` is a unit mod `P`. -/
theorem L6_solve (P : ℕ) [NeZero P] (h36 : Nat.Coprime 36 P) (a : ZMod P) :
    ∃ t < P, 36 * (t : ZMod P) + a = 0 := by
  set u : (ZMod P)ˣ := ZMod.unitOfCoprime 36 h36
  have hu : (u : ZMod P) = 36 := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  refine ⟨((-a) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, ← hu]
  linear_combination (-a) * Units.mul_inv u

/-- Offset split: the head is the two outer blocks, the tail is `V1` exactly on `L6T P t`. -/
theorem L6off_split (P t : ℕ) (top : Bool) (hφ : 0 < Nat.totient P) (ht : t ≤ P) :
    L6off P top t = L6c top + 6 * 4 + 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
      + ∑ m ∈ range t, 6 ^ (m * Nat.totient P + 2) := by
  have hsub : L6T P t ⊆ range (P * Nat.totient P) := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
    have hm' : m < P := by rw [Finset.mem_range] at hm; omega
    rw [Finset.mem_range]
    nlinarith
  have htail : ∑ e ∈ range (P * Nat.totient P), L6c (L6bb P top t (e + 2)) * 6 ^ (e + 2)
      = 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
        + ∑ m ∈ range t, 6 ^ (m * Nat.totient P + 2) := by
    have hterm : ∀ e, L6c (L6bb P top t (e + 2)) * 6 ^ (e + 2)
        = 3 * 6 ^ (e + 2) + if e ∈ L6T P t then 6 ^ (e + 2) else 0 := by
      intro e
      by_cases he : e ∈ L6T P t <;> simp [L6bb, L6c, he] <;> ring
    rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, L6T,
      Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hφ hxy)]
  unfold L6off
  rw [L6k, show P * Nat.totient P + 2 = (P * Nat.totient P + 1) + 1 from rfl, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [show ∀ e, e + 1 + 1 = e + 2 from fun e => rfl]
  rw [htail]
  have h1 : L6c (L6bb P top t 1) = 4 := by simp [L6bb, L6c]
  have h0 : L6c (L6bb P top t 0) = L6c top := by simp [L6bb]
  rw [h1, h0]
  ring

/-- **Lemmas 5 and 6.** For `P` coprime to 6 there is one length `k` such that for both residues
`r ∈ {0, 8}` mod 9 the words `w_i` in `U1 : x ↦ 6x - 3`, `V1 : x ↦ 6x - 4` (with offsets `o i`)
send `x ≡ i mod P` to multiples of `P`, and everything to the class `r` mod 9. -/
theorem L6 (P : ℕ) (hP : P.Coprime 6) (hP0 : 0 < P) : ∃ k ≥ 2, ∀ r : ℕ, r = 0 ∨ r = 8 →
    ∃ o : ℕ → ℕ, (∀ i, o i < 6 ^ k) ∧
      (∀ x ∈ A, 14 < x → 6 ^ k * x - o (x % P) ∈ A) ∧
      ∀ x, 1 ≤ x → P ∣ 6 ^ k * x - o (x % P) ∧ (6 ^ k * x - o (x % P)) % 9 = r := by
  have hφ : 0 < Nat.totient P := Nat.totient_pos.2 hP0
  refine ⟨L6k P, by unfold L6k; omega, ?_⟩
  intro r hr
  have : NeZero P := ⟨hP0.ne'⟩
  have hcop6 : Nat.Coprime 6 P := hP.symm
  have h36 : Nat.Coprime 36 P := by
    have := Nat.Coprime.pow_left 2 hcop6
    norm_num at this
    exact this
  -- Fermat: `6^φ(P) ≡ 1 mod P`, so `6^{mφ + 2} ≡ 36`
  have hpow : (6 : ZMod P) ^ Nat.totient P = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop6)
    push_cast at h
    exact h
  have hpow2 : ∀ m : ℕ, (6 : ZMod P) ^ (m * Nat.totient P + 2) = 36 := by
    intro m
    rw [pow_add, mul_comm m, pow_mul, hpow, one_pow]
    norm_num
  have h9sq : (9 : ℕ) ∣ 6 ^ 2 := by norm_num
  set top : Bool := decide (r = 8) with htop
  -- cast of the offset: every tail `V1` adds `36` mod P
  have hcast : ∀ t, t ≤ P → ((L6off P top t : ℕ) : ZMod P) = (L6c top : ZMod P) + 6 * 4
      + 3 * ∑ e ∈ range (P * Nat.totient P), (6 : ZMod P) ^ (e + 2) + 36 * (t : ZMod P) := by
    intro t ht
    rw [L6off_split P t top hφ ht]
    push_cast
    simp only [hpow2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  -- for each residue `i`, a tail length `t` with `offset ≡ 6^k i mod P`
  have hex : ∀ i : ℕ, ∃ t < P, ((L6off P top t : ℕ) : ZMod P) = (6 : ZMod P) ^ L6k P * (i : ZMod P) := by
    intro i
    obtain ⟨t, ht, h⟩ := L6_solve P h36 ((L6c top : ZMod P) + 6 * 4
      + 3 * ∑ e ∈ range (P * Nat.totient P), (6 : ZMod P) ^ (e + 2) - 6 ^ L6k P * (i : ZMod P))
    refine ⟨t, ht, ?_⟩
    rw [hcast t ht.le]
    linear_combination h
  choose τ hτP hτ using hex
  have hle : ∀ i x : ℕ, 1 ≤ x → L6off P top (τ i) ≤ 6 ^ L6k P * x := by
    intro i x hx
    have h1 := L6off_lt P top (τ i)
    have h2 : 6 ^ L6k P ≤ 6 ^ L6k P * x := Nat.le_mul_of_pos_right _ hx
    omega
  refine ⟨fun i => L6off P top (τ i), fun i => L6off_lt P top (τ i), ?_, ?_⟩
  · -- membership: the word `L6word` is a word in the letters, so `L2` applies
    intro x hxA hx14
    dsimp only
    have hW := L2 hxA hx14 (L6word (L6bb P top (τ (x % P))) (L6k P)) (L6word_letters' _ _)
    have hev : Inp.eval (L6word (L6bb P top (τ (x % P))) (L6k P)) x
        = 6 ^ L6k P * x - L6off P top (τ (x % P)) := by
      have h1 := eval_cast_eq_evalInt (L6word (L6bb P top (τ (x % P))) (L6k P)) (x := x)
        (by omega) (fun a ha => by
          rcases L6word_letters _ _ a ha with rfl | rfl <;> norm_num)
      rw [L6word_evalInt] at h1
      have h2 : ((6 ^ L6k P * x - L6off P top (τ (x % P)) : ℕ) : ℤ)
          = 6 ^ L6k P * (x : ℤ) - ∑ e ∈ range (L6k P), (L6c (L6bb P top (τ (x % P)) e) : ℤ) * 6 ^ e := by
        rw [Nat.cast_sub (hle _ _ (by omega))]
        unfold L6off
        push_cast
        ring
      exact_mod_cast h1.trans h2.symm
    rw [← hev]
    exact hW
  · -- congruences: `x ≡ i mod P` gives `6^k x ≡ 6^k i ≡ offset`, and mod 9 only the outer digits survive
    intro x hx1
    dsimp only
    have hxi : (x : ZMod P) = ((x % P : ℕ) : ZMod P) := (ZMod.natCast_mod x P).symm
    have h9k : 9 ∣ 6 ^ L6k P * x := by
      refine Dvd.dvd.mul_right ?_ x
      unfold L6k
      rw [pow_add]
      exact Dvd.dvd.mul_left h9sq _
    have hdiv : 9 ∣ 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
        + ∑ m ∈ range (τ (x % P)), 6 ^ (m * Nat.totient P + 2) := by
      refine dvd_add (Dvd.dvd.mul_left (Finset.dvd_sum fun e _ => ?_) 3)
        (Finset.dvd_sum fun m _ => ?_)
      · rw [pow_add]; exact Dvd.dvd.mul_left h9sq _
      · rw [pow_add]; exact Dvd.dvd.mul_left h9sq _
    have hoff9 : L6off P top (τ (x % P)) % 9 = (L6c top + 24) % 9 := by
      rw [L6off_split P _ top hφ (hτP _).le]
      omega
    constructor
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hle _ _ hx1), Nat.cast_mul, Nat.cast_pow]
      push_cast
      rw [hxi, hτ]
      ring
    · rcases hr with rfl | rfl
      · have hc : L6c top = 3 := by simp [L6c, htop]
        have := hle (x % P) x hx1
        omega
      · have hc : L6c top = 4 := by simp [L6c, htop]
        have := hle (x % P) x hx1
        omega

end E424
