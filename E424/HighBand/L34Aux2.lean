module

public import E424.DirichletError.L29AuxD
public import E424.HighBand.L33Aux

@[expose] public section

/-!
# Lemma 34, auxiliary 2: the dyadic overlap, Jensen for the L33 average, and Proposition D on `W / s`

`dy_sum_bound`: summing `g(y)/N` over the dyadic scales `N = 2^k ∈ 𝒩(W)`, with `y ∈ sS(N/s)`, is at most
`(40/s)` times the `1/y`-weighted sum of `g` over the window `W / s`.
`jensen_centred`: `(b - H-average)²` is at most the average of `ind(b(y+j) ≠ b y)`, for 0/1 `b`.
`sum_pts_le`: that average summed over `W / s`, weighted by `1/y`, is `len * D_{W/s}` (Proposition D(ii)).
-/

set_option linter.style.header false
open Finset MeasureTheory

namespace E424

/-- At most five dyadic `2^k` lie in `[P/8, P/2)`-type windows: `P ≤ 8·2^k` and `2^k < 2P` for at most 5 `k`. -/
lemma dyadic_window_card (P : ℕ) (hP : 0 < P) (T : Finset ℕ) :
    (T.filter fun k => P ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * P).card ≤ 5 := by
  set L := Nat.log 2 P with hL
  have hsub : T.filter (fun k => P ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * P) ⊆ Finset.Ico (L - 3) (L + 2) := by
    intro k hk
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
    rw [mem_Ico]
    have a1 : 2 ^ L ≤ P := Nat.pow_log_le_self 2 hP.ne'
    have a2 : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
    have b1 : 2 ^ L ≤ 2 ^ (k + 3) := by
      refine a1.trans (h1.trans ?_)
      rw [pow_add]; omega
    have b2 : 2 ^ k < 2 ^ (L + 2) := by
      refine h2.trans ?_
      rw [pow_add]; omega
    have c1 : L ≤ k + 3 := (Nat.pow_le_pow_iff_right (by norm_num)).1 b1
    have c2 : k < L + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 b2
    constructor <;> omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Ico]; omega

/-- For `y ∈ sS Y`: `y ≤ 8Y`, `Y < 2y`, and `y ≥ 1` once `Y > 0`. -/
lemma mem_sS_bounds {Y : ℝ} {y : ℕ} (hY : 0 < Y) (hy : y ∈ sS Y) :
    (y : ℝ) ≤ 8 * Y ∧ Y < 2 * y ∧ 1 ≤ y := by
  unfold sS at hy
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hy
  have hA : (y : ℝ) ≤ 8 * Y := by
    have : (⌊8 * Y⌋₊ : ℝ) ≤ 8 * Y := Nat.floor_le (by positivity)
    have hy' : (y : ℝ) ≤ (⌊8 * Y⌋₊ : ℝ) := by exact_mod_cast h2
    linarith
  have hB : Y / 2 < (y : ℝ) := by
    have : Y / 2 < (⌊Y / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy' : (⌊Y / 2⌋₊ : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
    linarith
  refine ⟨hA, by linarith, ?_⟩
  by_contra hc
  have h0 : y = 0 := by omega
  subst h0
  simp at hB
  linarith

/-- Natural-number form of `y ∈ sS(2^k/s)`: `s y ≤ 8·2^k < 16 s y`-type bounds, and `y ≥ 1`. -/
lemma sS_nat_bounds (k s : ℕ) (hs : 1 ≤ s) {y : ℕ} (hy : y ∈ sS ((2 : ℝ) ^ k / s)) :
    s * y ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * (s * y) ∧ 1 ≤ y := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨hA, hB, hy1⟩ := mem_sS_bounds (by positivity) hy
  have h1 : (s : ℝ) * y ≤ 8 * 2 ^ k :=
    calc (s : ℝ) * y ≤ s * (8 * ((2 : ℝ) ^ k / s)) := mul_le_mul_of_nonneg_left hA hs0.le
      _ = 8 * 2 ^ k := by field_simp
  have h2 : (2 : ℝ) ^ k < 2 * (s * y) :=
    calc (2 : ℝ) ^ k = s * ((2 : ℝ) ^ k / s) := by field_simp
      _ < s * (2 * y) := mul_lt_mul_of_pos_left hB hs0
      _ = 2 * (s * y) := by ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, hy1⟩

/-- The pieces `sS(2^k/s)` for `k ∈ 𝒩(W)` lie in the window `W / s`. -/
lemma sS_sub_div_pts (W : Win) (hlo : 0 < W.lo) (s : ℕ) (hs : 1 ≤ s) (k : ℕ)
    (hk : 4 * W.lo ≤ 2 ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi) :
    sS ((2 : ℝ) ^ k / s) ⊆ (W.div s).pts := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  intro y hy
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k / s := by positivity
  obtain ⟨hA, hB, hy1⟩ := mem_sS_bounds hpos hy
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy1
  have hB' : (2 : ℝ) ^ k < 2 * y * s := (div_lt_iff₀ hs0).1 hB
  have hA' : (y : ℝ) * s ≤ 8 * 2 ^ k :=
    calc (y : ℝ) * s ≤ 8 * ((2 : ℝ) ^ k / s) * s := mul_le_mul_of_nonneg_right hA hs0.le
      _ = 8 * 2 ^ k := by field_simp
  rw [Win.mem_pts (W := W.div s) (div_nonneg hlo.le hs0.le)
    (div_nonneg (hlo.trans_le (by linarith [hk.1, (by positivity : (0 : ℝ) ≤ 2 ^ k)])).le hs0.le)]
  constructor
  · show W.lo / s < y
    rw [div_lt_iff₀ hs0]
    nlinarith [hk.1, hB']
  · show (y : ℝ) ≤ W.hi / s
    rw [le_div_iff₀ hs0]
    nlinarith [hk.2, hA']

/-- The overlap of the dyadic pieces `sS(2^k/s)`: `1/2^k ≤ 8/(s y)` on each piece, and each `y`
lies in at most five of them. -/
lemma dy_sum_bound (W : Win) (hlo : 0 < W.lo) (s : ℕ) (hs : 1 ≤ s) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y ≤
      (40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts, g y / y := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set h : ℕ → ℝ := fun y => 8 / (s : ℝ) * (g y / y) with hh
  have hh0 : ∀ y, 0 ≤ h y := fun y =>
    mul_nonneg (by positivity) (div_nonneg (hg y) (Nat.cast_nonneg y))
  have step1 : ∀ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y ≤
      ∑ y ∈ sS ((2 : ℝ) ^ k / s), h y := by
    intro k _
    rw [Finset.mul_sum]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hle, -, hy1⟩ := sS_nat_bounds k s hs hy
    have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    have hle' : (s : ℝ) * y ≤ 8 * 2 ^ k := by exact_mod_cast hle
    have key : 1 / (2 : ℝ) ^ k ≤ 8 / (s : ℝ) / y := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 1 / (2 : ℝ) ^ k * g y ≤ 8 / (s : ℝ) / y * g y := mul_le_mul_of_nonneg_right key (hg y)
      _ = h y := by simp only [hh]; ring
  have hcount : ∀ y : ℕ, (W.dy.filter fun k => y ∈ sS ((2 : ℝ) ^ k / s)).card ≤ 5 := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : W.dy.filter (fun k => 0 ∈ sS ((2 : ℝ) ^ k / s)) = ∅ := by
        ext k
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h0
        have := (sS_nat_bounds k s hs h0).2.2
        omega
      rw [this]; simp
    · refine (card_le_card ?_).trans (dyadic_window_card (s * y) (by positivity) W.dy)
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      obtain ⟨hb1, hb2, -⟩ := sS_nat_bounds k s hs hk2
      exact mem_filter.2 ⟨hk1, hb1, hb2⟩
  calc ∑ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y
      ≤ ∑ k ∈ W.dy, ∑ y ∈ sS ((2 : ℝ) ^ k / s), h y := sum_le_sum step1
    _ = ∑ k ∈ W.dy, ∑ y ∈ (W.div s).pts, if y ∈ sS ((2 : ℝ) ^ k / s) then h y else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_ite_mem, inter_eq_right.2]
        intro y hy
        exact sS_sub_div_pts W hlo s hs k (dy_spec hk) hy
    _ = ∑ y ∈ (W.div s).pts, ∑ k ∈ W.dy, if y ∈ sS ((2 : ℝ) ^ k / s) then h y else 0 :=
        sum_comm
    _ = ∑ y ∈ (W.div s).pts, ((W.dy.filter fun k => y ∈ sS ((2 : ℝ) ^ k / s)).card : ℝ) * h y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ (W.div s).pts, 5 * h y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (hh0 y)
    _ = (40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts, g y / y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [hh]
        ring

/-- Jensen for the L33 centring: for a `0/1` sequence `b`, `(b y - H-average)²` is at most the average
of the indicators `ind (b (y + j) ≠ b y)` over `j < H`. -/
lemma jensen_centred (b : ℕ → ℝ) (hb : ∀ n, b n = 0 ∨ b n = 1) {H : ℕ} (hH : 1 ≤ H) (y : ℕ) :
    (b y - (∑ j ∈ range H, b (y + j)) / H) ^ 2 ≤
      (1 / (H : ℝ)) * ∑ j ∈ range H, ind (b (y + j) ≠ b y) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsum : b y - (∑ j ∈ range H, b (y + j)) / H =
      (1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j)) := by
    have h1 : ∑ j ∈ range H, (b y - b (y + j)) = H * b y - ∑ j ∈ range H, b (y + j) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [h1]
    field_simp
  have hCS := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun j => b y - b (y + j))
  rw [card_range] at hCS
  have hsq : ∑ j ∈ range H, (b y - b (y + j)) ^ 2 = ∑ j ∈ range H, ind (b (y + j) ≠ b y) := by
    refine sum_congr rfl fun j _ => ?_
    rcases hb y with h1 | h1 <;> rcases hb (y + j) with h2 | h2 <;>
      simp [ind, h1, h2] <;> norm_num
  rw [hsum, ← hsq]
  calc ((1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j))) ^ 2
      = (1 / (H : ℝ)) ^ 2 * (∑ j ∈ range H, (b y - b (y + j))) ^ 2 := by ring
    _ ≤ (1 / (H : ℝ)) ^ 2 * ((H : ℝ) * ∑ j ∈ range H, (b y - b (y + j)) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = (1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j)) ^ 2 := by
        field_simp

/-- The `1/y`-weighted sum of the Jensen bound over the window `W / s`, with the averages of `F`
controlled by Proposition D(ii) on `W / s` (`j < H`, `1 ≤ j`, `D_{W/s}(j) ≤ e'`). -/
lemma sum_pts_le (W : Win) (hlen : 0 < W.len) (s : ℕ) (hs : 1 ≤ s) {H : ℕ} (hH : 1 ≤ H)
    {e' : ℝ} (he' : 0 ≤ e') (hD : ∀ j, 1 ≤ j → j < H → (W.div s).D j ≤ e')
    (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y)) :
    ∑ y ∈ (W.div s).pts, g y / y ≤ W.len * e' := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hlen' : (W.div s).len = W.len := Win.len_div hs0.ne'
  have hpos' : 0 < (W.div s).len := hlen' ▸ hlen
  have hsumD : ∀ j, ∑ y ∈ (W.div s).pts, ind (F (y + j) ≠ F y) / y = W.len * (W.div s).D j := by
    intro j
    have hD : (W.div s).D j = (W.div s).sum (fun n => ind (F (n + j) ≠ F n)) / (W.div s).len := rfl
    rw [hD, ← hlen']
    field_simp
    rfl
  calc ∑ y ∈ (W.div s).pts, g y / y
      ≤ ∑ y ∈ (W.div s).pts, (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y) / y := by
        refine sum_le_sum fun y _ => ?_
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp
        · have hy' : (0 : ℝ) < y := by exact_mod_cast hy
          calc g y / y ≤ ((1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y)) / y :=
                div_le_div_of_nonneg_right (hg y).2 hy'.le
            _ = (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y) / y := by
                rw [mul_div_assoc, sum_div]
    _ = (1 / (H : ℝ)) * ∑ j ∈ range H, W.len * (W.div s).D j := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        exact hsumD j
    _ ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, W.len * e' := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hlen.le
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · have h0 : (W.div s).D 0 = 0 := by simp [Win.D, Win.E, Win.sum, ind]
          rw [h0]; exact he'
        · exact hD j hj1 (mem_range.1 hj)
    _ = W.len * e' := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

end E424
