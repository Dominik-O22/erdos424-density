module

public import E424.DirichletError.L29
public import E424.DivisorMoments.Moments

@[expose] public section

/-!
# Helpers for Lemma 29 a/b (`L29ab.lean`)

Harmonic sums over windows, a constant-function bound for `Win.E`, and eventual power bounds.
-/

set_option linter.style.header false
open Finset Filter

namespace E424

/-- `∑_{a < n ≤ b} 1/n ≤ log b - log a` for `1 ≤ a ≤ b`, by telescoping `1/n ≤ log n - log (n-1)`. -/
theorem sum_inv_Ioc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / n ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast ha.trans hb
    have key : (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log b := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((b : ℝ) + 1) / b) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have e : 1 - (((b : ℝ) + 1) / b)⁻¹ = 1 / ((b : ℝ) + 1) := by
        field_simp
        ring
      linarith
    push_cast
    linarith

/-- `∑_{n ∈ W.pts} 1/n ≤ len + log 2` for `1 ≤ lo ≤ hi`. -/
theorem pts_inv_sum_le (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) :
    ∑ n ∈ W.pts, (1 : ℝ) / n ≤ W.len + Real.log 2 := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hfl : 1 ≤ ⌊W.lo⌋₊ := Nat.le_floor (by exact_mod_cast hlo)
  have hmono : ⌊W.lo⌋₊ ≤ ⌊W.hi⌋₊ := Nat.floor_mono hhi
  have hfl' : 1 ≤ ⌊W.hi⌋₊ := hfl.trans hmono
  refine (sum_inv_Ioc_le hfl hmono).trans ?_
  have hf : (1 : ℝ) ≤ ⌊W.lo⌋₊ := by exact_mod_cast hfl
  have h2 : W.lo / 2 ≤ (⌊W.lo⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one W.lo
    linarith
  have h3 : Real.log (W.lo / 2) ≤ Real.log ⌊W.lo⌋₊ :=
    Real.log_le_log (by positivity) h2
  have h4 : Real.log ⌊W.hi⌋₊ ≤ Real.log W.hi :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le hhi0.le)
  rw [Real.log_div hlo0.ne' (by norm_num)] at h3
  rw [Win.len, Real.log_div hhi0.ne' hlo0.ne']
  linarith

/-- The log-weighted average of a constant is at most twice the constant, once `log 2 ≤ len`. -/
theorem E_const_le (W : Win) (K : ℝ) (hK : 0 ≤ K) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi)
    (hl : Real.log 2 ≤ W.len) : W.E (fun _ => K) ≤ 2 * K := by
  have hlen : 0 < W.len := lt_of_lt_of_le (Real.log_pos one_lt_two) hl
  have hs : W.sum (fun _ => K) = K * ∑ n ∈ W.pts, (1 : ℝ) / n := by
    unfold Win.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hsum := pts_inv_sum_le W hlo hhi
  unfold Win.E
  rw [hs, div_le_iff₀ hlen]
  nlinarith

/-- `c (log lo)^n ≤ lo^δ` for large `lo`, any `δ > 0`, `c > 0`. -/
theorem eventually_log_pow_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ lo : ℝ in atTop, c * Real.log lo ^ n ≤ lo ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).bound (inv_pos.mpr hc)
  filter_upwards [h, eventually_ge_atTop 1] with lo hlo hge
  have hl : 0 ≤ Real.log lo := Real.log_nonneg hge
  have hp : 0 ≤ lo ^ δ := Real.rpow_nonneg (by linarith) δ
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl n),
    abs_of_nonneg hp] at hlo
  calc c * Real.log lo ^ n ≤ c * (c⁻¹ * lo ^ δ) := mul_le_mul_of_nonneg_left hlo hc.le
    _ = lo ^ δ := by field_simp

/-- `8 x^N ≤ x^(N+3)` for `x ≥ 8`. -/
theorem eight_mul_pow_le (x : ℝ) (N : ℕ) (hx : 8 ≤ x) : 8 * x ^ N ≤ x ^ (N + 3) := by
  have h0 : 0 ≤ x ^ N := pow_nonneg (by linarith) N
  have h3 : (8 : ℝ) ≤ x ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 3)
  rw [pow_add]
  calc 8 * x ^ N = x ^ N * 8 := mul_comm _ _
    _ ≤ x ^ N * x ^ 3 := mul_le_mul_of_nonneg_left h3 h0

/-- Final algebra of Lemma 29(b): with `M ≥ cS/100`, `R < ηQ`, `δ = e/(3 C29 G)`, `G = (1 + 100B/cS)²`,
`e2 = e cS/(3 C29 100 B)`, `ηQ = e cS²/(3 C29 10⁴)`, the error bracket is at most `C(ε+ε') + e`. -/
theorem L29b_alg (C29 B cS e δ G e2 ηQ R M ε ε' len : ℝ)
    (hC29 : 0 < C29) (hB : 0 < B) (hc : 0 < cS) (he : 0 < e) (hM : cS / 100 ≤ M) (hMpos : 0 < M)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (he2 : 0 < e2) (hR : R < ηQ) (hR0 : 0 ≤ R)
    (hδ : δ = e / (3 * C29 * G)) (hG : G = (1 + 100 * B / cS) ^ 2)
    (hηQ : ηQ = e * cS ^ 2 / (3 * C29 * 10 ^ 4)) (he2d : e2 = e * cS / (3 * C29 * (100 * B)))
    (hδ0 : 0 < δ) (hlen : 0 ≤ len) :
    C29 * len / M ^ 2 * (R + δ * (M + B) ^ 2 + B * (M * (ε + ε' + e2))) ≤
      (C29 * (100 * B / cS) * (ε + ε') + e) * len := by
  have h100 : cS ≤ 100 * M := by linarith
  have hBM : B / M ≤ 100 * B / cS := by
    rw [div_le_div_iff₀ hMpos hc]
    calc B * cS ≤ B * (100 * M) := mul_le_mul_of_nonneg_left h100 hB.le
      _ = 100 * B * M := by ring
  have hG' : (M + B) ^ 2 / M ^ 2 ≤ G := by
    have hrw : (M + B) ^ 2 / M ^ 2 = (1 + B / M) ^ 2 := by field_simp
    rw [hrw, hG]
    gcongr
  have hinv : 1 / M ^ 2 ≤ 10 ^ 4 / cS ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hMpos 2) (pow_pos hc 2)]
    calc 1 * cS ^ 2 = cS ^ 2 := one_mul _
      _ ≤ (100 * M) ^ 2 := pow_le_pow_left₀ hc.le h100 2
      _ = 10 ^ 4 * M ^ 2 := by ring
  have hs0 : 0 ≤ ε + ε' + e2 := by linarith
  have hkey : C29 * len / M ^ 2 * (R + δ * (M + B) ^ 2 + B * (M * (ε + ε' + e2))) =
      C29 * len * (R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2)) := by
    field_simp
  rw [hkey]
  have hA : R / M ^ 2 ≤ e / (3 * C29) := by
    have h1 : R / M ^ 2 ≤ ηQ * (10 ^ 4 / cS ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hR.le hinv (by positivity) (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [hηQ]
    field_simp
  have hB' : B / M * (ε + ε' + e2) ≤ 100 * B / cS * (ε + ε' + e2) :=
    mul_le_mul_of_nonneg_right hBM hs0
  have hD' : δ * ((M + B) ^ 2 / M ^ 2) ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ0.le
  have hinner : R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2) ≤
      e / (3 * C29) + δ * G + 100 * B / cS * (ε + ε' + e2) := by linarith
  calc C29 * len * (R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2))
      ≤ C29 * len * (e / (3 * C29) + δ * G + 100 * B / cS * (ε + ε' + e2)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (C29 * (100 * B / cS) * (ε + ε') + e) * len := by
        rw [hδ, hG, he2d]
        field_simp
        ring

/-- `r b ≤ t/2 + (t/2) r⁴ + b/(2t)` for `0 ≤ b ≤ r`, `t > 0` (AM-GM: `r ≤ (t/2) r² + 1/(2t)`, then `r³ ≤ 1 + r⁴`). -/
theorem pt_rb_le {r b t : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hbr : b ≤ r) (ht : 0 < t) :
    r * b ≤ t / 2 + t / 2 * r ^ 4 + 1 / (2 * t) * b := by
  have key : r ≤ t / 2 * r ^ 2 + 1 / (2 * t) := by
    have e : t / 2 * r ^ 2 + 1 / (2 * t) - r = (t * r - 1) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (t * r - 1) ^ 2 / (2 * t) := by positivity
    linarith
  have h3 : r ^ 3 ≤ 1 + r ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (r - 1)) (show (0 : ℝ) ≤ 3 * r ^ 2 + 2 * r + 1 by positivity)]
  have h4 : r ^ 2 * b ≤ r ^ 3 := by
    calc r ^ 2 * b ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hbr (sq_nonneg r)
      _ = r ^ 3 := by ring
  calc r * b ≤ (t / 2 * r ^ 2 + 1 / (2 * t)) * b := mul_le_mul_of_nonneg_right key hb
    _ = t / 2 * (r ^ 2 * b) + 1 / (2 * t) * b := by ring
    _ ≤ t / 2 * (1 + r ^ 4) + 1 / (2 * t) * b :=
        by have := mul_le_mul_of_nonneg_left (h4.trans h3) (show (0 : ℝ) ≤ t / 2 by positivity); linarith
    _ = t / 2 + t / 2 * r ^ 4 + 1 / (2 * t) * b := by ring

/-- `bad_S(n) ≤ rc_S(n)`: the bad divisors are among the divisors in `S`. -/
theorem badCount_le_rc (S : Finset ℕ) (n : ℕ) : badCount S n ≤ rc S n := by
  unfold badCount rc
  calc ∑ s ∈ S.filter (· ∣ n), ind (F n ≠ F (n / s))
      ≤ ∑ s ∈ S.filter (· ∣ n), (1 : ℝ) := sum_le_sum fun s _ => by
        unfold ind; split_ifs <;> norm_num
    _ = _ := by simp

/-- `E_W[rc·bad] ≤ t(1 + K/2) + E_W[bad]/(2t)` when `E_W[rc⁴] ≤ K`. -/
theorem E_rb_le (W : Win) (S : Finset ℕ) {t K : ℝ} (ht : 0 < t) (hlo : 1 ≤ W.lo)
    (hhi : W.lo ≤ W.hi) (hl : Real.log 2 ≤ W.len) (h4 : W.E (fun n => rc S n ^ 4) ≤ K) :
    W.E (fun n => rc S n * badCount S n) ≤ t * (1 + K / 2) + 1 / (2 * t) * W.E (badCount S) := by
  have hw : 0 ≤ W.len := le_trans (Real.log_nonneg one_le_two) hl
  have h1 : W.E (fun n => rc S n * badCount S n) ≤
      W.E (fun n => (t / 2 + t / 2 * rc S n ^ 4) + 1 / (2 * t) * badCount S n) :=
    W.E_mono hw fun n _ => pt_rb_le (rc_nonneg S n) (Finset.sum_nonneg fun s _ => ind_nonneg _)
      (badCount_le_rc S n) ht
  have h2 : W.E (fun n => (t / 2 + t / 2 * rc S n ^ 4) + 1 / (2 * t) * badCount S n) =
      W.E (fun _ => t / 2) + t / 2 * W.E (fun n => rc S n ^ 4) + 1 / (2 * t) * W.E (badCount S) := by
    simp only [Win.E_add, Win.E_const_mul]
  have hc : W.E (fun _ => t / 2) ≤ t := by
    have := E_const_le W (t / 2) (by positivity) hlo hhi hl
    linarith
  have h5 : t / 2 * W.E (fun n => rc S n ^ 4) ≤ t / 2 * K :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [h2] at h1
  linarith

/-- `E_W[(m - g)^4] ≤ 16 m⁴ + 8K` when `E_W[g⁴] ≤ K`, `log 2 ≤ len`. -/
theorem E_fourth_le (W : Win) (g : ℕ → ℝ) (m K : ℝ) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi)
    (hl : Real.log 2 ≤ W.len) (hK : W.E (fun n => g n ^ 4) ≤ K) :
    W.E (fun n => (m - g n) ^ 4) ≤ 16 * m ^ 4 + 8 * K := by
  have hw : 0 ≤ W.len := le_trans (Real.log_nonneg one_le_two) hl
  have hpt : ∀ n, (m - g n) ^ 4 ≤ (8 * m ^ 4) + 8 * g n ^ 4 := fun n => by
    nlinarith [sq_nonneg (m ^ 2 - g n ^ 2), sq_nonneg (m - g n), sq_nonneg (m ^ 2), sq_nonneg (g n ^ 2),
      sq_nonneg (m + g n), sq_nonneg (m * g n)]
  have h1 := W.E_mono hw fun n _ => hpt n
  have h2 : W.E (fun n => 8 * m ^ 4 + 8 * g n ^ 4) = 8 * W.E (fun _ => m ^ 4) + 8 * W.E (fun n => g n ^ 4) := by
    simp only [Win.E_add, Win.E_const_mul]
  have hc := E_const_le W (m ^ 4) (by positivity) hlo hhi hl
  rw [h2] at h1
  linarith

/-- The shifted fourth moment `E_W[rc(·+h)⁴]`, bounded by the window moment on `[lo, hi+h]`
(`n ↦ n+h` loses at most a factor `2` in `1/n` since `h ≤ lo`). -/
theorem E_shift4_le (W : Win) (S : Finset ℕ) {C : ℝ} (hC0 : 0 ≤ C) (h : ℕ)
    (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (hl : 1 ≤ W.len) (hhlo : (h : ℝ) ≤ W.lo)
    (hhhi : (h : ℝ) ≤ W.hi) (hcard : (S.card : ℝ) ^ 4 ≤ W.lo)
    (hL : ∀ V : Win, 1 ≤ V.lo → V.lo ≤ V.hi →
      V.sum (fun n => rc S n ^ 4) ≤ C * V.len + (S.card : ℝ) ^ 4 / V.lo) :
    W.E (fun n => rc S (n + h) ^ 4) ≤ 2 * (2 * C + 1) := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  set V : Win := ⟨W.lo, W.hi + h⟩ with hVdef
  have hVlo : V.lo = W.lo := rfl
  have hVhi : V.hi = W.hi + h := rfl
  -- the length grows by at most one
  have hVlen : V.len ≤ W.len + 1 := by
    have e1 : V.hi / V.lo = (V.hi / W.hi) * (W.hi / W.lo) := by
      rw [hVlo, hVhi]; field_simp
    have hA : Real.log (V.hi / V.lo) = Real.log (V.hi / W.hi) + Real.log (W.hi / W.lo) := by
      rw [e1, Real.log_mul (by rw [hVhi]; positivity) (by positivity)]
    have hB : Real.log (V.hi / W.hi) ≤ V.hi / W.hi - 1 :=
      Real.log_le_sub_one_of_pos (by rw [hVhi]; positivity)
    have hC2 : V.hi / W.hi ≤ 2 := by
      rw [div_le_iff₀ hhi0, hVhi]; linarith
    unfold Win.len
    linarith
  have hinj : Set.InjOn (fun n : ℕ => n + h) (W.pts : Set ℕ) := fun a _ b _ hab => by
    simpa using hab
  -- the sum over `W` is at most twice the sum over `V`
  have hsum : W.sum (fun n => rc S (n + h) ^ 4) ≤ 2 * V.sum (fun n => rc S n ^ 4) := by
    have step1 : ∀ n ∈ W.pts, rc S (n + h) ^ 4 / n ≤ 2 * (rc S (n + h) ^ 4 / ((n + h : ℕ) : ℝ)) := by
      intro n hn
      have hn' := Win.lo_lt_of_mem_pts hlo0.le hn
      have hnh : (h : ℝ) ≤ n := by linarith
      have hn0 : (0 : ℝ) < n := by linarith
      have hnh0 : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by push_cast; linarith
      rw [mul_div_assoc', div_le_div_iff₀ hn0 hnh0]
      push_cast
      nlinarith [mul_nonneg (pow_nonneg (rc_nonneg S (n + h)) 4) (sub_nonneg.2 hnh)]
    have hsub : W.pts.image (fun n => n + h) ⊆ V.pts := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hhi0.le).mp hn
      refine (Win.mem_pts (by rw [hVlo]; exact hlo0.le) (by rw [hVhi]; positivity)).mpr ⟨?_, ?_⟩
      · rw [hVlo]; push_cast; linarith
      · rw [hVhi]; push_cast; linarith
    have hnn : ∀ m ∈ V.pts, ∀ _ : m ∉ W.pts.image (fun n => n + h),
        0 ≤ rc S m ^ 4 / (m : ℝ) := fun m _ _ => div_nonneg (pow_nonneg (rc_nonneg S m) 4) (Nat.cast_nonneg m)
    calc W.sum (fun n => rc S (n + h) ^ 4)
        = ∑ n ∈ W.pts, rc S (n + h) ^ 4 / (n : ℝ) := rfl
      _ ≤ ∑ n ∈ W.pts, 2 * (rc S (n + h) ^ 4 / ((n + h : ℕ) : ℝ)) := sum_le_sum step1
      _ = 2 * ∑ m ∈ W.pts.image (fun n => n + h), rc S m ^ 4 / (m : ℝ) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ 2 * ∑ m ∈ V.pts, rc S m ^ 4 / (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) (by norm_num)
      _ = 2 * V.sum (fun n => rc S n ^ 4) := rfl
  have hV' := hL V (by rw [hVlo]; exact hlo) (by rw [hVlo, hVhi]; linarith)
  have hcard1 : (S.card : ℝ) ^ 4 / V.lo ≤ 1 := by
    rw [hVlo, div_le_one hlo0]; exact hcard
  have hlen0 : 0 < W.len := by linarith
  have hC1 : C * 1 ≤ C * W.len := mul_le_mul_of_nonneg_left hl hC0
  unfold Win.E
  rw [div_le_iff₀ hlen0]
  linarith [mul_le_mul_of_nonneg_left hVlen hC0]

/-- Lower-order pieces of Lemma 29(a): `(log lo)^N ≤ exp √(log lo)` for large `lo`. -/
theorem eventually_pow_le_exp_sqrt (N : ℕ) :
    ∀ᶠ lo : ℝ in atTop, Real.log lo ^ N ≤ Real.exp (Real.sqrt (Real.log lo)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((Nat.factorial (2 * N + 2) : ℕ) : ℝ)]
    with lo hx
  have hx0 : 0 ≤ Real.log lo := le_trans (Nat.cast_nonneg _) hx
  have hfac : (0 : ℝ) < ((Nat.factorial (2 * N + 2) : ℕ) : ℝ) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (Real.sqrt (Real.log lo)) (Real.sqrt_nonneg _) (2 * N + 2)
  have h2 : Real.sqrt (Real.log lo) ^ (2 * N + 2) = Real.log lo ^ (N + 1) := by
    rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, Real.sq_sqrt hx0]
  rw [h2] at h1
  have h3 : Real.log lo ^ N ≤ Real.log lo ^ (N + 1) / ((Nat.factorial (2 * N + 2) : ℕ) : ℝ) := by
    rw [le_div_iff₀ hfac, pow_succ]
    have hxN : 0 ≤ Real.log lo ^ N := pow_nonneg hx0 N
    nlinarith
  exact h3.trans h1

/-- Final algebra of Lemma 29(a): the error bracket is at most `e`. -/
theorem L29a_alg (C29 cS e m R s b len : ℝ) (hC29 : 0 < C29) (hc : 0 < cS) (he : 0 < e)
    (hm : cS ≤ m) (hm0 : 0 < m) (hlen : 0 ≤ len) (hR0 : 0 ≤ R) (hb0 : 0 ≤ b)
    (hR : R ≤ e * cS ^ 2 / (3 * C29)) (hb : b ≤ e * cS ^ 2 / (3 * C29))
    (hs : s ≤ e * m ^ 2 / (3 * C29)) :
    C29 * len / m ^ 2 * (R + s + b) ≤ e * len := by
  have hm2 : cS ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hc.le hm 2
  have hcS2 : 0 < cS ^ 2 := by positivity
  have hm2p : 0 < m ^ 2 := by positivity
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / m ^ 2 ≤ x / cS ^ 2 := fun x hx =>
    div_le_div_of_nonneg_left hx hcS2 hm2
  have hR' : R / m ^ 2 ≤ e / (3 * C29) :=
    (hdiv R hR0).trans ((div_le_div_of_nonneg_right hR hcS2.le).trans (le_of_eq (by field_simp)))
  have hb' : b / m ^ 2 ≤ e / (3 * C29) :=
    (hdiv b hb0).trans ((div_le_div_of_nonneg_right hb hcS2.le).trans (le_of_eq (by field_simp)))
  have hs' : s / m ^ 2 ≤ e / (3 * C29) :=
    (div_le_div_of_nonneg_right hs hm2p.le).trans (le_of_eq (by field_simp))
  have key : C29 * len / m ^ 2 * (R + s + b) = C29 * len * (R / m ^ 2 + s / m ^ 2 + b / m ^ 2) := by
    ring
  rw [key]
  have hsum : R / m ^ 2 + s / m ^ 2 + b / m ^ 2 ≤ 3 * (e / (3 * C29)) := by linarith
  calc C29 * len * (R / m ^ 2 + s / m ^ 2 + b / m ^ 2) ≤ C29 * len * (3 * (e / (3 * C29))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = e * len := by field_simp

end E424
