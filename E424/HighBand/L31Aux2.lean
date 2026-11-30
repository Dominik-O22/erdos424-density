module

public import E424.HighBand.L31Aux
public import E424.Tools.T5

@[expose] public section

/-!
# Lemma 31 auxiliaries, part 2

* `blocks_bound`: T5 applied block by block on `[N 16^j, N 16^{j+1})`, combined by Cauchy-Schwarz.
* `card_le_of_separated`: counting integers `k` with a point of `E` in `[k, k+1)` via two parity classes.
-/

set_option linter.style.header false
open Finset

namespace E424

/-- T5 over all of `[N, R]`: split into `≤ log(R/N) + 1` blocks `[N 16^j, N 16^{j+1})` and use
Cauchy-Schwarz over the blocks. The coefficients satisfy `‖a n‖ ≤ cmax / n` and have total mass `≤ 1`. -/
theorem blocks_bound : ∃ C > 0, ∀ (N R T : ℝ), 1 ≤ N → 1 ≤ T → T ≤ N → N ≤ R →
    ∀ (𝒩 : Finset ℕ) (a : ℕ → ℂ) (cmax : ℝ), 0 ≤ cmax → (∀ n ∈ 𝒩, N ≤ n ∧ (n : ℝ) ≤ R) →
    (∀ n ∈ 𝒩, ‖a n‖ ≤ cmax / n) → ∑ n ∈ 𝒩, ‖a n‖ ≤ 1 →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ T) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∑ t ∈ τ, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 ≤
      (Real.log (R / N) + 1) * (2 * C * Real.log (2 * R)) * cmax := by
  obtain ⟨C, hC, h5⟩ := T5_discrete_mean_value
  refine ⟨C, hC, fun N R T hN hT hTN hNR 𝒩 a cmax hc hrange ha hmass τ hτT hsep => ?_⟩
  have hN0 : 0 < N := by linarith
  have hl16 : (1 : ℝ) ≤ Real.log 16 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hl16' : 0 < Real.log 16 := by linarith
  -- block index
  set j : ℕ → ℕ := fun n => ⌊Real.log ((n : ℝ) / N) / Real.log 16⌋₊ with hj
  have hnpos : ∀ n ∈ 𝒩, 0 < (n : ℝ) := fun n hn => by linarith [(hrange n hn).1]
  have hy : ∀ n ∈ 𝒩, 0 ≤ Real.log ((n : ℝ) / N) / Real.log 16 := fun n hn => by
    apply div_nonneg _ hl16'.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hN0]; linarith [(hrange n hn).1]
  -- n lies in [N 16^j, N 16^(j+1))
  have hblock : ∀ n ∈ 𝒩, N * 16 ^ j n ≤ n ∧ (n : ℝ) ≤ 16 * (N * 16 ^ j n) := by
    intro n hn
    have h1 := Nat.floor_le (hy n hn)
    have h2 := Nat.lt_floor_add_one (Real.log ((n : ℝ) / N) / Real.log 16)
    have hnN : 0 < (n : ℝ) / N := div_pos (hnpos n hn) hN0
    rw [le_div_iff₀ hl16'] at h1
    rw [div_lt_iff₀ hl16'] at h2
    have e1 : ((16 : ℝ) ^ j n) ≤ (n : ℝ) / N := by
      rw [← Real.log_le_log_iff (by positivity) hnN, Real.log_pow]; exact h1
    have e2 : (n : ℝ) / N ≤ 16 ^ (j n + 1) := by
      rw [← Real.log_le_log_iff hnN (by positivity), Real.log_pow]; push_cast; exact h2.le
    constructor
    · rw [le_div_iff₀ hN0] at e1; linarith
    · rw [div_le_iff₀ hN0] at e2; rw [pow_succ] at e2; linarith
  have hjmem : ∀ n ∈ 𝒩, j n ∈ range (⌊Real.log (R / N)⌋₊ + 1) := by
    intro n hn
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 := Nat.floor_le (hy n hn)
    have h3 : Real.log ((n : ℝ) / N) ≤ Real.log (R / N) :=
      Real.log_le_log (div_pos (hnpos n hn) hN0) (div_le_div_of_nonneg_right (hrange n hn).2 hN0.le)
    have h4 : Real.log ((n : ℝ) / N) / Real.log 16 ≤ Real.log (R / N) :=
      (div_le_self (Real.log_nonneg (by rw [le_div_iff₀ hN0]; linarith [(hrange n hn).1])) hl16).trans h3
    exact (show (j n : ℝ) ≤ _ from h1).trans h4
  set blk : ℕ → Finset ℕ := fun i => 𝒩.filter fun n => j n = i with hblk
  have hsplit : ∀ t, ∑ n ∈ 𝒩, a n * nit n t = ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
      ∑ n ∈ blk i, a n * nit n t := fun t =>
    (Finset.sum_fiberwise_of_maps_to (g := j) hjmem _).symm
  have hlogR : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  -- per block bound
  have hper : ∀ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
      ∑ t ∈ τ, ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 ≤
        2 * C * Real.log (2 * R) * cmax * ∑ n ∈ blk i, ‖a n‖ := by
    intro i _
    rcases (blk i).eq_empty_or_nonempty with he | hne
    · simp [he]
    set M := N * 16 ^ i with hM
    have hM1 : N ≤ M := le_mul_of_one_le_right hN0.le (one_le_pow₀ (by norm_num))
    have hMn : ∀ n ∈ blk i, M ≤ n ∧ (n : ℝ) ≤ 16 * M := fun n hn => by
      obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
      have := hblock n hn1
      rw [hn2] at this
      exact this
    obtain ⟨n0, hn0⟩ := hne
    have hMR : M ≤ R := (hMn n0 hn0).1.trans (hrange n0 (mem_filter.1 hn0).1).2
    have hbound := h5 M T (by linarith) hT (blk i) a hMn τ hτT hsep
    have hlogM : Real.log (2 * M) ≤ Real.log (2 * R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsq : ∑ n ∈ blk i, ‖a n‖ ^ 2 ≤ cmax / M * ∑ n ∈ blk i, ‖a n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 := ha n (mem_filter.1 hn).1
      have h2 : cmax / n ≤ cmax / M := div_le_div_of_nonneg_left hc (by linarith) (hMn n hn).1
      calc ‖a n‖ ^ 2 = ‖a n‖ * ‖a n‖ := sq _
        _ ≤ cmax / M * ‖a n‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
        _ = _ := by ring
    have hMpos : 0 < M := by linarith
    calc _ ≤ C * (T + M) * Real.log (2 * M) * ∑ n ∈ blk i, ‖a n‖ ^ 2 := hbound
      _ ≤ C * (2 * M) * Real.log (2 * R) * (cmax / M * ∑ n ∈ blk i, ‖a n‖) := by
        have hlM : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
        gcongr
        linarith
      _ = _ := by field_simp
  have hcs : ∀ t, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 ≤
      ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 := by
    intro t
    rw [hsplit t]
    calc _ ≤ (∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hmassfib : ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ∑ n ∈ blk i, ‖a n‖ = ∑ n ∈ 𝒩, ‖a n‖ :=
    Finset.sum_fiberwise_of_maps_to (g := j) hjmem _
  have hJ : ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) ≤ Real.log (R / N) + 1 := by
    rw [card_range]; push_cast
    linarith [Nat.floor_le (Real.log_nonneg (show 1 ≤ R / N by rw [le_div_iff₀ hN0]; linarith))]
  have hK : 0 ≤ 2 * C * Real.log (2 * R) * cmax := by positivity
  calc _ ≤ ∑ t ∈ τ, ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 :=
        Finset.sum_le_sum fun t _ => hcs t
    _ = ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ∑ t ∈ τ, ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
          2 * C * Real.log (2 * R) * cmax * ∑ n ∈ blk i, ‖a n‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
    _ = ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        (2 * C * Real.log (2 * R) * cmax * ∑ n ∈ 𝒩, ‖a n‖) := by
        rw [← Finset.mul_sum, hmassfib]
    _ ≤ (Real.log (R / N) + 1) * (2 * C * Real.log (2 * R) * cmax * 1) := by
        have hlg : 0 ≤ Real.log (R / N) :=
          Real.log_nonneg (by rw [le_div_iff₀ hN0]; linarith)
        exact mul_le_mul hJ (mul_le_mul_of_nonneg_left hmass hK) (by positivity) (by linarith)
    _ = _ := by ring

/-- If every `1`-separated finite subset of `E ∩ [-N, N]` has at most `X` points, then a finite set `K` of
integers each of which is `⌊t⌋` for some `t ∈ E`, `|t| ≤ N` has at most `2 X` elements (split by parity,
so that the chosen points `t_k ∈ [k, k+1)` are separated). -/
theorem card_le_of_separated (E : Set ℝ) (N X : ℝ)
    (hX : ∀ τ : Finset ℝ, (∀ t ∈ τ, t ∈ E ∧ |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
      (τ.card : ℝ) ≤ X)
    (K : Finset ℤ) (hK : ∀ k ∈ K, ∃ t ∈ E, |t| ≤ N ∧ ⌊t⌋ = k) : (K.card : ℝ) ≤ 2 * X := by
  choose! tt htE htN htk using hK
  have hpar : ∀ (P : ℤ → Prop) [DecidablePred P], (∀ k ∈ K, ∀ k' ∈ K, P k → P k' → k ≠ k' → 2 ≤ |k - k'|) →
      ((K.filter P).card : ℝ) ≤ X := by
    intro P _ hP
    have hinj : Set.InjOn tt ↑(K.filter P) := by
      intro k hk k' hk' h
      have := htk k (mem_filter.1 hk).1
      have := htk k' (mem_filter.1 hk').1
      rw [← htk k (mem_filter.1 hk).1, ← htk k' (mem_filter.1 hk').1, h]
    have hc : ((K.filter P).image tt).card = (K.filter P).card := card_image_of_injOn hinj
    rw [← hc]
    refine hX _ (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      exact ⟨htE k (mem_filter.1 hk).1, htN k (mem_filter.1 hk).1⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      obtain ⟨k', hk', rfl⟩ := mem_image.1 ht'
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      have h2 := hP k (mem_filter.1 hk).1 k' (mem_filter.1 hk').1 (mem_filter.1 hk).2
        (mem_filter.1 hk').2 hkk
      have a1 := Int.floor_le (tt k)
      have a2 := Int.lt_floor_add_one (tt k)
      have b1 := Int.floor_le (tt k')
      have b2 := Int.lt_floor_add_one (tt k')
      rw [htk k (mem_filter.1 hk).1] at a1 a2
      rw [htk k' (mem_filter.1 hk').1] at b1 b2
      have h2' : (2 : ℝ) ≤ |((k : ℝ) - k')| := by exact_mod_cast h2
      rcases le_abs'.1 h2' with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hev := hpar Even (by
    intro k _ k' _ hk hk' hne
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have : a ≠ b := fun h => hne (by rw [h])
    rw [show a + a - (b + b) = 2 * (a - b) by ring, abs_mul]
    have : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 this)
    simp; omega)
  have hod := hpar (fun k => ¬ Even k) (by
    intro k _ k' _ hk hk' hne
    rw [Int.not_even_iff_odd] at hk hk'
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have : a ≠ b := fun h => hne (by rw [h])
    rw [show 2 * a + 1 - (2 * b + 1) = 2 * (a - b) by ring, abs_mul]
    have : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 this)
    simp; omega)
  have h' : (K.card : ℝ) = (K.filter Even).card + (K.filter fun k => ¬ Even k).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := K) (p := Even)).symm
  linarith

/-- `Ω` of a product of nonzero naturals is the sum of the `Ω`s. -/
theorem cardFactors_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ArithmeticFunction.cardFactors_mul (hf a (mem_insert_self _ _))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **Counting at one cell.** `Sv` a θ-family of elements in `[m, M]` of mass `≤ 1`, `ℓ + 1` with `N ≤ m^(ℓ+1)`.
A `1`-separated set `τ ⊂ [-N, N]` of points with `|P(t)| > δ` has `|τ| δ^{2(ℓ+1)}` at most the T5 bound for
`P^{ℓ+1}`, whose coefficients are `≤ ((200(ℓ+1)+1)^200)^ℓ / n`. -/
theorem cell_count : ∃ C > 0, ∀ (z : ℝ), 3 ≤ z → ∀ Sv : Finset ℕ, IsFam z Sv →
    ∑ s ∈ Sv, 1 / (s : ℝ) ≤ 1 → ∀ (ℓ : ℕ) (N m M : ℝ), 1 ≤ N → 1 ≤ m → m ≤ M →
    (∀ s ∈ Sv, m ≤ (s : ℝ) ∧ (s : ℝ) ≤ M) → N ≤ m ^ (ℓ + 1) → ∀ δ : ℝ, 0 < δ →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    (∀ t ∈ τ, δ < ‖∑ s ∈ Sv, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t‖) →
    (τ.card : ℝ) * δ ^ (2 * (ℓ + 1)) ≤
      (Real.log (M ^ (ℓ + 1) / N) + 1) * (2 * C * Real.log (2 * M ^ (ℓ + 1))) *
        (((200 * (ℓ + 1) + 1 : ℝ) ^ 200) ^ ℓ) := by
  obtain ⟨C, hC, hB⟩ := blocks_bound
  refine ⟨C, hC, fun z hz Sv hS hmass ℓ N m M hN hm hmM hrng hNm δ hδ τ hτN hsep hτδ => ?_⟩
  have hS0 : ∀ s ∈ Sv, s ≠ 0 := fun s hs h0 => by
    have := (hrng s hs).1
    rw [h0] at this
    simp at this
    linarith
  set 𝒩 := (Fintype.piFinset fun _ : Fin (ℓ + 1) => Sv).image (fun f => ∏ i, f i) with h𝒩
  set a : ℕ → ℂ := fun n => ((tupleCount Sv (ℓ + 1) n : ℕ) : ℂ) / (n : ℂ) with ha
  set cmax : ℝ := ((200 * (ℓ + 1) + 1 : ℝ) ^ 200) ^ ℓ with hcmax
  have hpow := fun t => pow_sum_nit Sv hS0 (ℓ + 1) t
  have hmem : ∀ n ∈ 𝒩, ∃ f ∈ Fintype.piFinset (fun _ : Fin (ℓ + 1) => Sv), ∏ i, f i = n := fun n hn =>
    mem_image.1 hn
  have hn0 : ∀ n ∈ 𝒩, n ≠ 0 := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := hmem n hn
    exact prod_ne_zero_iff.2 fun i _ => hS0 _ (Fintype.mem_piFinset.1 hf i)
  have hrange : ∀ n ∈ 𝒩, N ≤ n ∧ (n : ℝ) ≤ M ^ (ℓ + 1) := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := hmem n hn
    have hf' := fun i => hrng _ (Fintype.mem_piFinset.1 hf i)
    rw [Nat.cast_prod]
    constructor
    · calc N ≤ m ^ (ℓ + 1) := hNm
        _ = ∏ _i : Fin (ℓ + 1), m := by simp
        _ ≤ _ := prod_le_prod₀ (fun i _ => by linarith) fun i _ => (hf' i).1
    · calc _ ≤ ∏ _i : Fin (ℓ + 1), M :=
            prod_le_prod₀ (fun i _ => by have := (hf' i).1; positivity) fun i _ => (hf' i).2
        _ = _ := by simp
  have hcoef : ∀ n ∈ 𝒩, ‖a n‖ ≤ cmax / n := by
    intro n hn
    have hnn : (0 : ℝ) < n := by
      have := Nat.pos_of_ne_zero (hn0 n hn)
      exact_mod_cast this
    have hΩ : ArithmeticFunction.cardFactors n ≤ 200 * (ℓ + 1) := by
      obtain ⟨f, hf, rfl⟩ := hmem n hn
      rw [cardFactors_prod_eq _ _ fun i _ => hS0 _ (Fintype.mem_piFinset.1 hf i)]
      calc _ ≤ ∑ _i : Fin (ℓ + 1), 200 :=
            sum_le_sum fun i _ => cardFactors_le_of_isFam hz (hS _ (Fintype.mem_piFinset.1 hf i))
        _ = _ := by simp [mul_comm]
    have hc := tupleCount_le_isFam hz hS ℓ (hn0 n hn)
    have hc' : (tupleCount Sv (ℓ + 1) n : ℝ) ≤ cmax := by
      refine (Nat.cast_le.2 hc).trans ?_
      rw [hcmax]
      push_cast
      gcongr
      exact_mod_cast hΩ
    rw [ha]
    simp only [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hc' hnn.le
  have hmass' : ∑ n ∈ 𝒩, ‖a n‖ ≤ 1 := by
    have h0 := hpow 0
    have e : ∀ n, nit n 0 = 1 := fun n => by simp [nit]
    simp only [e, mul_one] at h0
    have h1 : ((∑ s ∈ Sv, 1 / (s : ℝ) : ℝ) ^ (ℓ + 1) : ℝ) =
        ∑ n ∈ 𝒩, (tupleCount Sv (ℓ + 1) n : ℝ) / (n : ℝ) := by
      apply Complex.ofReal_injective
      push_cast at h0 ⊢
      exact h0
    have h2 : ∑ n ∈ 𝒩, ‖a n‖ = ∑ n ∈ 𝒩, (tupleCount Sv (ℓ + 1) n : ℝ) / (n : ℝ) := by
      refine sum_congr rfl fun n _ => ?_
      rw [ha]
      simp only [norm_div, Complex.norm_natCast]
    rw [h2, ← h1]
    exact pow_le_one₀ (sum_nonneg fun s _ => by positivity) hmass
  have hcmax0 : 0 ≤ cmax := by positivity
  have hmain := hB N (M ^ (ℓ + 1)) N hN hN le_rfl
    (hNm.trans (pow_le_pow_left₀ (by linarith) hmM _)) 𝒩 a cmax hcmax0 hrange hcoef hmass' τ hτN hsep
  have hexp : ∀ t, (∑ n ∈ 𝒩, a n * nit n t) = (∑ s ∈ Sv, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ (ℓ + 1) := by
    intro t
    rw [hpow t]
  calc (τ.card : ℝ) * δ ^ (2 * (ℓ + 1)) = ∑ _t ∈ τ, δ ^ (2 * (ℓ + 1)) := by simp
    _ ≤ ∑ t ∈ τ, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 := by
        refine sum_le_sum fun t ht => ?_
        rw [hexp t, norm_pow, ← pow_mul, mul_comm (ℓ + 1) 2]
        exact pow_le_pow_left₀ hδ.le (hτδ t ht).le _
    _ ≤ _ := hmain

end E424
