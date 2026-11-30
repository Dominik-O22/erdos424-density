import E424.S3.L8
import E424.Tools.T2
import E424.Tools.T10
import E424.S3.L9Aux

/-!
# Section 3 of v2: L9
-/

set_option linter.style.header false
open Finset

namespace E424

open L9Aux

/-- The set counted in Lemma 9. -/
noncomputable def rough9 (a b X : ℝ) (ρ : ℕ) : Finset ℕ :=
  open Classical in (AIoc (a * X) (b * X)).filter fun s =>
    s % 54 = ρ ∧ Rough (X ^ (1 / 100 : ℝ)) s

theorem mem_rough9 {a b X : ℝ} {ρ s : ℕ} (ha : 0 ≤ a * X) (hb : 0 ≤ b * X) :
    s ∈ rough9 a b X ρ ↔ (a * X < s ∧ (s : ℝ) ≤ b * X) ∧ s ∈ A ∧ s % 54 = ρ ∧
      Rough (X ^ (1 / 100 : ℝ)) s := by
  simp only [rough9, AIoc, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto


set_option maxHeartbeats 1000000 in
/-- **Lemma 9** (sieve).

Constants, in the order they are fixed:
* `κ, K` from `inputK`; `α, x0` from `L3_top`; `cB, CB, KT` from `T2_brun_hooley`; `CM` from `T10_mertens_prod`;
  `C8` from `L8`.
* `ε = CB · √(C8/(α κ)) · (1 - 2^(-3/4))⁻¹`, and `K0 ≥ max(KT, 7, CB^4)` with `ε (K0/2)^(-3/4) ≤ cB/2`.
* `P = ∏_{4 < p ≤ K0} p`; `k` from `L7 P`; `g = 6^k`; `a = min 1 (10 g α)`, `b = 84 g`,
  `c = 25 cB α κ log K0 / CM`.
* `X0` from `eventually_params`. For `X ≥ X0`: `t = X^(1/3)`, `z = X^(1/100)`, `n` a good exponent
  with `Q = q^n ∈ [t, t²]`, `Z = X/Q ∈ [t, t²]`, `𝒵 = A ∩ (αZ/2, Z]`, `𝒞 = C_Q`.
  Sieve over `𝒫 = ∏_{K0 < p ≤ z} p` with the Brun-Hooley weights `lm` of `T2`.

Main term `M · cB · V` with `M = |𝒵||𝒞| ≥ ακX/2` and `V ≥ log K0 / (CM log z)`. Remainder
`≤ M V ε (K0/2)^(-3/4)` by `dyadic_bound` on `L8`'s blocks. Survivors `s = S(Qz - c)` are in `rough9`
and the map is injective. -/
theorem L9 : ∃ a b c X0 : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ a < b ∧ 0 < c ∧ 1 < X0 ∧
    ∀ X ≥ X0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      c * X / Real.log X ≤ (rough9 a b X ρ).card := by
  classical
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := inputK
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3_top
  obtain ⟨cB, CB, KT, hcB, hCB1, hKT2, hT2⟩ := T2_brun_hooley
  obtain ⟨CM, hCM, hT10⟩ := T10_mertens_prod
  obtain ⟨C8, hC8, hL8⟩ := L8
  have hr1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  set ε : ℝ := CB * Real.sqrt (C8 / (α * κ)) * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ with hε
  have hεpos : 0 < ε :=
    mul_pos (mul_pos (by linarith) (Real.sqrt_pos.2 (div_pos hC8 (mul_pos hα hκ))))
      (inv_pos.2 (by linarith))
  obtain ⟨K0, hK0T, hK07, hK0C, hK0ε⟩ :=
    exists_K0 KT (t := cB / 2) (B := CB ^ 4) hεpos (by linarith)
  have hK0R : (7 : ℝ) ≤ K0 := by exact_mod_cast hK07
  -- the prime set of P, and its basic facts
  set P : ℕ := ∏ p ∈ primesIoc 4 (K0 : ℝ), p with hP
  have hmemP : ∀ p : ℕ, p ∈ primesIoc 4 (K0 : ℝ) ↔ 4 < p ∧ p ≤ K0 ∧ p.Prime := by
    intro p
    rw [BH.mem_primesIoc (by norm_num) (by positivity)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  have hPsq : Squarefree P := BH.squarefree_P (fun p hp => ((hmemP p).1 hp).2.2)
  have hPpos : 0 < P := Finset.prod_pos fun p hp => ((hmemP p).1 hp).2.2.pos
  have hcop6 : P.Coprime 6 := by
    rw [hP]
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨_, _, hpr⟩ := (hmemP p).1 hp
    refine (Nat.Prime.coprime_iff_not_dvd hpr).2 fun h => ?_
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | norm_num at hpr
  have h35 : 35 ∣ P := by
    have h5 : 5 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 5).2 ⟨by norm_num, by omega, by norm_num⟩
    have h7 : 7 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 7).2 ⟨by norm_num, hK07, by norm_num⟩
    have hsub : ({5, 7} : Finset ℕ) ⊆ primesIoc 4 (K0 : ℝ) := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have := Finset.prod_dvd_prod_of_subset ({5, 7} : Finset ℕ) (primesIoc 4 (K0 : ℝ)) id hsub
    rw [hP]
    norm_num [Finset.prod_pair] at this ⊢
    exact this
  -- primes dividing `6P` are at most `K0`, and primes `≤ K0` (other than 2, 3) divide `P`
  have hsmall : ∀ k : ℕ, k.Prime → k ∣ 6 * P → k ≤ K0 := by
    intro k hk hdiv
    rcases (Nat.Prime.dvd_mul hk).1 hdiv with h6 | hPk
    · have := Nat.le_of_dvd (by norm_num) h6
      omega
    · rw [hP] at hPk
      obtain ⟨q', hq', hkq⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 hPk
      have hk' : k = q' := (Nat.prime_dvd_prime_iff_eq hk ((hmemP q').1 hq').2.2).1 hkq
      rw [hk']
      exact ((hmemP q').1 hq').2.1
  have hdivP : ∀ k : ℕ, k.Prime → k ≤ K0 → k ∣ 6 * P := by
    intro k hk hkK
    by_cases h4 : k ≤ 4
    · have h6 : k ∣ 6 := by
        interval_cases k <;> first | decide | norm_num at hk
      exact Dvd.dvd.mul_right h6 P
    · have hkP : k ∣ P := by
        rw [hP]
        exact Finset.dvd_prod_of_mem (fun p => p) ((hmemP k).2 ⟨by omega, hkK, hk⟩)
      exact Dvd.dvd.mul_left hkP 6
  -- L7 gives the exponent `k` and the maps `o`
  obtain ⟨k, hk2, hk⟩ := L7 P hcop6 hPpos
  obtain ⟨X0, hX0⟩ := eventually_params (α := α) (x0 := x0)
    (Cq := ((Korsky424.q : ℝ)) ^ (K + 2)) (K0r := (K0 : ℝ)) (P := (P : ℝ))
  have hg1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine ⟨min 1 (10 * (6 : ℝ) ^ k * α), 84 * (6 : ℝ) ^ k,
    25 * cB * α * κ * Real.log K0 / CM, max X0 2, lt_min one_pos (mul_pos (mul_pos (by norm_num)
      (by linarith)) hα), min_le_left _ _, by linarith, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hcB) hα) hκ)
      (Real.log_pos (by linarith))) hCM
  · exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
  intro X hX ρ hρ
  obtain ⟨hX1, hz0, ht0, ht1, ht2, hQ0, hP8⟩ := hX0 X (le_of_max_le_left hX)
  obtain ⟨o, ho, hAk, hmod⟩ := hk ρ hρ
  have hXpos : 0 < X := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = X ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at ht0 ht1 ht2 hQ0
  rw [← hz] at hz0
  have htpos : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hXpos _
  have hzpos : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hXpos _
  have ht1' : 1 < t := by rw [ht]; exact Real.one_lt_rpow hX1 (by norm_num)
  have hX3 : t ^ 3 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hα0 : α ≠ 0 := hα.ne'
  -- `8 P z^24 ≤ α t`, from `8P/α ≤ X^(7/75)` and `t = z^24 X^(7/75)`
  have hz24P : 8 * (P : ℝ) * z ^ 24 ≤ α * t := by
    have e1 : t = z ^ 24 * X ^ (7 / 75 : ℝ) := by
      rw [ht, hz, ← Real.rpow_natCast (X ^ (1 / 100 : ℝ)) 24, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_add hXpos]
      norm_num
    calc 8 * (P : ℝ) * z ^ 24 = (8 * P / α) * (α * z ^ 24) := by field_simp
      _ ≤ X ^ (7 / 75 : ℝ) * (α * z ^ 24) :=
          mul_le_mul_of_nonneg_right hP8 (mul_nonneg hα.le (pow_nonneg hzpos.le 24))
      _ = α * t := by rw [e1]; ring
  -- the good exponent `n` and `Q = q^n ∈ [t, t²]`
  have hqN : 2 ≤ Korsky424.q := by norm_num [Korsky424.q]
  have hq2 : (2 : ℝ) ≤ Korsky424.q := by exact_mod_cast hqN
  have hlogq : 0 < Real.log (Korsky424.q : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈Real.log X / (3 * Real.log (Korsky424.q : ℝ))⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hdiv0 : 0 ≤ Real.log X / (3 * Real.log (Korsky424.q : ℝ)) :=
    div_nonneg hlogX (by linarith)
  have hMlo : Real.log X / (3 * Real.log (Korsky424.q : ℝ)) ≤ M := by
    have := Nat.le_ceil (Real.log X / (3 * Real.log (Korsky424.q : ℝ)))
    rw [hM]
    push_cast
    linarith
  have hMhi : (M : ℝ) ≤ Real.log X / (3 * Real.log (Korsky424.q : ℝ)) + 2 := by
    have := Nat.ceil_lt_add_one hdiv0
    rw [hM]
    push_cast
    linarith
  have hMpos : 0 < M := by rw [hM]; omega
  obtain ⟨n, hMn, hnK, 𝒞, hκQ, h𝒞⟩ := hK M hMpos
  have hnle : (n : ℝ) ≤ M + K := by exact_mod_cast hnK
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hnpos : 1 ≤ n := by omega
  have hkey : Real.log X / (3 * Real.log (Korsky424.q : ℝ)) * Real.log (Korsky424.q : ℝ) =
      Real.log X / 3 := by
    field_simp
  have hlogt : Real.log t = Real.log X / 3 := by
    rw [ht, Real.log_rpow hXpos]
    ring
  have hQN : 0 < Korsky424.q ^ n := pow_pos (by omega) n
  have hQpos : (0 : ℝ) < ((Korsky424.q ^ n : ℕ) : ℝ) := Nat.cast_pos.2 hQN
  have hQlo : t ≤ ((Korsky424.q ^ n : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff htpos hQpos, Nat.cast_pow, Real.log_pow, hlogt]
    have := mul_le_mul_of_nonneg_right (hMlo.trans hMn') hlogq.le
    rw [hkey] at this
    exact this
  have hQhi : ((Korsky424.q ^ n : ℕ) : ℝ) ≤ t ^ 2 := by
    have ht2pos : 0 < t ^ 2 := by positivity
    rw [← Real.log_le_log_iff hQpos ht2pos, Nat.cast_pow, Real.log_pow, Real.log_pow, hlogt]
    have hlq : ((K : ℝ) + 2) * Real.log (Korsky424.q : ℝ) =
        Real.log ((Korsky424.q : ℝ) ^ (K + 2)) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hle : Real.log ((Korsky424.q : ℝ) ^ (K + 2)) ≤ Real.log t :=
      Real.log_le_log (by positivity) hQ0
    have hn2 : (n : ℝ) * Real.log (Korsky424.q : ℝ) ≤ (M + K) * Real.log (Korsky424.q : ℝ) :=
      mul_le_mul_of_nonneg_right hnle hlogq.le
    have hM2 : (M : ℝ) * Real.log (Korsky424.q : ℝ) ≤
        Real.log X / 3 + 2 * Real.log (Korsky424.q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hMhi hlogq.le
      rw [add_mul, hkey] at this
      linarith
    push_cast
    linarith
  -- `Z = X / Q ∈ [t, t²]`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = X / ((Korsky424.q ^ n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQZ : ((Korsky424.q ^ n : ℕ) : ℝ) * Z = X := by
    rw [hZ]
    field_simp
  have hZt : t ≤ Z := by
    rw [hZ, le_div_iff₀ hQpos]
    calc t * ((Korsky424.q ^ n : ℕ) : ℝ) ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hQhi htpos.le
      _ = X := by rw [← hX3]; ring
  have hx0Z : x0 ≤ Z := ht0.trans hZt
  have hαt : 32 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht1
    linarith
  have h4α : 4 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht2
    linarith
  have hαZ : 32 ≤ α * Z := le_trans hαt (mul_le_mul_of_nonneg_left hZt hα.le)
  have hZ0 : 0 ≤ Z := by linarith
  -- the sieve set `𝒵 = A ∩ (αZ/2, Z]`, and `𝒞 = C_Q`
  obtain ⟨𝒵, h𝒵⟩ : ∃ 𝒵 : Finset ℕ, 𝒵 = AIoc (α * Z / 2) Z := ⟨_, rfl⟩
  have hcard𝒵 : α * Z / 2 ≤ (𝒵.card : ℝ) := by rw [h𝒵]; exact hL3 Z hx0Z
  have hmem𝒵 : ∀ w ∈ 𝒵, α * Z / 2 < w ∧ (w : ℝ) ≤ Z ∧ w ∈ A := by
    intro w hw
    rw [h𝒵] at hw
    have hu0 : 0 ≤ α * Z / 2 := div_nonneg (mul_nonneg hα.le hZ0) (by norm_num)
    simp only [AIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hu0,
      Nat.le_floor_iff hZ0] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hcond𝒵 : ∀ w ∈ 𝒵, 1 ≤ w ∧ (w : ℝ) ≤ Z := by
    intro w hw
    obtain ⟨h1, h2, _⟩ := hmem𝒵 w hw
    have h16 : (16 : ℝ) < w := by linarith
    have h16' : 16 < w := by exact_mod_cast h16
    exact ⟨by omega, h2⟩
  have hcond𝒞 : ∀ c ∈ 𝒞, 0 < c ∧ c < Korsky424.q ^ n := fun c hc => ⟨(h𝒞 c hc).1, (h𝒞 c hc).2.1⟩
  obtain ⟨w, hwN, hwS⟩ := hL8 P hPsq hcop6 h35 k o ho n hnpos α κ Z 𝒵 𝒞 hα hκ (by linarith)
    (fun w hw => hcond𝒵 w hw) hcard𝒵 hcond𝒞 hκQ
  -- the sieve data
  obtain ⟨S, hS⟩ : ∃ S : ℕ × ℕ → ℕ,
      S = fun p => sfun P k o (Korsky424.q ^ n * p.1 - p.2) := ⟨_, rfl⟩
  obtain ⟨pairs, hpairs⟩ : ∃ pr : Finset (ℕ × ℕ), pr = 𝒵 ×ˢ 𝒞 := ⟨_, rfl⟩
  obtain ⟨lm, lp, hz12, -, hsieve, hlow, -, hcon⟩ := hT2 K0 z hK0T hz0
  set Pc : ℕ := ∏ p ∈ primesIoc (K0 : ℝ) z, p with hPc
  set V : ℝ := ∏ p ∈ primesIoc (K0 : ℝ) z, (1 - 1 / (p : ℝ)) with hV
  have hzN : 0 ≤ z := hzpos.le
  have hK0N : (0 : ℝ) ≤ K0 := by positivity
  -- primes of `Pc` exceed `K0`
  have hbigp : ∀ p : ℕ, p.Prime → p ∣ Pc → K0 < p := by
    intro p hp hpd
    rw [hPc] at hpd
    obtain ⟨q', hq', hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpd
    obtain ⟨h1, _, h3⟩ := (BH.mem_primesIoc hK0N hzN).1 hq'
    have hpq' : p = q' := (Nat.prime_dvd_prime_iff_eq hp h3).1 hpq
    rw [hpq']
    exact_mod_cast h1
  have hKbig : ∀ e ∈ Pc.divisors, e ≠ 1 → K0 < e := by
    intro e he hne
    have he1 : 1 < e := by
      have := Nat.pos_of_mem_divisors he
      omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 he1
    have hpe := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact lt_of_lt_of_le (hbigp p hpe (hpd.trans (Nat.dvd_of_mem_divisors he)))
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors he) hpd)
  have hcopd : ∀ d ∈ Pc.divisors, d.Coprime (6 * P) := by
    intro d hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hp6
    have h1 : K0 < p := hbigp p hp (hpd.trans (Nat.dvd_of_mem_divisors hd))
    have h2 := hsmall p hp hp6
    omega
  -- the sieve identity (from L8) and the sieve inequality (from T2 (a))
  have hNd : ∀ d ∈ Pc.divisors, ((pairs.filter fun p => d ∣ S p).card : ℝ) =
      ((𝒵.card : ℝ) * 𝒞.card + ∑ e ∈ d.divisors.erase 1, w e) / d := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [hpairs, hS]
    exact hwN d hd1 (hcopd d hd)
  have hsv : ∑ d ∈ Pc.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    apply sieve_count pairs S Pc lm
    intro p _
    exact (hsieve (S p)).1
  have hexp := sieve_expand Pc lm w ((𝒵.card : ℝ) * 𝒞.card)
    (fun d => ((pairs.filter fun p => d ∣ S p).card : ℝ)) hNd
  have hMz0 : (0 : ℝ) ≤ (𝒵.card : ℝ) * 𝒞.card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hVnn : 0 ≤ V := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast ((BH.mem_primesIoc hK0N hzN).1 hp).2.2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  -- main term
  have hmain : ((𝒵.card : ℝ) * 𝒞.card) * (cB * V) ≤
      ((𝒵.card : ℝ) * 𝒞.card) * ∑ d ∈ Pc.divisors, lm d / d :=
    mul_le_mul_of_nonneg_left hlow hMz0
  -- remainder: each `e ∈ Pc.divisors` with `e ≠ 1` and `e ≤ z^12` is in `T`
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Pc.divisors.erase 1).filter fun e : ℕ => (e : ℝ) ≤ z ^ 12 :=
    ⟨_, rfl⟩
  have hIzero : ∀ e ∈ Pc.divisors, z ^ 12 < (e : ℝ) →
      ∑ d ∈ Pc.divisors with e ∣ d, lm d / d = 0 := by
    intro e _ hbig
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter] at hd
    have hed : e ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd.1) hd.2
    have hlt : z ^ 12 < (d : ℝ) := lt_of_lt_of_le hbig (by exact_mod_cast hed)
    rw [(hz12 d hlt).1, zero_div]
  have hTprop : ∀ e ∈ T, K0 < e ∧ (e : ℝ) ≤ z ^ 12 := by
    intro e he
    rw [hT, Finset.mem_filter, Finset.mem_erase] at he
    exact ⟨hKbig e he.1.2 he.1.1, he.2⟩
  -- dyadic blocks: each fibre of `T` lies in one `L8` block
  have hBfib : ∀ j : ℕ, (2 : ℝ) ^ j < z ^ 12 →
      ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e| ≤
        Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) := by
    intro j hj
    have hj' : ((2 ^ j : ℕ) : ℝ) < z ^ 12 := by push_cast; exact hj
    have hsq : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ z ^ 24 := by
      calc ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (z ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hj'.le 2
        _ = z ^ 24 := by ring
    have h4 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ α * t / 2 := by
      have h1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * (P : ℝ) ≤ 4 * z ^ 24 * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Nat.cast_nonneg P)
      linarith
    have hαt' : α * t ≤ t := mul_le_of_le_one_left htpos.le hα1
    have hE1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ ((Korsky424.q ^ n : ℕ) : ℝ) := by
      linarith
    have hE2 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ Z := by
      linarith
    have hsub : T.filter (fun e => Nat.log 2 (e - 1) = j) ⊆
        (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heT, hlog⟩ := he
      have hTe : e ∈ Pc.divisors.erase 1 := by
        rw [hT] at heT
        exact (Finset.mem_filter.1 heT).1
      have hedv : e ∈ Pc.divisors := Finset.mem_of_mem_erase hTe
      have hK := hKbig e hedv (Finset.ne_of_mem_erase hTe)
      have hle1 : 2 ^ j ≤ e - 1 := by
        have := Nat.pow_log_le_self 2 (show e - 1 ≠ 0 by omega)
        rw [hlog] at this
        exact this
      have hlt1 : e - 1 < 2 ^ (j + 1) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (e - 1)
        rw [hlog] at this
        exact this
      rw [pow_succ] at hlt1
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hcopd e hedv⟩
    calc ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e|
        ≤ ∑ e ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)), |w e| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) :=
          hwS (2 ^ j) Nat.one_le_two_pow hE1 hE2
  -- the remainder: `|∑_e w e · I e| ≤ CB V ∑_{e∈T} |w e| e^(-3/4)`, then `dyadic_bound`
  have hTdiv : ∀ e ∈ T, e ∈ Pc.divisors := by
    intro e he
    rw [hT] at he
    exact Finset.mem_of_mem_erase (Finset.mem_filter.1 he).1
  have hpowp : ∀ e ∈ T, (CB : ℝ) ^ e.primeFactors.card / e ≤ (e : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro e he
    have hedv := hTdiv e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors hedv).ne'
    have hpr : ∀ p ∈ e.primeFactors, CB ^ 4 ≤ (p : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have h1 := hbigp p hpp (hpd.trans (Nat.dvd_of_mem_divisors hedv))
      have h2 : (K0 : ℝ) < p := by exact_mod_cast h1
      linarith
    have h1 := pow_card_primeFactors_le (C := CB) (by linarith) he0 hpr
    have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
    rw [div_le_iff₀ hepos]
    calc (CB : ℝ) ^ e.primeFactors.card ≤ (e : ℝ) ^ (1 / 4 : ℝ) := h1
      _ = (e : ℝ) ^ (-(3 / 4 : ℝ)) * e := by
        rw [show (1 / 4 : ℝ) = -(3 / 4) + 1 by norm_num, Real.rpow_add hepos, Real.rpow_one]
  have hCBV : 0 ≤ CB * V := mul_nonneg (by linarith) hVnn
  have hdy := dyadic_bound (v := fun e => |w e|) (fun e => abs_nonneg _) (K0 := K0) (by omega)
    (Y := z ^ 12) (B := Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card))
    (mul_nonneg (Real.sqrt_nonneg _) hMz0) T hTprop hBfib
  have hRm : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      CB * V * (Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) *
        ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfilt : ∑ e ∈ Pc.divisors.erase 1, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| =
        ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| := by
      rw [hT]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro e he hne
      by_contra hp
      have hp' := not_le.1 hp
      apply hne
      rw [hIzero e (Finset.mem_of_mem_erase he) hp', mul_zero, abs_zero]
    rw [hfilt]
    calc ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
        ≤ ∑ e ∈ T, CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hedv := hTdiv e he
          have hI := hcon e hedv
          have hpw := hpowp e he
          rw [abs_mul]
          calc |w e| * |∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
              ≤ |w e| * (CB * V * ((CB : ℝ) ^ e.primeFactors.card / e)) := by
                refine mul_le_mul_of_nonneg_left (le_of_le_of_eq hI ?_) (abs_nonneg _)
                ring
            _ ≤ |w e| * (CB * V * (e : ℝ) ^ (-(3 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw hCBV) (abs_nonneg _)
            _ = CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = CB * V * ∑ e ∈ T, |w e| * (e : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ CB * V * (Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) *
          ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdy hCBV
  have hRm_final : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by
    calc _ ≤ _ := hRm
      _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (ε * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ))) := by
          rw [hε]
          ring
      _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) :=
          mul_le_mul_of_nonneg_left hK0ε (mul_nonneg hMz0 hVnn)
  -- the sieve lower bound
  beta_reduce at hexp
  have hGlow : ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    have h1 := hsv
    rw [hexp] at h1
    have h2 := (abs_le.1 hRm_final).1
    linarith
  -- V lower bound (Mertens), and the size of `𝒵 × 𝒞`
  have h2K : (2 : ℝ) ≤ K0 := by linarith
  have hVlow : Real.log K0 / (CM * Real.log z) ≤ V :=
    L9Aux.V_lower hCM h2K hz0 (hT10 K0 z h2K hz0).1
  have hlogz : Real.log z = Real.log X / 100 := by
    rw [hz, Real.log_rpow hXpos]
    ring
  have hCM0 : CM ≠ 0 := hCM.ne'
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hVlow' : 100 * Real.log K0 / (CM * Real.log X) ≤ V := by
    have e1 : Real.log K0 / (CM * (Real.log X / 100)) = 100 * Real.log K0 / (CM * Real.log X) := by
      field_simp
    rw [← e1, ← hlogz]
    exact hVlow
  have hMz_lo : α * κ * X / 2 ≤ (𝒵.card : ℝ) * 𝒞.card := by
    calc α * κ * X / 2 = (α * Z / 2) * (κ * ((Korsky424.q ^ n : ℕ) : ℝ)) := by
          rw [← hQZ]
          ring
      _ ≤ (𝒵.card : ℝ) * 𝒞.card :=
          mul_le_mul hcard𝒵 hκQ (mul_nonneg hκ.le hQpos.le) (Nat.cast_nonneg _)
  -- every pair in the sieve has its entries in range
  have hpf : ∀ p ∈ pairs, 16 < p.1 ∧ p.2 < Korsky424.q ^ n ∧ α * Z / 2 < (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ Z ∧ p.1 ∈ A ∧ p.2 ∈ 𝒞 := by
    intro p hp
    rw [hpairs, Finset.mem_product] at hp
    obtain ⟨hw1, hc1⟩ := hp
    obtain ⟨hlo, hhi, hA⟩ := hmem𝒵 p.1 hw1
    have h16 : (16 : ℝ) < p.1 := by linarith
    have h16' : 16 < p.1 := by exact_mod_cast h16
    exact ⟨h16', (h𝒞 p.2 hc1).2.1, hlo, hhi, hA, hc1⟩
  have hxpos : ∀ p ∈ pairs, 1 ≤ Korsky424.q ^ n * p.1 - p.2 ∧ 14 < Korsky424.q ^ n * p.1 - p.2 := by
    intro p hp
    obtain ⟨h16, hcQ, -⟩ := hpf p hp
    have hQ16 : Korsky424.q ^ n * 16 ≤ Korsky424.q ^ n * p.1 := Nat.mul_le_mul_left _ h16.le
    constructor <;> omega
  have hA6 : 0 < 10 * (6 : ℝ) ^ k * α := mul_pos (mul_pos (by norm_num) (by positivity)) hα
  have hpos6 : (0 : ℝ) < 6 ^ k := by positivity
  -- injection of the surviving pairs into `rough9`
  have hcardG : (pairs.filter fun p => (S p).Coprime Pc).card ≤
      (rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card := by
    apply Finset.card_le_card_of_injOn (fun p => S p)
    · rintro ⟨w1, c1⟩ hp
      obtain ⟨hp1, hcop⟩ := Finset.mem_filter.1 hp
      obtain ⟨h16, hcQ, hlo, hhi, hA1, hc1⟩ := hpf _ hp1
      have h16' : 16 < w1 := h16
      have hcQ' : c1 < Korsky424.q ^ n := hcQ
      have hlo' : α * Z / 2 < (w1 : ℝ) := hlo
      have hhi' : (w1 : ℝ) ≤ Z := hhi
      have hA1' : w1 ∈ A := hA1
      have hxp := hxpos _ hp1
      have hx1 : 1 ≤ Korsky424.q ^ n * w1 - c1 := hxp.1
      have hx14 : 14 < Korsky424.q ^ n * w1 - c1 := hxp.2
      have hsub1 : c1 ≤ Korsky424.q ^ n * w1 := by omega
      have hSp : S (w1, c1) = sfun P k o (Korsky424.q ^ n * w1 - c1) := by rw [hS]
      have hcopS : Nat.Coprime (sfun P k o (Korsky424.q ^ n * w1 - c1)) Pc := by
        rw [← hSp]
        exact hcop
      have hxA : Korsky424.q ^ n * w1 - c1 ∈ A := (h𝒞 c1 hc1).2.2 w1 hA1' (by omega)
      have hAk' := hAk _ hxA hx14
      have hmod' := hmod _ hx1
      -- real size bounds for `x = Q w1 - c1`
      have hQpos' : (0 : ℝ) < ((Korsky424.q ^ n : ℕ) : ℝ) := hQpos
      have hxR : ((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ) =
          ((Korsky424.q ^ n : ℕ) : ℝ) * (w1 : ℝ) - (c1 : ℝ) := by
        rw [Nat.cast_sub hsub1, Nat.cast_mul]
      have hc1R : (c1 : ℝ) + 1 ≤ ((Korsky424.q ^ n : ℕ) : ℝ) := by
        have : c1 + 1 ≤ Korsky424.q ^ n := hcQ'
        exact_mod_cast this
      have hQw : α * X / 2 ≤ ((Korsky424.q ^ n : ℕ) : ℝ) * (w1 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlo'.le hQpos'.le
        have h2 : ((Korsky424.q ^ n : ℕ) : ℝ) * (α * Z / 2) = α * X / 2 := by
          rw [← hQZ]
          ring
        linarith
      have h4X : 4 * t ^ 2 ≤ α * X := by
        calc 4 * t ^ 2 ≤ (α * t) * t ^ 2 := mul_le_mul_of_nonneg_right h4α (sq_nonneg t)
          _ = α * X := by rw [← hX3]; ring
      have hQle : ((Korsky424.q ^ n : ℕ) : ℝ) ≤ α * X / 4 := by linarith [hQhi]
      have hxm : α * X / 4 ≤ (((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1 := by
        rw [hxR]
        linarith
      -- the bounds `a X < s ≤ b X`
      have hupN := (sfun_bounds (P := P) ho hx1).2
      have hlowN := (sfun_bounds (P := P) ho hx1).1
      have hxX : (((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ)) ≤ X := by
        rw [hxR]
        have h1 : ((Korsky424.q ^ n : ℕ) : ℝ) * (w1 : ℝ) ≤ ((Korsky424.q ^ n : ℕ) : ℝ) * Z :=
          mul_le_mul_of_nonneg_left hhi' hQpos'.le
        rw [hQZ] at h1
        linarith
      have hupR : (sfun P k o (Korsky424.q ^ n * w1 - c1) : ℝ) < 84 * 6 ^ k * X := by
        have h1 : ((sfun P k o (Korsky424.q ^ n * w1 - c1) : ℕ) : ℝ) <
            ((84 * (6 ^ k * (Korsky424.q ^ n * w1 - c1)) : ℕ) : ℝ) := by exact_mod_cast hupN
        push_cast [Nat.cast_sub hx1] at h1
        have h2 : (6 : ℝ) ^ k * ((((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ))) ≤ 6 ^ k * X :=
          mul_le_mul_of_nonneg_left hxX hpos6.le
        linarith
      have hlowR : 84 * (6 : ℝ) ^ k * (α * X / 4) ≤ (sfun P k o (Korsky424.q ^ n * w1 - c1) : ℝ) := by
        have h1 : ((84 * (6 ^ k * (Korsky424.q ^ n * w1 - c1 - 1)) : ℕ) : ℝ) ≤
            ((sfun P k o (Korsky424.q ^ n * w1 - c1) : ℕ) : ℝ) := by exact_mod_cast hlowN
        have h2 : (((Korsky424.q ^ n * w1 - c1 - 1 : ℕ)) : ℝ) = (((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        push_cast [Nat.cast_sub (show 1 ≤ Korsky424.q ^ n * w1 - c1 by omega)] at h1
        have h3 : (6 : ℝ) ^ k * (α * X / 4) ≤ 6 ^ k * ((((Korsky424.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left hxm hpos6.le
        linarith
      have hmin : min 1 (10 * (6 : ℝ) ^ k * α) * X ≤ 10 * (6 : ℝ) ^ k * α * X :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hXpos.le
      have hpos' : 0 < (6 : ℝ) ^ k * α * X := mul_pos (mul_pos hpos6 hα) hXpos
      show S (w1, c1) ∈ rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ
      rw [hSp, mem_rough9 (mul_nonneg (le_min zero_le_one hA6.le) hXpos.le)
        (mul_nonneg (by positivity) hXpos.le), ← hz]
      refine ⟨⟨?_, by linarith⟩, hAk', hmod'.1, ?_⟩
      · linarith
      · intro q' hq' hdvd
        by_contra hle
        have hle' : (q' : ℝ) ≤ z := not_lt.1 hle
        by_cases hK : q' ≤ K0
        · have h6 : q' ∣ 6 * P := hdivP q' hq' hK
          have h84 : q' ∣ 84 * P := dvd_trans h6 ⟨14, by ring⟩
          have h1 : q' ∣ sfun P k o (Korsky424.q ^ n * w1 - c1) + 1 :=
            dvd_trans h84 hmod'.2
          have h2 : q' ∣ 1 := (Nat.dvd_add_right hdvd).1 h1
          have h3 := Nat.dvd_one.1 h2
          have h4 := hq'.one_lt
          omega
        · have hK' : K0 < q' := by omega
          have hqPc : q' ∣ Pc := by
            rw [hPc]
            exact Finset.dvd_prod_of_mem (fun p => p)
              ((BH.mem_primesIoc hK0N hzN).2 ⟨by exact_mod_cast hK', hle', hq'⟩)
          have hg : q' ∣ Nat.gcd (sfun P k o (Korsky424.q ^ n * w1 - c1)) Pc :=
            Nat.dvd_gcd hdvd hqPc
          rw [Nat.Coprime.gcd_eq_one hcopS] at hg
          have h3 := Nat.dvd_one.1 hg
          have h4 := hq'.one_lt
          omega
    · rintro ⟨w1, c1⟩ hp1 ⟨w2, c2⟩ hp2 heq
      have hp1' := (Finset.mem_filter.1 hp1).1
      have hp2' := (Finset.mem_filter.1 hp2).1
      have hca : c1 < Korsky424.q ^ n := (hpf _ hp1').2.1
      have hcb : c2 < Korsky424.q ^ n := (hpf _ hp2').2.1
      have hx1 : 1 ≤ Korsky424.q ^ n * w1 - c1 := (hxpos _ hp1').1
      have hx2 : 1 ≤ Korsky424.q ^ n * w2 - c2 := (hxpos _ hp2').1
      have heq' : S (w1, c1) = S (w2, c2) := heq
      rw [hS] at heq'
      have hxeq := sfun_injOn (P := P) ho (Set.mem_Ici.2 hx1) (Set.mem_Ici.2 hx2) heq'
      obtain ⟨hw, hc⟩ := qz_inj hca hcb hxeq hx1
      rw [hw, hc]
  -- assemble: main term ≥ ακX/2 · cB/2 · (100 log K0 / (CM log X))
  have hlX' : Real.log X ≠ 0 := hlogX.ne'
  have hfinal_eq : 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X =
      (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := by
    field_simp
    ring
  have hK0one : (1 : ℝ) ≤ K0 := by linarith
  have hYnn : 0 ≤ 100 * Real.log K0 / (CM * Real.log X) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hK0one)) (mul_nonneg hCM.le hlogX.le)
  calc 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X
      = (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := hfinal_eq
    _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * (cB / 2) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_right hMz_lo (by linarith)) hVlow' hYnn
          (mul_nonneg hMz0 (by linarith))
    _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by ring
    _ ≤ ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := hGlow
    _ ≤ ((rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card : ℝ) := by
        exact_mod_cast hcardG






end E424
