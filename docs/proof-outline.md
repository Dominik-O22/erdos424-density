# Erdős 424: Hofstadter's set has natural density 2/3 (consolidated proof, v2)

> **Superseded by [proof.md](proof.md)**, a corrected proof written from the Lean. This outline is kept as the text the Lean was written from.

> Outline the Lean proof was written from. Section 2 takes its input from Korsky's construction; the Lean proof uses [input.md](input.md) instead.
>  Where the two differ, the Lean is authoritative. Known errors of this text, all repaired in Lean,
> are listed at the end (they include a false step in Lemma 35 and a missing factor in Lemma 36).



A = least set with 2, 3 ∈ A and ab − 1 ∈ A for distinct a, b ∈ A. T_a(x) = ax − 1.
U = {n ≥ 1 : n ≢ 1 mod 3}. B = U \ A. f = 1_B (so f = 0 off U). F(z) = f(3z) for z ≥ 1.

**Theorem.** |A ∩ [1,x]| / x → 2/3.

## 0. Conventions and order of constants

- A *window* is W = [N1, N2] ∩ ℕ with 2 ≤ N1 < N2. Λ_W = Σ_{n∈W} 1/n. E_W g = Λ_W^{-1} Σ_{n∈W} g(n)/n. μ_W(E) = E_W 1_E.
  For real c > 0, W/c = [N1/c, N2/c]. `edge(W)` denotes a quantity bounded by C·(log N1)^{-1/3}.
- p is prime. "z-rough": every prime factor > z. ω, Ω as usual.
- A *θ-family at z* is a finite set S of z-rough integers in (z, z^{C0}]. m_S = Σ_{s∈S} 1/s. r_S(n) = #{s ∈ S : s | n}.
- Order of quantifiers (each constant may depend on the earlier ones only):
  1. K (Korsky), κ = 1/(2(K+1)), α = κ/(17 q^{K+1}).
  2. K0 = K0(α, κ) (Lemma 9), then P = ∏_{5≤p≤K0} p, k = P·φ(P) + 2, g = 6^k.
  3. θ = 1/100, C0 = 2/θ = 200, B = C0, a = 20gα, b = 84g, c_S > 0 (Lemma 10), sieve constants C.
  4. ϖ = 1/1000, C2 = max(1000·C0, 4/ϖ), C3 = C0·C2 + 2, τ3 = 1/100.
  5. η ∈ (0, 1/1000] (window ratio).
  6. τ5 ∈ (0, 1/100] small in terms of η and the target; then ε > 0 small in terms of τ5; then N_ε; then N0 ≥ N_ε large.
- Inside sections 5-9, C denotes constants depending only on items 1-4.

## 1. Tools (standard; to be proved or imported once, statements self-contained)

**T1 (large sieve).** Let γ_1..γ_R ∈ ℝ with ‖γ_i − γ_j‖ ≥ δ for i ≠ j, and (a_n) supported on an interval of N integers.
Then Σ_r |Σ_n a_n e(nγ_r)|² ≤ (πN + δ^{-1}) Σ |a_n|².

**T2 (Brun-Hooley, dimension 1).** There are absolute c_BH > 0, C_BH, K_BH such that for K_BH ≤ K0 ≤ z, 𝒫 = ∏_{K0<p≤z} p,
V = ∏_{K0<p≤z}(1 − 1/p), there are reals λ^-_d, λ^+_d (d | 𝒫), zero for d > z^{12}, with
(a) Σ_{d|(n,𝒫)} λ^-_d ≤ 1[(n,𝒫)=1] ≤ Σ_{d|(n,𝒫)} λ^+_d for all n;
(b) Σ λ^-_d/d ≥ c_BH V and Σ λ^+_d/d ≤ C_BH V;
(c) |Σ_{d : e|d} λ^±_d/d| ≤ C_BH V C_BH^{ω(e)}/e for every e | 𝒫.
Proof sketch. Layers (z_{l+1}, z_l], z_l = z^{2^{1-l}}, down to K0; ψ_l^+ (resp. ψ_l^-) = Σ_{d | (n,𝒫_l), ω(d) ≤ 2l (resp. 2l+1)} μ(d).
Upper: ∏ψ_l^+. Lower: ∏ψ_l^+ − Σ_l (ψ_l^+ − ψ_l^-)∏_{l'≠l}ψ_{l'}^+. Coefficient sums factor over layers; a layer with e_l = 1 gives
V_l(1 + O(L_l^{2l+1}/(2l+1)!)), L_l = Σ_{p in layer} 1/p = log 2 + O(1/log z_l) (Mertens); a layer with e_l > 1 gives at most e^{L_l}/e_l.
Σ_l (2l+2) 2^{1-l} = 12 gives the level.

**T3 (upper sieve in intervals).** For 2 ≤ z ≤ y and real x ≥ 0: #{x < n ≤ x+y : n is z-rough} ≤ C y/log z.
(From T2(a),(b) with K0 = K_BH, sifting to z^{1/12}; the primes ≤ K_BH are ignored.)

**T4 (mean value).** If a_n is supported on [N, 16N]: ∫_{-T}^{T} |Σ a_n n^{-it}|² dt ≤ C (T + N) Σ |a_n|².

**T5 (discrete mean value).** Same a_n; t_1..t_R ∈ [−T, T] with |t_i − t_j| ≥ 1: Σ_r |Σ a_n n^{-it_r}|² ≤ C (T + N) log(2N) Σ|a_n|².
(From T4 and |D(t_r)|² ≤ ∫_{|t−t_r|≤1/2} (|D|² + |D D'|).)

**T6 (Gallagher).** ∫_{-T}^{T} |Σ a_n n^{-it}|² dt ≤ C T² ∫_0^∞ |Σ_{y<n≤e^{1/T}y} a_n|² dy/y, for finitely supported a_n, T ≥ 1.

**T7 (second derivative test, sums).** f ∈ C²[a,b] real, 0 < λ ≤ |f''| ≤ hλ, G of bounded variation:
|Σ_{a<n≤b} G(n) e(f(n))| ≤ C h (sup|G| + Var G)((b−a) λ^{1/2} + λ^{-1/2}).

**T8 (second derivative test, integrals).** φ ∈ C²[a,b] real, |φ''| ≥ λ > 0: |∫_a^b G e^{iφ}| ≤ 8 (sup|G| + Var G) λ^{-1/2}.

**T9 (Euler-Maclaurin, order 2).** h ∈ C²(ℝ) with compact support: |Σ_{n∈ℤ} h(n) − ∫h| ≤ (1/12) ∫|h''|.

**T10 (Mertens).** ∏_{u<p≤v}(1 − 1/p)^{-1} ≤ C log v/log u for 2 ≤ u ≤ v; Σ_{u<p≤u²} 1/p = log 2 + O(1/log u).

**T11 (Plancherel on ℝ)** and the triangle kernel ψ(x) = (1−|x|)_+, ψ̂(t) = (sin(t/2)/(t/2))², ψ_Q(x) = Qψ(Qx):
0 ≤ 1 − ψ̂(t/Q) ≤ min(1, |t|/Q), ∫|ψ_Q'| = 2Q.

## 2. Korsky's input in the Lean form

q = 2^31·3^26·5^11·7. A *word* is a finite composition T_w of T_2, T_3, T_5, T_9, T_14.

**Lemma 1.** Every nonempty word is x ↦ Q_w x − c_w with integers 0 < c_w < Q_w. (Induction.)

**Lemma 2.** If x ∈ A and x > 14 then T_w(x) ∈ A for every word. (2,3,5,9,14 ∈ A; the running value exceeds 14, so inputs are distinct.)

**Input K (Alexeev-Codex formalisation of Korsky).** count(n) = #{c : some word has Q_w = q^n, c_w = c}.
There is K ≥ 1 such that for every M > 0 there is 0 ≤ j ≤ K with q^{M+j} < 2(K+1)·count(M+j).
Call n *good* if count(n) ≥ κ q^n; so every K+1 consecutive exponents contain a good one. For good n put Q = q^n and
C_Q = the set of offsets, C_Q ⊂ (0, Q), |C_Q| ≥ κQ. Only this is used (no arithmetic progression of exponents).

**Lemma 3 (α).** |A ∩ [1,x]| ≥ αx for x ≥ x0. Consequently |A ∩ (αx/2, x]| ≥ αx/2, and
Σ_{n ∈ A, u<n≤v} 1/n ≥ α log(v/u) − 1 for x0 ≤ u < v.
Proof. Take good n with x/(17q^{K+1}) < q^n ≤ x/17. The values Qx' − c at x' = 17 (17 ∈ A, 17 > 14) are ≥ κQ distinct elements of A below 17Q ≤ x.
Partial summation for the last claim. ∎

**Lemma 4.** A ⊂ U. If s ∈ A, y ∈ U, y ≠ s then f(sy − 1) ≤ f(y) whenever sy − 1 ∈ U; for s ≡ 2 mod 3: y ∈ U ⇔ sy − 1 ∈ U;
for 3 | s: sy − 1 ∈ U always. 84 ∈ A (5 = 2·3−1, 9 = 2·5−1, 17 = 2·9−1, 84 = 5·17−1).

## 3. Rough elements of A (Prop 1)

**Lemma 5 (words in 6x−3, 6x−4).** U1 = T_2T_3: x ↦ 6x − 3, V1 = T_3T_2: x ↦ 6x − 4. A word of length k in U1, V1 with letters
ℓ_0 (outermost), ..., ℓ_{k-1} is x ↦ 6^k x − Σ_i c_i 6^i, c_i = 3 for U1, 4 for V1. With (ℓ_0, ℓ_1) = (U1, V1) the value is ≡ 0 mod 9, with (V1, V1) it is ≡ 8 mod 9.

**Lemma 6 (covering mod P).** P odd, coprime to 3, k = Pφ(P) + 2. For each pair of outer letters as in Lemma 5 and each residue i mod P there is a word
w_i of length k with those outer letters and T_{w_i}(x) ≡ 0 mod P for all x ≡ i mod P. All w_i have slope g = 6^k and offsets o_i ∈ [0, g).
Proof. Positions 2 + jφ(P), 0 ≤ j < P, have 6^{position} ≡ 36 mod P, a unit; choosing V1 at t of them and U1 elsewhere shifts the offset by 36t. ∎

**Lemma 7 (the elements).** Fix ρ ∈ {53, 23} (outer letters U1V1, resp. V1V1). For x ∈ A, x > 14, i = x mod P: s(x) = 84·T_{w_i}(x) − 1 ∈ A,
s(x) ≡ −1 mod 84P, s(x) ≡ ρ mod 54, x ↦ s(x) is injective, 84(gx − g) − 1 < s(x) < 84gx.
For d coprime to 6P: d | s(x) ⇔ x ≡ h_i mod d, where h_i is the residue of the rational (84o_i + 1)/(84g).
(30v − 1 mod 54 for v ≡ 0, 8 mod 9 is 53, 23: checked by computer.)

**Lemma 8 (bilinear large sieve).** Let Q = q^n with n good, Z ≥ x0 real, 𝒵 = A ∩ (αZ/2, Z], 𝒞 = C_Q, x = Qz − c (injective in (z,c), x ∈ A, x > 14).
For d coprime to 6P let N_d = #{(z,c) : d | s(Qz − c)}. Then N_d = |𝒵||𝒞|/d + r_d with
r_d = d^{-1} Σ_{e | d, e > 1} Σ*_{ξ mod e} W(ξ/e), where W(γ0) = Σ_{a mod P} φ̂_{γ0}(a) Ẑ(Q(γ0 + a/P)) Ĉ(−(γ0 + a/P)), |φ̂| ≤ 1,
and for every E with 4E²P ≤ min(Q, αZ/2):
  Σ_{E<e≤2E, (e,6P)=1} Σ*_{ξ mod e} |W(ξ/e)| ≤ (280/(ακ))^{1/2} |𝒵||𝒞|.
Proof. Detect x ≡ h_{x mod P} mod d by additive characters mod d; expand the function i ↦ e(−ξh_i/d) on ℤ/P in characters (coefficients bounded by 1;
it depends on ξ/d only through the reduced fraction since h_i is a fixed rational). The term ξ = 0 gives |𝒵||𝒞|/d. Bound |W| ≤ Σ_a |Ẑ||Ĉ|, Cauchy-Schwarz over (e,ξ,a).
The points γ = ξ/e + a/P are distinct with spacing ≥ 1/(4E²P): T1 gives Σ|Ĉ(γ)|² ≤ (πQ + 4E²P)|𝒞|.
Since 35 | Q and P is squarefree, Qa/P ≡ (Q/35)a/(P/35) and Q/35 is a unit mod e·P/35: the points Qγ are the points ξ'/e + a'/(P/35), each taken 35 times.
T1 gives Σ|Ẑ(Qγ)|² ≤ 35(πZ + 4E²P)|𝒵|. Use |𝒵| ≥ αZ/2, |𝒞| ≥ κQ. ∎

**Lemma 9 (sieve).** There are K0 = K0(α,κ) and c > 0 such that for every real X ≥ X0 and ρ ∈ {53,23}:
#{s ∈ A ∩ [aX, bX] : s ≡ ρ mod 54, s is X^θ-rough} ≥ c X/log X.
Proof. Exponents n with X^{1/3} ≤ q^n ≤ X^{2/3} contain a good one; Q = q^n, Z = X/Q ∈ [X^{1/3}, X^{2/3}]. Elements s(Qz − c) lie in [aX, bX], are coprime to all p ≤ K0.
Apply T2 with z = X^θ: Σ_d λ^-_d N_d ≥ c_BH V|𝒵||𝒞| − |Σ_{e>1} (Σ_{d: e|d} λ^-_d/d) Σ*_ξ W(ξ/e)|. Every e > 1 is K0-rough, so e > K0 and C_BH^{ω(e)} ≤ e^{1/4} once K0 ≥ C_BH^4.
Dyadic decomposition in e ≤ X^{12θ} ≤ X^{1/7} (Lemma 8 applies) bounds the remainder by C V K0^{-1/2}(ακ)^{-1/2}|𝒵||𝒞|. Choose K0. V ≥ c log K0/(θ log X), |𝒵||𝒞| ≥ ακX/2. ∎

**Lemma 10 (macroscopic family, "S2").** For τ ∈ (0,1], ρ, and Y ≥ Y0(τ) there is S ⊂ A ∩ [Y, Y^{1+τ}], all s ≡ ρ mod 54 and Y^θ-rough, with m_S ≥ c_S τ.
S is a θ-family at Y^θ. Proof: Lemma 9 at X_i = (Y/a)(b/a)^i, 0 ≤ i < τ log Y/log(b/a) − 1; the ranges [aX_i, bX_i] are disjoint. ∎

**Lemma 11 (block, "S1").** For z ≥ z0 and ρ there is a θ-family S ⊂ A at z, s ≡ ρ mod 54, s ∈ [z^{1/θ}, z^{2/θ}], m_S ≥ c_S. (Lemma 10, Y = z^{1/θ}, τ = 1.)

**Lemma 12 (sums over a θ-family).** For any θ-family S at z ≥ z0 and k ≤ 4:
(a) every s has Ω(s) < C0; (b) Σ_{s_1..s_k ∈ S} 1/lcm(s_1..s_k) ≤ C; in particular m_S ≤ C and Σ_{s,s'} gcd(s,s')/(ss') ≤ C;
(c) Σ_{s ∈ S, x<s≤x(1+λ)} 1/s ≤ Cλ/log z whenever xλ ≥ z.
Proof. (b): group by L = lcm, a z-rough number ≤ z^{4C0} with Ω(L) < 4C0; at most 2^{16 C0} tuples per L; Σ_L 1/L ≤ ∏_{z<p≤z^{4C0}}(1−1/p)^{-1} ≤ C (T10). (c): T3. ∎

## 4. Divisor statistics on windows

In this section W is any window with Λ_W ≥ 1 and S is a θ-family at z (or a union of θ-families at z_1 < z_1^{C0} ≤ z_2 < ... , "blocks"). All s are coprime to 54.

**Lemma 13 (divisibility).** For d ≤ N1, |h| ≤ N1, a mod 54, (d,54) = 1: |E_W 1[d | n+h, n ≡ a mod 54] − 1/(54d)| ≤ 2/(N1 Λ_W) ≤ 2/N1.

**Lemma 14 (moments).** If z^{4C0} ≤ N1^{1/2} then E_W[1_{n≡a} r_S^k] ≤ C for k ≤ 4. (Lemma 13, Lemma 12(b).)
If instead z ≥ N2^{θ'} for some θ' > 0 then r_S(n) ≤ 2^{1/θ'} =: B' for all n ≤ N2.

**Lemma 15 (smoothed Turán-Kubilius).** Let all s ∈ S satisfy s ≤ N1^{0.49}, H ≥ 1, and 𝓗 = {h_0 + ih_1 : 1 ≤ i ≤ H} with h_1 ∈ {1, 54}, |h_0| + Hh_1 ≤ N1^{0.01}. Then
E_W[ 1_{n≡a} |H^{-1} Σ_{h∈𝓗} r_S(n+h) − m_S|² ] ≤ C/H + N1^{-0.01}.
For a union of J blocks with z_J^{C0} ≤ N1^{0.24}, R = Σ_j r_{S_j}, M = Σ_j m_{S_j}: the bound is CJ/H + N1^{-0.01}.
Proof. Expand. For g = gcd(s,s'): the pairs (h,h') ∈ 𝓗² with g | h − h' number H²/g + O(H) (g coprime to h_1), each has probability g/(ss') (Lemma 13).
Variance ≤ C H^{-1} Σ gcd(s,s')/(ss') + |S|²·4/N1. Different blocks are coprime: covariance 0 up to 2/N1. ∎

**Lemma 16 (fourth moment over blocks).** J blocks, z_J^{4C0} ≤ N1^{1/2}. Then E_W[1_{n≡a} (R − M)^4] ≤ C J². Hence
μ_W(R < M/2) ≤ CJ²/M^4 and E_W[R·1_{R>2M}] ≤ CJ²/M³.
Proof. Expand in products of centred indicators 1_{s|n} − 1/s. By Lemma 13 the expectation equals the model value (where 𝔼∏1_{s_i|n} = 1/lcm) up to 32/N1.
The model is multiplicative across blocks, so a term vanishes unless every block occurring occurs at least twice; patterns (4) and (2,2) give ≤ CJ + CJ² by Lemma 12(b). ∎

**Lemma 17 (window stability).** For a set E and integer 1 ≤ c ≤ N1^{0.01}: μ_W{n : cn ∈ E} ≤ c·μ_W(E) + 4c log(2c)/Λ_W, and μ_{W/c}(E) ≤ μ_W(E) + 4 log(2c)/Λ_W;
|μ_W(E + h) − μ_W(E)| ≤ 4|h|/(N1Λ_W). The same with a family: E_W[Σ_{s|n} 1_E(n/s)] ≤ m_S μ_W(E) + 4 m_S log(2 max S)/Λ_W.

## 5. Rigidity on a window (draft Steps 2-4 with the bootstrap)

Fix η and a window W with N1 ≥ X0(η), η log N1 ≤ log(N2/N1) ≤ 8η log N1. Blocks: z_1 = exp((log log N1)^3), z_{j+1} = z_j^{C0},
1 ≤ j ≤ J, J maximal with z_J^{C0} ≤ exp((log N1)^{1/2}); so J ≥ c log log N1. For ρ ∈ {53,23}, S_j^ρ from Lemma 11, R^ρ = Σ_j r_{S_j^ρ}, M^ρ ∈ [c_S J, CJ].
All dilations by s ≤ exp((log N1)^{1/2}) cost ≤ edge(W).

Definitions (ρ fixed, then maximise over ρ and over a mod 54):
- For a ≢ 2 mod 3: δ_a = M^{-1} E_W[1_{n≡a} Σ_{s|n, s∈S^ρ} (f(n/s) − f(n−1))]. Every summand is ≥ 0 (Lemma 4: n/s ∈ U ⇔ n−1 ∈ U, and n/s ≠ s).
  For a ≡ 2 mod 3 put δ_a = 0 (then n−1 ∉ U and n/s ∉ U, both f-values vanish). δ = Σ_a δ_a. A pair (s, n) with s | n and f(n/s) ≠ f(n−1) is a *defect pair*.
- Δ_a = M^{-1} E_W[1_{n≡a} f(n−1)(M − R(n))], Δ = max_{ρ,a} |Δ_a|.
- b(r) = E_W[f·1_{n≡r mod 54}]. δ' = Δ + J^{-2} + edge(W).
- Sets (independent of W): E_s = {y ∈ U : f(y) ≠ f(sy−1)} for s = 2, 3, 9. G1 = {w ∈ U : F(w) ≠ f(w)}. G3 = {z : F(3z) ≠ F(z)}. G2 = {z : F(2z) ≠ F(z)}.
- D_W(h) = μ_W{n : F(n+h) ≠ F(n)}.

**Lemma 18 (class identity).** For a ≢ 2 mod 3 and r = ρ^{-1}a: b(r) − b(ρr − 1) = δ_{a} − Δ_{a} + edge. Hence δ ≤ 54Δ + edge and
|b(r) − b(ρr−1)| ≤ 55Δ + edge for every r ∈ U mod 54.
Proof. E_W[1_{n≡a} Σ_{s|n} f(n/s)] = Σ_s s^{-1} E_{W/s}[f 1_{y≡r}] = M b(r) + M·edge (Lemma 17). E_W[1_{n≡a} f(n−1) R(n)] = M b(a−1) − MΔ_a.
Summing over a: the b-terms cancel because r ↦ ρr − 1 permutes U mod 54. ∎

**Lemma 19 (orbits; computer-checked).** The maps r ↦ 53r − 1, r ↦ 23r − 1 on the 36 classes of U mod 54 have exactly two orbits, {r ≡ 0, 5 mod 6} and {r ≡ 2, 3 mod 6}.
T_2(U), T_3(U), T_9(U) are unions of 18, 12, 4 classes mod 54, containing 9, 6, 2 classes of each orbit.

**Lemma 20 (I_2, I_3, I_9).** μ_W(E_s) ≤ Cδ' for s = 2, 3, 9.
Proof. By Lemmas 18, 19, |b(r) − b(r')| ≤ 36·55Δ + edge on each orbit. Σ_{y∈W∩U} f(sy−1)/y = s Σ_{n ∈ T_s(U) ∩ (sW−1)} f(n)/(n+1) = sΛ(Σ_{classes of T_s(U)} b(r) + edge) = Λ(β_W ± CΔ + edge).
And f(sy−1) ≤ f(y) pointwise (y ≠ s). ∎

**Lemma 21 (F = f, F(3z) = F(z), F(2z) = F(z)).** μ_W(G1), μ_W(G3), μ_W(G2) ≤ Cδ'.
Proof. w ∈ U: f(3w) = f(9w−1) unless 3w ∈ E_3; f(9w−1) = f(w) unless w ∈ E_9. F(3z) = f(9z) = f(3·3z), so z ∈ G3 ⇒ 3z ∈ G1.
f(18z−1) = f(9z) unless 9z ∈ E_2, = F(3z); f(18z−1) = f(6z) = F(2z) unless 6z ∈ E_3. Lemma 17. ∎

**Lemma 22 (F(sz) = F(z) on R-average).** M^{-1} E_W[Σ_{s|n, s∈S^ρ} 1(F(n) ≠ F(n/s))] ≤ Cδ'.
Proof. For n = sz: F(sz) = f(3sz) = f(9sz−1) unless 3n ∈ E_3; f(9sz−1) = f(9z) unless (s, 9n) is a defect pair (f(9n/s) ≠ f(9n−1)); f(9z) = F(3z) = F(z) unless z ∈ G3.
First: E_W[R 1_{3n∈E_3}] ≤ 2M μ_W{3n ∈ E_3} + E_W[R 1_{R>2M}] ≤ CMδ' + C/J (Lemmas 16, 17, 20). Second: ≤ 9·M δ_{9W} and δ_{9W} ≤ δ_W + edge (positivity, boundary layer of R-mass ≤ CM).
Third: Lemma 17 with Lemma 21. ∎

**Lemma 23 (D(1)).** D_W(1) ≤ Cδ'.
Proof. n ≡ 0, 1 mod 3: F(n−1) = f(n−1) = f(n/s) = F(n/s) = F(n) for some s | n, s ∈ S^{53}, unless n−1 ∈ G1, or R(n) < M/2 (measure ≤ C/J², Lemma 16), or R(n) ≥ M/2 and every s | n
is bad (defect pair, or n/s ∈ G1, or F(n) ≠ F(n/s)); the last has measure ≤ (2/M)·E_W[#bad s | n] ≤ C(δ + μ(G1) + δ') by Lemmas 17, 22. n/s ∈ U because n−1 ∈ U.
n ≡ 2 mod 3: F(n−1) = F(2n−2) [n−1 ∉ G2] = F(2n−1) [previous case at 2n−1 ≡ 0] = f(2n−1) [∉ G1] = f(n) [n ∉ E_2] = F(n) [n ∉ G1]. Lemma 17 for the map n ↦ 2n−1. ∎

**Lemma 24 (doubling).** D_W(2h) ≤ D_W(h) + Cδ' for 1 ≤ h ≤ N1^{0.01}. Hence D_W(h) ≤ C(1 + log h)δ'.
Proof. n even: F(n+2h) ≠ F(n) forces n/2 ∈ G2 or n/2 + h ∈ G2 or F(n/2+h) ≠ F(n/2); measure ≤ ½(D_W(h) + 2μ_W(G2)) + 8/Λ. n odd: compare with n−1 at cost 2D_W(1).
D(2h+1) ≤ D(2h) + D(1) + edge. Induct on binary digits; the 8/Λ terms add up to ≤ (log h)/Λ ≤ edge. ∎

**Lemma 25 (bootstrap).** With H = J^6: MΔ ≤ C(J/H)^{1/2} + C J^{1/2}(max_{h ≤ 54H} D_W(h)^{3/4} + μ_W(G1)^{3/4}) + M·edge.
Consequently **δ' ≤ C J^{-2}(log J)^3**.
Proof. For n ≡ a: f(n−1) = F(n−1)1[a ≢ 2 mod 3] unless n−1 ∈ G1; Hölder (4/3, 4) and Lemma 16 bound the exception by μ(G1)^{3/4}·CJ^{1/2}.
Shift n by h ∈ 54·{1..H} (class preserved; cost ≤ edge by Lemma 17 and R ≤ log N2):
E_W[1_a F(n−1)(M − R(n))] = H^{-1}Σ_h E_W[1_a F(n+h−1)(M − R(n+h))] + edge
= E_W[1_a F(n−1)(M − H^{-1}Σ_h R(n+h))] + H^{-1}Σ_h E_W[1_a (F(n+h−1) − F(n−1))(M − R(n+h))].
The first term is ≤ (CJ/H + N1^{-0.01})^{1/2} by Lemma 15; the second is ≤ max_h D_W(h)^{3/4}(CJ²)^{1/4} by Hölder (4/3, 4) and Lemma 16. With Lemmas 21, 24: Δ ≤ CJ^{-3.5} + CJ^{-1/2}((Δ + J^{-2} + edge) log J)^{3/4}.
An inequality x ≤ A + B x^{3/4} gives x ≤ max(2A, 16B^4). ∎

**Proposition D (output of the section).** There is ε_D(N) → 0 (N → ∞), depending on η, such that for every window W as above:
(i) μ_W(E_2), μ_W(E_3), μ_W(E_9), μ_W(G1), μ_W(G2), μ_W(G3) ≤ ε_D(N1);
(ii) D_W(h) ≤ ε_D(N1) for all 1 ≤ h ≤ (log N1)^{C3};
(iii) for every θ-family S ⊂ A at z with all s ≡ 2 mod 3 and z0 ≤ z, z^{C0} ≤ exp((log N1)^{1/2}):
  E_W[Σ_{s|n} 1(F(n) ≠ F(n/s))] ≤ ε_D(N1).
Proof. (i), (ii): Lemmas 20-25, ε_D = C·C3·(log log N1)·J^{-2}(log J)^3 + edge. (iii): the f-defect of S is E_W[f(n−1)(m_S − r_S(n))] + edge ≥ 0; repeat the proof of Lemma 25 with one family,
H = log N1, Lemmas 14, 15: it is ≤ C H^{-1/2} + C ε_D^{3/4}. Then the chain of Lemma 22 with E_W[r_S 1_E] ≤ C μ_W(E)^{3/4}. ∎

Remark (second moments are not enough). With second moments only one gets δ' ≤ C (log J)/J, hence D(h) ≤ C (log J/J) log h, which is small only for h ≤ exp(o(J/log J)) = (log N1)^{o(1)}.
Section 8 needs h up to (log N1)^{C3} with C3 ≈ 2·10^5. Any moment of order p > 2 with J^{-p/2}·J → 0, i.e. p = 4, suffices. No cheaper mechanism for polylog local constancy was found.

## 6. Extremal windows

Fix η. 𝓦(N) = {windows with N1 ≥ N, η log N1 ≤ log(N2/N1) ≤ 8η log N1}. β* = lim_{N→∞} sup_{W ∈ 𝓦(N)} E_W F (limit of a decreasing bounded sequence).
For ε > 0 let N_ε be such that E_W F ≤ β* + ε for all W ∈ 𝓦(N_ε).

**Lemma 26 (choice of W).** For every ε and N there is W with N1 ≥ N, η log N1 ≤ log(N2/N1) ≤ 2η log N1, E_W F ≥ β* − ε.
(Cut an almost extremal window of 𝓦(N) into consecutive pieces with ratio in [η, 2η]; one piece has at least the average.)

**Lemma 27 (macroscopic rigidity).** Let W ∈ 𝓦(N_ε) with E_W F ≥ β* − ε', κ ∈ [0.3, 0.46], τ ≤ 1/100, Y = N1^κ, S from Lemma 10 at (Y, τ), and N1^{1-κ(1+τ)} ≥ N_ε, log(N2/N1) ≤ 4η log N1. Then, with ε_E(N1) → 0:
(i) m_S^{-1} E_W[Σ_{s|n} |F(n) − F(n/s)|] ≤ ε + ε' + ε_E/τ;
(ii) E_{W/Y} F ≥ β* − ε' − ε_E/τ − 2τ/η, and W/Y ∈ 𝓦(N_ε).
Proof. r_S ≤ B' (Lemma 14). For n = sz: F(sz) = f(3sz) = f(9sz−1) unless 3n ∈ E_3; f(9sz−1) ≤ f(9z) = F(3z) (Lemma 4, s ∈ A, 9z ≠ s); F(3z) = F(z) unless z ∈ G3.
So E_W[Σ_{s|n} 1(F(n) > F(n/s))] ≤ B' μ_W{3n ∈ E_3} + Σ_s s^{-1} μ_{W/s}(G3) ≤ C ε_D (Proposition D on W and on each W/s ∈ 𝓦).
Next, E_W[F r_S] = m_S E_W F + O(H^{-1/2} + B' max_{h≤H} D_W(h)), H = log N1: shift by h and use Lemma 15.
Finally E_W[Σ_{s|n}|F(n) − F(n/s)|] = Σ_s s^{-1}(E_{W/s}F) − E_W[F r_S] + 2E_W[Σ 1(F(n) > F(n/s))] ≤ m(β* + ε) − m(β* − ε') + small. This is (i).
(ii): the same computation gives Σ_s (s m)^{-1} E_{W/s}F ≥ β* − ε' − ε_E/τ, and |E_{W/s}F − E_{W/Y}F| ≤ 2 log(s/Y)/log(N2/N1) ≤ 2τκ/η. ∎

## 7. The Dirichlet polynomial identity

g ∈ C^∞, g ≥ 0, supp g ⊂ [1,4], Σ_{k∈ℤ} g(x/2^k) = 1 for x > 0. For N = 2^k: F_N(t) = Σ_n g(n/N) F(n) n^{-1-it}. T4 gives ∫_{|t|≤T}|F_N|² ≤ C(T/N + 1).
For a family S: Err_N^S(t) = F_N(t) − m_S^{-1} Σ_{s∈S} s^{-1-it} F_{N/s}(t), where F_{N/s} uses the weight g(n s/N).
𝒩(W) = {N = 2^k : [N, 4N] ⊂ W}. H1 ≥ 1.

**Lemma 28 (exact identity).** Err_N^S(t) = Σ_n g(n/N) e^S(n) n^{-1-it}, e^S(n) = F(n) − m_S^{-1} Σ_{s|n} F(n/s) = e_1 + e_2,
e_1 = F(n)(1 − r_S(n)/m_S), e_2 = m_S^{-1} Σ_{s|n} (F(n) − F(n/s)).

**Lemma 29 (error bound).** Let all s ≤ N1^{0.49}, 1 ≤ H1 ≤ N1^{0.001}. Then
Σ_{N∈𝒩(W)} ∫_{|t|≤N/H1} |Err_N^S|² dt ≤ C Λ_W m_S^{-2} [ 1/H1 + N1^{-0.01} + (max_{h≤8H1} D_W(h))^{1/2} (E_W (m_S − r_S)^4)^{1/2} + E_W[r_S Σ_{s|n} 1(F(n) ≠ F(n/s))] ].
Proof. e_2: T4 with T ≤ N and (Σ_{s|n} 1_bad)² ≤ r_S Σ 1_bad. e_1: T6 with T = N/H1; the inner sums run over n ∈ (y, y + ℓ_y], ℓ_y ∈ [H1, 4H1]; freeze g(n/N)/n at y (cost ≤ C H1²/N² in total);
write ℓ^{-1} Σ_h e_1(y+h) = F(y)·ℓ^{-1}Σ_h(1 − r(y+h)/m) + ℓ^{-1}Σ_h (F(y+h) − F(y))(1 − r(y+h)/m); Lemma 15 (h_1 = 1) for the first, Cauchy-Schwarz and D_W for the second.
Sum over N: dyadic pieces have bounded overlap, 1/n weights reproduce E_W. ∎

Uses: (a) S2 := block from Lemma 11 at K2 = (log N1)^{C2}: m ≥ c_S, moments bounded, last bracket ≤ C ε_D^{1/2} (Hölder with Lemma 14 and Proposition D(iii)).
(b) S3 := Lemma 10 at (N1^{0.45}, τ3): last bracket ≤ B' m (ε + ε' + ε_E/τ3) by Lemma 27(i); E(m − r)^4 ≤ C.
With H1 = K2^{C0} both give Σ_N ∫ |Err_N|² ≤ Λ_W·ς, ς = C(ε + ε') + o_{N1→∞}(1).

## 8. High band

Setting: W ∈ 𝓦(N_ε), log(N2/N1) ≤ 4η log N1, E_W F ≥ β* − ε'. K2 = (log N1)^{C2}, H1 = K2^{C0}, ξ = K2^{ϖ/2}, H2 = ⌊log log N1⌋.
Cells: for integer v with K2 ≤ e^{v/ξ} < K2^{C0}: S2_v = S2 ∩ [e^{v/ξ}, e^{(v+1)/ξ}), P_v(t) = Σ_{s∈S2_v} s^{-1-it}. Number of cells I ≤ C0 ξ log K2.
𝒯 = {t : |P_v(t)| ≤ K2^{-ϖ} for all v}. 𝒰 = ℝ \ 𝒯. Band_N = {N^{0.58} ≤ |t| ≤ N/H1}.

**Lemma 30 (on 𝒯).** Σ_{N∈𝒩(W)} ∫_{𝒯 ∩ {|t| ≤ N/H1}} |F_N|² ≤ C Λ_W (K2^{-ϖ} log² K2 + ξ^{-2}) + 3 Σ_N ∫_{|t|≤N/H1} |Err_N^{S2}|².
Proof. F_N = m^{-1} Σ_v P_v F_{N_v} + Cell_N + Err_N, N_v = N e^{-v/ξ}. Cell_N is the polynomial of a function bounded by C r(n)/(mξ) on [N/2, 8N] (g Lipschitz), so ∫_{|t|≤N}|Cell_N|² ≤ C ξ^{-2} (T4, Lemma 14).
On 𝒯: |Σ_v P_v F_{N_v}|² ≤ I K2^{-2ϖ} Σ_v |F_{N_v}|², and ∫_{|t|≤N/H1} |F_{N_v}|² ≤ C(K2^{C0}/H1 + 1). ∎

**Lemma 31 (𝒰 is sparse).** For N1 ≤ N ≤ N1^{1.01}: #{k ∈ ℤ : |k| ≤ N, [k, k+1) ∩ 𝒰 ≠ ∅} ≤ N^{0.006}.
Proof. Fix v, K_v = e^{v/ξ}, ℓ = ⌈log N/log K_v⌉ ≤ log N ≤ ξ. P_v^ℓ(t) = Σ_n c(n) n^{-1-it}, support in [N, 3N K2^{C0}], c(n) ≤ ℓ^{Ω(n)} ≤ ℓ^{C0 ℓ}, Σ c(n)/n = (Σ_{s∈S2_v} 1/s)^ℓ ≤ 1.
T5 on 2-separated points with |P_v| > K2^{-ϖ}: count·K2^{-2ϖℓ} ≤ C K2^{C0} log N·ℓ^{C0 ℓ}. K2^{2ϖℓ} ≤ N^{2ϖ}K2^{2ϖ}; ℓ^{C0ℓ} ≤ exp(C0 (log N/log K2 + 1) log log N) ≤ N^{2C0/C2} ≤ N^{0.002}.
Multiply by 2I. ∎

**Lemma 32 (Gram bound).** Let Y ≥ Y0, 0 ≤ j, j' ≤ log Y, Y^{1.03} ≤ |t|, |t'| ≤ Y^{1.86}, u = t' − t, k = j − j',
I = Y Σ_y g((y−j)/Y) g((y−j')/Y) (y−j)^{-1-it} (y−j')^{-1+it'}. Then
(a) |u| ≤ Y^{0.9}, k = 0: |I| ≤ C(1+|u|)^{-2} + C Y^{-0.1};
(b) |u| ≤ Y^{0.9}, k ≠ 0: |I| ≤ C (Y/|t|)^{1/2} + C Y^{-0.1};
(c) Y^{0.9} < |u| ≤ 2Y^{1.86}: |I| ≤ C Y^{-0.05}.
Proof. Phase φ(y) = u log(y−j') + t log((y−j')/(y−j)); φ' = O(|u|/Y + |t| log Y/Y²), φ'' = O(|u|/Y² + |t| log Y/Y³).
(a),(b): T9; ∫|h''| ≤ C(Y^{-0.2} + Y^{-0.1}), so the sum is the integral up to C Y^{-0.1}. (a): substitute v = (y−j)/Y, integrate by parts twice.
(b): in x = log(y − j') the phase is ux + t log(1 + k/(e^x − k)), with second derivative t k e^{-x}(1 + O(log Y/Y)), of size ≥ |t|/(8Y); T8.
(c): T7 with f = φ/2π, |f''| between |u|/(40πY²) and |u|/(πY²) because |t| k/Y³ ≤ Y^{-1.14} log Y ≪ |u|/Y²; bound C(|u|^{1/2}/Y + |u|^{-1/2}) ≤ C Y^{-0.05}. ∎

**Lemma 33 (few frequencies at level Y).** Let Y ≥ Y0, t_1..t_R 1-separated with Y^{1.03} ≤ |t_r| ≤ Y^{1.86}, R ≤ Y^{0.012}, 1 ≤ H2 ≤ log Y, b : ℤ → [0,1]. Then
Σ_r |Σ_y g(y/Y) b(y) y^{-1-it_r}|² ≤ C/H2 + C Y^{-0.003} + C Y^{-1} Σ_{Y/2≤y≤8Y} |b(y) − H2^{-1} Σ_{0≤j<H2} b(y+j)|².
Proof. Duality: Σ_r |⟨b, A_r⟩|² ≤ ‖b‖² max_r Σ_{r'} |⟨A_r, A_{r'}⟩|. For b − b̃ (b̃ = H2-average) use A_r = g(y/Y) y^{-1-it_r}: row sums ≤ C by Lemma 32(a),(c).
For b̃: ⟨b̃, g y^{-1-it}⟩ = ⟨b, A_r⟩ with A_r(y) = H2^{-1} Σ_j g((y−j)/Y)(y−j)^{-1-it_r}; ⟨A_r, A_{r'}⟩ is Y^{-1} times the average of I over (j,j'):
k = 0 has weight 1/H2 and gives C/H2 after summing (1+|u|)^{-2}; k ≠ 0 gives R·C Y^{-0.015}; (c) gives R·C Y^{-0.05}. ∎

**Lemma 34 (on 𝒰).** Σ_{N∈𝒩(W)} ∫_{𝒰 ∩ Band_N} |F_N|² ≤ C Λ_W (1/H2 + N1^{-0.001} + ε_D(N1^{1/2})) + 2 Σ_N ∫_{|t|≤N/H1} |Err_N^{S3}|².
Proof. |F_N(t)|² ≤ 2 m^{-1} Σ_{s∈S3} s^{-1} |F_{N/s}(t)|² + 2|Err_N^{S3}(t)|² (Cauchy-Schwarz; nothing about s^{it} is used). Y = N/s ∈ [N^{0.545}, N^{0.554}], so Band_N ⊂ {Y^{1.03} ≤ |t| ≤ Y^{1.86}}.
𝒰 ∩ Band_N ⊂ ∪_{k∈𝒦} [k,k+1), |𝒦| ≤ N^{0.006} ≤ Y^{0.012} (Lemma 31). For each σ ∈ [0,1) and each parity of k apply Lemma 33 to the points k + σ, b = F; integrate over σ.
The last term of Lemma 33, summed over N with weights s^{-1}, is ≤ C Λ_W max_s max_{h<H2} D_{W/s}(h) ≤ CΛ_W ε_D (Proposition D(ii) on W/s). ∎

**Lemma 35 (log-scale smoothing).** Let Q = N1^{0.59}, F̄(x) = Σ_n F(n) n^{-1} ψ_Q(x − log n). Then 0 ≤ F̄ ≤ 1 + N1^{-0.4} on [log N1 + 1, ∞), F̄ is 4Q-Lipschitz there, and
∫_{log N1 + 2}^{log N2 − 2} |F(⌊e^x⌋) − F̄(x)|² dx ≤ C Λ_W·ς_hb, where ς_hb = N1^{-0.009} + (log N1)^{-4} + ε_D + Λ_W^{-1}Σ_N ∫_{Band_N}|F_N|².
Proof. H' = H1·⌊log N1⌋ ≤ (log N1)^{C3}/8; ω a C² bump on [−1,1], ∫ω = 1, ω_N(x) = (N/H')ω(xN/H'). Φ_N(x) = Σ_n g(n/N)F(n) n^{-1} ω_N(x − log n), with Fourier transform ω̂(tH'/N)F_N(t).
(1) If F is constant on [e^x − 8H', e^x + 8H'] then |Φ_N(x) − g(e^x/N)F(⌊e^x⌋)| ≤ C/H'; the set of other x has measure ≤ C max_{h≤16H'} D^{loc}_N(h). So Σ_N ∫|Φ_N − g(e^x/N)F(⌊e^x⌋)|² ≤ CΛ_W(ε_D + H'^{-2}).
(2) T11: ∫|Φ_N − Φ_N * ψ_Q|² = (2π)^{-1} ∫ |ω̂(tH'/N)|² (1 − ψ̂(t/Q))² |F_N|²:
 |t| < N^{0.58}: (N^{0.58}/Q)² ∫_{|t|≤N}|F_N|² ≤ C N1^{-0.009} (η ≤ 1/1000); Band_N: the given integral; |t| > N/H1: |ω̂(tH'/N)| ≤ C(N/(H'|t|))², T4 dyadically, ≤ C (H1/H')^4.
(3) Σ_N Φ_N * ψ_Q differs from F̄ by Σ_N (g(n/N)F(n)n^{-1}δ_{log n}) * (ω_N * ψ_Q − ψ_Q), bounded pointwise by C Q H'/N1. Sum over N with Σ_N g = 1 (bounded overlap). ∎

**Proposition G.** In the setting of this section, ∫_{log N1+2}^{log N2−2} |F(⌊e^x⌋) − F̄(x)|² dx ≤ Λ_W·ς_G with ς_G = C(ε + ε') + o_{N1→∞}(1) (the o(1) depends on η, ε).
(Lemmas 29, 30, 34, 35; 𝒯 ∪ 𝒰 = ℝ.)

## 9. Low band and the contradiction

Suppose β* > 0. Take ε, τ5, then W = [N1, N2] from Lemma 26 with N1 large (so ε' = ε). S5 := Lemma 10 at (Y5, τ5), Y5 = N1^{0.4}.
W_y := W/Y5 = [N1^{0.6}, N2/Y5]; by Lemma 27(ii) it satisfies the setting of section 8 with ε'_y = ε + ε_E/τ5 + 2τ5/η.
F̄_n := F̄ of Lemma 35 for W (Q_n = N1^{0.59}); F̄_y := the same for W_y (Q_y = N1^{0.354}). Proposition G holds for both, with ς_n = Cε + o(1), ς_y = C(ε + τ5/η) + o(1).
L := τ5 log Y5. X_y := [0.6 log N1 + 2, log(N2/Y5) − 2 − 2L] (length ≥ Λ_W/2).
For real u: d(u) := |X_y|^{-1} ∫_{X_y} |F̄_n(x + u) − F̄_y(x)| dx.

**Lemma 36 (S-average of d).** m_{S5}^{-1} Σ_{s∈S5} s^{-1} d(log s) ≤ v := C(ε + ε_E/τ5) + C ς_n^{1/2} + C ς_y^{1/2} + N1^{-0.005}.
Proof. Replace the integral over x by the sum over integers z = ⌊e^x⌋ with weight 1/z: F̄_y moves by ≤ 2Q_y/z and x ↦ F̄_n(x + log s) by ≤ 2Q_n/z ≤ N1^{-0.01} between consecutive log z.
Then |F̄_n(log sz) − F̄_y(log z)| ≤ |F̄_n(log sz) − F(sz)| + |F(sz) − F(z)| + |F(z) − F̄_y(log z)|. The middle term averages to ≤ ε + ε + ε_E/τ5 (Lemma 27(i)).
The first, summed over s with weight 1/s, is E_W[r_{S5}(n)|F̄_n(log n) − F(n)|] ≤ B' ς_n^{1/2}·C (Proposition G for W, Cauchy-Schwarz). The third: Proposition G for W_y; the windows W/s and W/Y5 differ by ≤ 2τ5/η in measure. ∎

**Lemma 37 (d is Lipschitz with the small constant).** |d(u + w) − d(u)| ≤ 2Q_y|w| + 4|w|/|X_y|. (Substitute x → x − w and use the Lipschitz bound of F̄_y.)

**Lemma 38 (U is thick).** U := {u ∈ [log Y5, (1+τ5) log Y5] ± λ : d(u) ≤ 2√v}, λ := √v/(4Q_y). Then U is closed and Leb(U) ≥ c_1 L, c_1 > 0 depending only on items 1-3 of section 0.
Proof. The s with d(log s) > √v have mass ≤ √v m. For the others, [log s − λ, log s + λ] ⊂ U (Lemma 37). Cut the u-range into cells of length λ; a cell [u, u+λ] is an interval
[x, x e^λ] in s with xλ ≥ N1^{0.4 − 0.354}√v/4 ≥ N1^{0.004} = Y5^θ (v ≥ N1^{-0.005}), so it carries mass ≤ Cλ/(θ log Y5) (Lemma 12(c)). Mass ≥ c_S τ5/2 needs ≥ c τ5 log Y5/λ cells, each inside U. ∎

**Lemma 39 (packing and connectedness).** ρ(x, x') := |X|^{-1} ∫_X |F̄_n(z + x) − F̄_n(z + x')| dz, X := X_y + log Y5. Then ρ(0, x) ≤ (4/c_1 + 4)·4√v for all x ∈ [0, L].
Proof. For u, u' ∈ U: ρ(x, x') ≤ d(u) + d(u') + 4L/|X| ≤ 4√v + 4L/|X| whenever x − x' = u − u' (the pseudo-metric ρ is translation invariant up to the edge 2L/|X|, absorbed in v).
Choose x_1..x_r ∈ [0, L] maximal with x_i + U pairwise disjoint; r ≤ 2/c_1. By maximality every x ∈ [0, L] has x − x_i ∈ U − U for some i: [0, L] = ∪ C_i, C_i closed, ρ(x, x_i) ≤ 4√v on C_i.
[0, L] is connected, so the graph (i ~ i' iff C_i ∩ C_{i'} ≠ ∅) is connected; ρ satisfies the triangle inequality. ∎

**Lemma 40 (the constant is 0).** E_W F ≤ C α^{-1}(√v + ς_n^{1/2} + ε_D^{1/2}) + C τ5/η + C/L.
Proof. A(z) := L^{-1} ∫_0^L F̄_n(z + x) dx. By Lemma 39, |X|^{-1}∫_X |F̄_n − A| ≤ C√v. By Lemma 3 the set A ∩ [e^z, e^{z+L}] has log-measure ≥ αL − 1, and F = f = 0 on A \ G1, so
A(z) ≤ 1 − α + 1/L + L^{-1}∫_0^L (1_{G1}(⌊e^{z+x}⌋) + |F̄_n − F|(z+x)) dx. Since F ∈ {0,1}: F̄_n(1 − F̄_n) ≤ |F̄_n − F| + N1^{-0.4}.
Where F̄_n(z) ≥ 1/2: α − 1/L ≤ 2F̄_n(1 − F̄_n) + (error terms at z); where F̄_n < 1/2: F̄_n ≤ 2F̄_n(1 − F̄_n). Integrate over X; X misses ≤ C(τ5/η)Λ_W of log W. ∎

**Proposition L.** β*_η = 0 for every η ∈ (0, 1/1000]. Hence for every η > 0 and ε0 > 0 there is N(η, ε0) with E_W f ≤ ε0 for all windows with N1 ≥ N(η, ε0), log(N2/N1) ≥ η log N1.
Proof. Lemma 40 against E_W F ≥ β* − ε: β* ≤ ε + C α^{-1}((ε + τ5/η)^{1/4} + (ε/τ5)^{1/2}) + C τ5/η + o_{N1→∞}(1). Let N1 → ∞, then ε → 0, then τ5 → 0.
For f: E_W f ≤ E_W F + μ_W(G1) (Proposition D); longer windows are unions of windows of 𝓦. ∎

## 10. Natural density (draft Step 6)

**Lemma 41 (Turán-Kubilius, natural density).** J blocks S_j ⊂ A (Lemma 11, ρ = 53) at z_j, z_{j+1}^{C0} ≤ z_j, z_1^{C0} ≤ X^{0.1}. Then Σ_{X<n≤2X} (R(n) − M)² ≤ C J X.

**Lemma 42.** β(X) := X^{-1}#(B ∩ (X, 2X]). Then β(X)·M ≤ X^{-1} Σ_j Σ_{s∈S_j} #(B ∩ (X/s − 1, 2X/s]) + C√J + C M/X.
Proof. For n ≢ 2 mod 3 and s | n: f(n−1) ≤ f(n/s). Sum f(n−1)R(n) over n ∈ (X, 2X], Cauchy-Schwarz with Lemma 41. ∎

**Lemma 43.** Σ_{s∈S_j} #(B ∩ (X/s − 1, 2X/s]) ≤ (C X/log z_j) Σ_{y ∈ B, X z_j^{-C0}/2 ≤ y ≤ 2X/z_j} 1/y.
(Exchange sums; for fixed y the s lie in an interval of length ≤ 2X/y ≥ z_j; T3.)

**Theorem (proof).** Fix J and ε1 = 1/1000; z_j = X^{ε1 C0^{-j-1}}. The window in Lemma 43 has log-length ≤ C0 log z_j + 2 and ratio ≥ ε1 C0^{-J-2}/2 to log of its left end, so by Proposition L
its B-mass is ≤ o_{X→∞}(1)·log z_j. Lemma 42: β(X) ≤ C J^{-1/2} + o(1) (M ≥ c_S J). J → ∞: β(X) → 0. Summing dyadically, |B ∩ [1,x]| = o(x), and |U ∩ [1,x]| = 2x/3 + O(1). ∎

## 11. Dependency graph

```
Input K ─ L1,L2 ─ L3(α) ─────────────────────────────────────────────┐
L4,L5,L6 ─ L7 ─ L8[T1] ─ L9[T2,T10] ─ L10 ─ L11                       │
T3,T10 ─ L12 ─ L14,L15,L16 [L13]; L17                                 │
L11,L12-L17,L19 ─ L18 ─ L20 ─ L21 ─ L22 ─ L23 ─ L24 ─ L25 ─ Prop D    │
Prop D, L10, L15 ─ L26, L27                                           │
L28 ─ L29[T4,T6; L15, Prop D, L27]                                    │
L29 ─ L30[T4]; L31[T5, L12]; L32[T7,T8,T9] ─ L33 ─ L34[L31, Prop D]   │
L30, L34 ─ L35[T11,T4] ─ Prop G                                       │
Prop G (twice), L27 ─ L36 ─ L37 ─ L38[L12(c)] ─ L39 ─ L40[L3] ─ Prop L ┘
Prop L, L11, L12 ─ L41, L42, L43[T3] ─ Theorem
```
43 lemmas, 4 propositions, 11 tools.

## 12. Corrections and deviations in the Lean proof ("v2" is this text)

1. Windows are `(lo, hi]`, normalised by `log(hi/lo)` instead of `∑ 1/n`: dilation `W ↦ W/s` keeps the normaliser and
   the identity `∑_{s∣n} G(n/s)/n = s⁻¹ ∑_{W/s}` is exact; concatenation is exact.
2. L13-L16 un-normalised and without the class `n ≡ a mod 54` (integrands are ≥ 0). Needed un-normalised in L29.
3. L8: constant 280 is wrong (about 1200 with v2's T1); `∃ C`. The characters are hidden in `w`.
4. T2: `|λ⁺| ≤ 1` added, T3 needs it. (c) only for `λ⁻`.
5. T7: `λ ≤ 1` added, false without it (short interval, large λ). T12: `0 ≤ Δ` (empty family).
6. L10: scales start at `Y/a ≥ Y` (`a ≤ 1` is part of L9), so the family is `Y^{1/100}`-rough. No exponent 1/90 needed.
7. L18: `bound` is for an arbitrary upper bound `x` of all `|Δ_a^ρ|`; L18-L24 conclude with `C·dp`, `dp = x + J⁻² + edge`.
   `bootstrap` then takes `x` = the maximum. No `R ≤ log N2` (false in v2, harmless): `R ≤ |T| ≤ exp √log lo`.
8. `J` is bounded above by `K log log lo` too, otherwise `J·edge` is not small in Prop D (ii).
9. Prop D: for every fixed power `C3`, `D_W(h) ≤ e` for `h ≤ (log lo)^{C3}`.
10. L26: ratio up to `2.1 η` (v2's `2η` cannot be reached). `W_y` then has ratio `≤ 3.5 η`.
11. `𝒩(W)`: `[N/4, 16N] ⊂ [lo, hi]`; `L2err` integrates over `[log lo + 3, log hi - 3]` (v2: 2).
12. L29: hypotheses `V ≥ E(m - r(n+h))^4` for each shift `h ≤ 8H` (shifting the moment itself costs too much for S3);
    error `lo^{-0.01}`; `√(yV)`.  Variable ℓ: split `y` into the `O(H)` intervals with constant `ℓ`, use L15 on each.
13. L32: three cases merged into `C(1+|u|)^{-2} 1_{j=j'} + C Y^{-0.015}`.
14. L35 step (1) of v2 is false; use `|Φ_N(x) - g(e^x/N)F(n_x)| ≤ C/H' + (C/H')∑_{|h|≤8H'} |F(n_x+h) - F(n_x)|`, square `≤ C·`itself.
    The bump `ω` can be the triangle `tri (N/H')`, then everything is T11.
15. L36: `√ςn/τ` (factor missing in v2). L37: constant `8 Q_y`. L39: hypothesis `τ ≤ η √v` replaces "absorbed in v".
16. L38: `U ⊂ [ell - 1, ell + Lt + 1]` instead of `± λ`. Constant `c1` from cS and the constant of `L12_short`.
17. `v`, `ςn`, `ςy`, `q` are free reals with hypotheses, not formulas in `ε, τ, η`.
18. Final step: `z_j = X^{200^j/(10·200^J)}`, ascending.


Further corrections found while proving the lemmas: T3 must sift to z^(1/24), not z^(1/12); Lemma 30 needs the cell parameter xi to be at least 2;
the step "Hölder with Lemma 14" in use (a) of Lemma 29 is replaced by r·bad ≤ (t/2) r³ + bad/(2t).
