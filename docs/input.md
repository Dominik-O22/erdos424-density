# Many distinct maps of one slope (the input of section 2)

Idea: Korsky, arXiv 2608.07910 (interval coding by T_a(x) = ax − 1, feedback on the prime exponents). The partition, the control, the potential and
the stopping argument below are different. Lean: `E424/Input`. The finite data are checked exactly by `input-certificate.py`.

A is the smallest set containing 2, 3 and closed under (a,b) ↦ ab − 1, a ≠ b. q = 2^24 · 3^27 · 5^12 · 7^2.

**Theorem.** There are κ ∈ (0,1] and B such that for every m ≥ 0 and n = m + B there is a set C of at least κ q^n integers 0 < c < q^n with
q^n x − c ∈ A for all x ∈ A, x > 14.

**What became simpler than in the paper.** 33 equal cells of Z/36 instead of 19 rational intervals. Three control states with two letters each.
A one-step exponential potential with a finite integer certificate instead of Poisson equations, N-step blocks and positive recurrence. Stopping
at a fixed value of Ω and pigeonhole instead of return paths and renewal. Every exponent n ≥ B is good, not just one in K+1.

## 1. Nodes

A node is (ν, N), ν = (e2, e3, e5, e7) ∈ ℕ^4, N ∈ ℕ. Slope S(ν) = 2^e2 3^e3 5^e5 7^e7, clock Ω(ν) = e2+e3+e5+e7.
It stands for the interval [N, N+1)/(36 S(ν)) and for the map x ↦ S(ν) x − ⌊N/36⌋. Its state is j = N mod 36.

Letters: 2, 3, 5, 9, 14, all in A, all < 15. If (ν,N) has letter a, its children are (ν·a, aN + r), 0 ≤ r < a: the interval is cut into a equal parts.

Imbalances: h1 = 2e2 − 2e3 + 2e5 − 9e7, h2 = e2 − 2e3 + e5 + 9e7, h3 = e2 − 2e5. All vanish at (24,27,12,2).

Letter at state j (alive states are 3..35):

| j | 3,4 | 5-7 | 8-12 | 13 | 14-19 | 20 | 21 | 22 | 23 | 24-35 |
|---|---|---|---|---|---|---|---|---|---|---|
| letter | 14 | 9 | 5 | 3 if h1 > 0, else 5 | 3 | 3 if h2 > 0, else 2 | 3 | 2 | 2 if h3 > 0, else 3 | 2 |

**Lemma 1** (finite check). For alive j and any of its letters a: 39 ≤ aj and aj + a ≤ 72. Hence (aN + r) mod 36 = aj − 36 + r is alive and
⌊(aN + r)/36⌋ = a⌊N/36⌋ + 1.

**Lemma 2.** Call (Q,c) valid if c < Q and x ∈ A, x > 14 imply Qx − c ∈ A, Qx − c > 14. (1,0) is valid. If (Q,c) is valid and a is a letter then
(aQ, ac+1) is valid: aQx − (ac+1) = a(Qx − c) − 1, and Qx − c > 14 ≥ a, so the two factors are distinct.
So children of valid nodes are valid.

## 2. The stopped tree

Fix L. Start at (0, 3) and subdivide every node with Ω < L. Letters have Ω = 1 or 2, so after L rounds every leaf has Ω ∈ {L, L+1}.

**Lemma 3.** A leaf (ν',N') under (ν,N) satisfies N S(ν') ≤ N' S(ν) < (N+1) S(ν'). Leaves under different children of one node are different. (Induction.)

**Lemma 4** (mass). Σ over leaves of S(ν)/S(ν') = 1. (Induction: each of the a children contributes 1/a.)

## 3. Potential

z = 51/50, λ = 2499/2500. g_0,…,g_5 = h1, −h1, h2, −h2, h3, −h3. U_κ(j) ∈ [3000, 5000], κ = 0..5, j = 3..35 are the integers in
`input-certificate.py` (and `E424/Input/Cert.lean`). V(ν,N) = Σ_κ z^{g_κ(ν)} U_κ(N mod 36).

**Certificate** (finite check). Let δ_κ(a) be the increment of g_κ under letter a; |δ| ≤ 10. For each κ, alive j, and each letter a that j can
use when g_κ > 0 (for the control state of κ this is one letter, for the two other control states both letters count):

  Σ_{r<a} U_κ(aj − 36 + r) · z^{δ_κ(a)} ≤ a λ^{Ω(a)} U_κ(j).     (worst ratio 0.99995)

**Lemma 5** (drift). With c0 = 6·5000·z^10, for an alive node with letter a:
Σ_{r<a} V(child_r) ≤ a (λ^{Ω(a)} V(ν,N) + c0).
Proof. Treat each κ. If g_κ > 0 use the certificate. If g_κ ≤ 0 each child has z^{g} ≤ z^10 and U ≤ 5000. ∎

The three controls are separate. The inequality for ±h1 holds whatever letters states 20 and 23 use, and similarly for h2, h3. That is why no
joint feedback rule is needed.

**Lemma 6.** If Ω(ν) + n ≥ L then Σ over leaves of S(ν)/S(ν') V(leaf) ≤ λ^m V(ν,N) + c0 Σ_{i<m} λ^i with m = max(L − Ω(ν), 0).
Proof. Induction on n. With letter a, the children have m' ≤ m − 1 and m' + Ω(a) ≥ m. Lemma 5 gives
λ^{m'}(λ^{Ω(a)} V + c0) + c0 Σ_{i<m'} λ^i ≤ λ^m V + c0 Σ_{i≤m'} λ^i. ∎
So from the root the sum is at most W := V(0,3) + c0/(1 − λ) + 1 for every L.

## 4. One slope

L = 65m. By Markov the leaves with V ≤ 2W carry at least half of the mass Σ 1/S(ν'). On them z^{g_κ} ≤ V ≤ 2W, so |h_i| ≤ R with R independent of m.

**Lemma 7.** 195 (e2, e3, e5, e7) = Ω (72, 81, 36, 6) + h1 (22, −24, 11, −9) + h2 (14, −33, 7, 12) + h3 (65, 0, −65, 0). With 65m ≤ Ω ≤ 65m+1 and
|h_i| ≤ R, ν is within B = R+1 of m(24,27,12,2) in every coordinate.

So these leaves have at most P = (2B+1)^4 different ν. Some ν carries mass at least 1/(2P), and then at least S(ν)/(2P) leaves have this ν. They have
different N, so at least S(ν)/(72P) different offsets c = ⌊N/36⌋.

## 5. Exact slope q^n

n = m + B. Append to all these maps the same word 14^{d7} 2^{d2} 3^{d3} 5^{d5}, d7 = 2n − e7, d2 = 24n − e2 − d7, d3 = 27n − e3, d5 = 12n − e5.
All are ≥ 0 and d5 > 0. The appended letters need not respect the cells: by Lemma 2 the result is valid. The offsets change by the fixed injective
map c ↦ w c + w', and become positive. The slope is q^n ≤ q^B 210^B S(ν), so κ = 1/(72 P q^B 210^B). ∎

**Positive lower density.** Apply the theorem at x = 17 ∈ A: the q^n·17 − c are ≥ κ q^n elements of A below 17 q^n.

## How the data were found

Grid Z/D: cell p with letter a maps onto cells ap − D, …, ap − D + a − 1. Delete cells with no letter until stable. With letters in A that are
{2,3,5,7}-smooth the first D with a nonempty result is 23 (21 cells). The stationary drifts span the needed 3 dimensions first at D = 36.
Dead ends: letters that are {2,3}-smooth have Σ 1/a = 1.0087 with collisions (T9 T2 = T3 T2 T3), too little room. {2,3,5} and {2,3,7} leave no cells
for any D < 700. D = 23 and 32 have drift rank 1 and 2, so one cannot hold the exponents near a ray there.
The control states, functionals and U come from a search with adversarial average-reward iteration (the other controls play against us).
