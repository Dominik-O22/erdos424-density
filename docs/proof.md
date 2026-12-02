# Hofstadter's set has natural density 2/3 (Erdős 424), proof v3

Status: 2 December 2026. Written by an AI agent from the Lean proof, then refereed by a second AI agent against the Lean statements; no human
has read it. The Lean proof is `E424.hasDensity_two_thirds` and `E424.exact_density`, verified by the erdosproblemaday.com referee on
2 December 2026 (commit d92fc26, branch `formal-conjectures`). Every lemma below carries the name of the Lean declaration it transcribes.
Where this text and the Lean differ, the Lean is right and this text has an error. It supersedes [proof-outline.md](proof-outline.md) (v2);
the differences are listed in Appendix B.

$`A`$ is the least set of positive integers with $`2,3\in A`$ and $`ab-1\in A`$ for all distinct $`a,b\in A`$.

**Theorem** (`E424.hasDensity_two_thirds`). $`\displaystyle \lim_{n\to\infty}\frac{|A\cap[0,n)|}{n}=\frac23 .`$

## 1. Overview

No element of $`A`$ is $`1`$ mod 3, so $`2/3`$ is an upper bound. Put

```math
U=\lbrace n\ge 1:\ n\not\equiv 1 \bmod 3\rbrace,\qquad B=U\setminus A,\qquad f=1_B,\qquad F(n)=f(3n).
```

The theorem says that $`B`$ has density $`0`$. The one structural fact about $`A`$ we use is this. If $`s\in A`$, $`y\in U`$, $`y\ne s`$ and $`sy-1\in B`$,
then $`y\in B`$, because $`y\in A`$ would put $`sy-1`$ in $`A`$. So $`f(sy-1)\le f(y)`$.

1. **Input.** Words in the maps $`x\mapsto ax-1`$, $`a\in\lbrace2,3,5,9,14\rbrace`$, give for every large $`n`$ a set $`\mathcal C`$ of at least $`\kappa q^n`$ offsets with
   $`q^nx-c\in A`$ for all $`x\in A`$, $`x\gt14`$ (section 4, proved here from scratch, independent of Korsky's file). Applied at $`x=17`$ this gives
   positive lower density.
2. **Rough elements.** Composing with fixed words in $`x\mapsto 6x-3`$, $`6x-4`$ and $`x\mapsto 84x-1`$, an additive large sieve whose constant does
   not depend on the modulus, and a Brun-Hooley lower sieve show that $`A`$ contains $`\gg X/\log X`$ integers in $`[aX,bX]`$ that are
   $`X^{1/100}`$-rough and lie in a fixed class mod 54 (section 5).
3. **Rigidity.** So a typical $`n`$ has many rough divisors $`s\in A`$. Comparing $`f(n-1)`$ with $`f(n/s)`$ over these divisors, a Turán-Kubilius
   argument with fourth moments forces equality for almost all pairs. Residue classes mod 54 then give the same for $`s=2,3,9`$, and since
   $`9=3\cdot 3`$, the function $`F`$ satisfies $`F(3n)=F(n)`$, $`F(2n)=F(n)`$ and $`F(n+1)=F(n)`$ for almost all $`n`$. Doubling makes $`F`$ constant
   on most intervals of length $`(\log X)^{C}`$ (section 7, Proposition D).
4. **No waves.** Take a window on which the logarithmic mean of $`F`$ is nearly maximal. Dilating by a rough $`s\in A`$ cannot raise $`F`$, and
   extremality forces $`F(sy)=F(y)`$ for most $`y`$ and $`s`$ (Lemma 27). In Dirichlet polynomial terms, $`F_N(t)`$ is close to
   $`m^{-1}\sum_s s^{-1-it}F_{N/s}(t)`$. For large $`|t|`$ this forces $`F_N(t)`$ to be small, by a large values estimate and a Gram matrix bound
   using that $`F`$ is locally constant (section 10, Proposition G). So $`F`$ is close in $`L^2`$ to a smoothing $`\bar F`$ on the log scale that is
   Lipschitz with a constant much smaller than $`N_1`$.
5. **Low band.** The smoothing is nearly invariant under shifts by $`\log s`$ for a set of $`s`$ of positive density on the log scale. Packing
   and connectedness turn this into invariance under all small shifts, so $`\bar F`$ is nearly constant on long ranges, and positive lower
   density of $`A`$ makes the constant $`0`$ (section 11, Proposition L).
6. **Natural density.** A variance argument over rough divisors passes from logarithmic averages to natural density (section 12).

Each step is a finite inequality with explicit hypotheses. The only facts used from outside are the tools of section 3.

## 2. Dependencies

| Item | Lean | File | Uses |
|---|---|---|---|
| T1-T12 tools | `T1_large_sieve` ... `T12_duality` | Tools/ | Mathlib |
| Input | `Inp.exists_dense`, `Inp.extend`, `Inp.slope_ge`, `Inp.inputK`, `Inp.lower_density` | Input/ | certificate `Inp.cert` |
| L2, L3, L4 | `L2`, `L3`, `L3_top`, `L3_log`, `A_subset_U`, `L4` | Setup | Input |
| L5-L7 | `L6`, `L7`, `sfun_bounds`, `sfun_injOn` | RoughElements/L6, L7 | L2 |
| L8 | `L8` | RoughElements/L8 | T1, L7 |
| L9-L11 | `L9`, `L10`, `L11` | RoughElements/L9, L10 | Input, L3, L7, L8, T2, T10 |
| L12 | `L12_lcm4`, `L12_mass`, `L12_gcd`, `L12_short` | RoughElements/L12 | T3, T10 |
| L13-L17 | `L13`, `L14`, `L14_pointwise`, `L15`, `L16`, `L17_*` | DivisorMoments/ | L12 |
| window calculus | `dilate_le_edge`, `E_div_le`, `E_mul_le`, `E_family_le`, `E_shift_le` | Calc | L17 |
| blocks | `exists_rig` | Rigidity/Rig | L11, L12, L15, L16 |
| L18-L24 | `L18`, `L19`, `L20`, `L21`, `L22`, `L23`, `L24_double`, `L24` | Rigidity/Core, PropD | L4, Calc |
| L25 | `shift_core`, `L25_step`, `bootstrap`, `L25` | Rigidity/L25, PropD | L18-L24 |
| Prop D | `PropD` (with `famRigid`) | PropD, Rigidity/FamRigid | L25, L14, L15 |
| L26, L27 | `exists_beta`, `cut_windows`, `L26`, `F_rc_ge`, `L27` | MacroRigidity/ | Prop D, L14, L15 |
| L28, L29 | `L28`, `L29`, `L29a`, `L29b` | DirichletError/ | T4, T6, L15, Prop D, L27 |
| L30-L35 | `L30` ... `L35` | HighBand/ | T4, T5, T7-T9, T11, T12, L12, L14, Prop D |
| Prop G | `PropG` | PropG | L10, L11, L29-L35 |
| L36-L40 | `L36`, `L37`, `L38`, `chain_core`, `L39`, `L40` | LowBand/ | Prop G, L3, L12, L14 |
| Prop L | `beta_eq_zero`, `PropL` | PropL | L10, L26, L27, Prop G, L36-L40, Prop D |
| L41-L43 | `L41`, `L42`, `L43` | NaturalDensity/ | L4, L12, T3 |
| Theorem | `bcount_small`, `hasDensity_two_thirds`, `exact_density` | Main | Prop L, L11, L42, L43 |

## Notation

All windows are logarithmic. A *window* $`W=(N_1,N_2]`$ has real endpoints $`0\lt N_1\lt N_2`$ and stands for the integers $`n`$ with $`N_1\lt n\le N_2`$.

```math
|W|=\log\frac{N_2}{N_1},\qquad \Sigma_W g=\sum_{N_1\lt n\le N_2}\frac{g(n)}{n},\qquad E_W g=\frac{\Sigma_W g}{|W|},\qquad \mu_W(S)=E_W 1_S .
```

$`W/c=(N_1/c,N_2/c]`$, so $`|W/c|=|W|`$, and concatenation of windows adds lengths exactly. $`D_W(h)=\mu_W\lbrace n:F(n+h)\ne F(n)\rbrace`$ and
$`\mathrm{edge}(W)=(\log N_1)^{-1/3}`$. For $`\eta\gt0`$ and $`N`$ the class $`\mathcal W_\eta(N)`$ (`Win.Adm`) consists of the windows with

```math
N_1\ge \max(3,N),\qquad \eta\log N_1\le |W|\le 8\eta\log N_1 .
```

$`n`$ is $`z`$-rough if every prime factor of $`n`$ exceeds $`z`$. For a finite set $`S`$ of positive integers, $`m_S=\sum_{s\in S}1/s`$ and
$`r_S(n)=\operatorname{card}\lbrace s\in S: s\mid n\rbrace`$. A θ-family at $`z`$ (`IsFam`) is a set $`S`$ of $`z`$-rough integers in $`(z,z^{200}]`$. The name is the Lean's: with $`\theta=1/100`$, a family
of integers near $`Y`$ is $`Y^\theta`$-rough, so it is a θ-family at $`z=Y^\theta`$ as long as it stays below $`Y^2`$. $`J`$ blocks (`IsBlocks`) is a
union $`T=S_0\cup\dots\cup S_{J-1}`$ of θ-families at $`z_0,\dots,z_{J-1}`$ with $`z_j\ge 3`$ and $`z_j^{200}\le z_{j+1}`$; elements of different
blocks are coprime and the blocks are disjoint. $`\mathrm{bad}_S(n)=\operatorname{card}\lbrace s\in S: s\mid n,\ F(n)\ne F(n/s)\rbrace`$ (`badCount`).

Two kinds of families of elements of $`A`$ are used, both for $`\rho\in\lbrace53,23\rbrace`$.

- $`\mathrm{Macro}(c,\tau,Y,\rho)`$ (`MacroFam`): $`S\subset A`$, every $`s\equiv\rho \bmod 54`$, $`Y\le s\le Y^{1+\tau}`$, $`s`$ is $`Y^{1/100}`$-rough, and $`m_S\ge c\tau`$.
  For $`\tau\le 1`$ it is a θ-family at $`Y^{1/100}`$ (`MacroFam.isFam`).
- $`\mathrm{Block}(c,z,\rho)`$ (`BlockFam`): a θ-family at $`z`$ with $`S\subset A`$, every $`s\equiv\rho\bmod 54`$, $`s\ge z^{100}`$, and $`m_S\ge c`$.

The constants are fixed in this order: the tools, then $`\alpha`$ and the constants of sections 4-6 (absolute), then $`\eta\in(0,1/1000]`$, then
the constants called $`C`$ in sections 9-11 (they depend on $`\eta`$ at most), then $`\tau`$, then tolerances, then a lower bound $`N_0`$ for $`N_1`$.
In every lemma the quantifier order is the Lean one: "there is $`C`$" before "for all $`\tau`$" means $`C`$ does not depend on $`\tau`$.
Lemma numbers follow the Lean names and v2. There is no separate Lemma 1: v2's Lemma 1 (every word is $`x\mapsto Qx-c`$ with $`0\lt c\lt Q`$) is the
notion of a valid map in section 4 (`Inp.IsMap`). v2's Lemma 5 (the words in $`6x-3`$, $`6x-4`$) is part of `L6`, hence "Lemmas 5-6".

Some letters are reused across sections; inside one section each has one meaning. $`B=U\setminus A`$ throughout. The pointwise bound
on $`r_S`$ from Lemma 14 is $`r_{\max}`$. $`C`$ is a constant; sets of offsets are $`\mathcal C`$. $`\tau`$ is the scale parameter of a family;
sets of frequencies are $`\mathcal T`$.

## 3. Tools

Standard results, cited and not reproved. Each was proved in Lean (files `Tools/T*.lean`) in the form stated, up to regularity
hypotheses: T7 and T8 also assume that $`\varphi`$, $`\varphi'`$ and $`G`$ have derivatives on $`[a,b]`$ (`HasDerivAt`), T8 assumes $`\varphi''`$ and $`G'`$
continuous on $`[a,b]`$, and T12 assumes $`\Delta\ge0`$. $`C`$ denotes an absolute
constant, $`e(x)=e^{2\pi i x}`$, $`n^{-it}=e^{-it\log n}`$.

**T1 (large sieve)** (`T1_large_sieve`). If $`\gamma_1,\dots,\gamma_R`$ satisfy $`|\gamma_i-\gamma_j-k|\ge\delta\gt0`$ for $`i\ne j`$ and all $`k\in\mathbb Z`$, then
for any $`a_n`$ supported on $`M\le n\lt M+N`$,
```math
\sum_r\Big|\sum_n a_n e(n\gamma_r)\Big|^2\le C\thinspace(N+\delta^{-1})\sum_n|a_n|^2.
```
Montgomery and Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 1, with constant 1. (I did not recheck the theorem number
offline.)

**T2 (Brun-Hooley lower sieve with coefficient bound)** (`T2_brun_hooley`). There are $`c\gt0`$, $`C\ge 1`$, $`K\ge 2`$ such that for all integers
$`K_0\ge K`$ and reals $`z\ge K_0`$, with $`\mathcal P=\prod_{K_0\lt p\le z}p`$ and $`V=\prod_{K_0\lt p\le z}(1-1/p)`$, there are reals $`\lambda^\pm_d`$, $`d\mid\mathcal P`$,
with $`\lambda^\pm_d=0`$ for $`d\gt z^{12}`$, $`|\lambda^+_d|\le 1`$, and

$$\sum_{d\mid (n,\mathcal P)}\lambda^-_d\ \le\ 1_{(n,\mathcal P)=1}\ \le\ \sum_{d\mid(n,\mathcal P)}\lambda^+_d\quad(n\ge 1),\qquad
cV\le\sum_{d\mid\mathcal P}\frac{\lambda^-_d}{d},\qquad \sum_{d\mid\mathcal P}\frac{\lambda^+_d}{d}\le CV,$$
```math
\Big|\sum_{d\mid\mathcal P,\ e\mid d}\frac{\lambda^-_d}{d}\Big|\le \frac{C\thinspace V\thinspace C^{\omega(e)}}{e}\qquad (e\mid\mathcal P).
```

The construction is Hooley's; see Ford and Halberstam, *The Brun-Hooley sieve*, J. Number Theory 81 (2000), 335-350. The Lean proves it
with $`c=7/16`$, $`C=24`$. The last bound is less common, so here is how it comes out of the construction. Write $`x(E)=\prod_{p\in E}1/p`$
and $`\mathrm{cs}(\lambda,E)=\sum_{D\supseteq E}\lambda_D\thinspace x(D)`$ for weights indexed by sets $`D`$ of primes; then
$`\sum_{e\mid d}\lambda_d/d=\mathrm{cs}(\lambda,E)`$ when $`e=\prod_{p\in E}p`$.

*Layers.* Let $`A_{10}`$ be the constant of T10, so $`\sum_{u\lt p\le v}1/p\le\log2+A_{10}/\log u\le 3/4`$ whenever $`K_0\le u\le v\le u^2`$ and
$`K_0\ge e^{20A_{10}}`$. On a set $`T`$ of primes with $`\sum_{p\in T}1/p\le 3/4`$ use the truncated Möbius functions
$`y^+=\mathrm{tr}_b`$, $`y^-=\mathrm{tr}_{b+1}`$, $`\mathrm{tr}_b(D)=\mu(D)1_{|D|\le b}`$, with $`b`$ even. Bonferroni (`bonf`) shows they bracket
$`1_{D=\emptyset}`$; the layer loses $`\mathrm{cs}(y^+,\emptyset)-\mathrm{cs}(y^-,\emptyset)\le\varepsilon\thinspace\mathrm{cs}(y^+,\emptyset)`$ with
$`\varepsilon=4(3/4)^{b+1}/(b+1)!`$; and for nonempty $`F\subset T`$ both $`|\mathrm{cs}(y^+,F)|`$ and $`|\mathrm{cs}(y^+,F)-\mathrm{cs}(y^-,F)|`$ are at most
$`\mathrm{cs}(y^+,\emptyset)\thinspace12^{|F|}x(F)`$ (`layer_tr`). For $`b=2l+2`$ the loss is $`\le(9/32)2^{-l}`$ (`fact_bound`).

*Induction* (`exists_sys`). The claim $`\mathrm{Sys}(n,l)`$: for every $`z`$ with $`1\le z\le K_0^{2^n}`$ there are weights on the primes of $`(K_0,z]`$
with $`|\lambda^+|\le1`$, levels $`z^{4l+8}`$ for $`\lambda^+`$ and $`z^{4l+9}`$ for $`\lambda^-`$, the sieve inequalities, total loss
$`t\le(9/16)2^{-l}`$ in the sense $`(1-t)\thinspace\mathrm{cs}(\lambda^+,\emptyset)\le\mathrm{cs}(\lambda^-,\emptyset)\le V\le\mathrm{cs}(\lambda^+,\emptyset)`$, and
$$|\mathrm{cs}(\lambda^+,E)|\le\mathrm{cs}(\lambda^+,\emptyset)\thinspace12^{|E|}x(E),\qquad|\mathrm{cs}(\lambda^-,E)|\le(1+t)\thinspace\mathrm{cs}(\lambda^+,\emptyset)\thinspace24^{|E|}x(E).$$
We prove $`\mathrm{Sys}(n,l)`$ for all $`l`$ by induction on $`n`$. For $`n=0`$ the prime set is empty. For $`n+1`$, split $`(K_0,z]`$ into the inner part
$`S=(K_0,\sqrt z]`$, covered by $`\mathrm{Sys}(n,l+1)`$ at $`\sqrt z`$, and the top layer $`T=(\max(K_0,\sqrt z),z]`$ with $`b=2l+2`$. Combine them by
(`sys_step`)
```math
\lambda^+=\lambda^+_S\thinspace y^+,\qquad\lambda^-=\lambda^-_S\thinspace y^+-\lambda^+_S\thinspace(y^+-y^-).
```
Coefficient sums factor over the disjoint sets $`S,T`$ (`cs_split`). With $`E=E_S\cup E_T`$,
```math
\mathrm{cs}(\lambda^-,E)=\mathrm{cs}(\lambda^-_S,E_S)\thinspace\mathrm{cs}(y^+,E_T)-\mathrm{cs}(\lambda^+_S,E_S)\big(\mathrm{cs}(y^+,E_T)-\mathrm{cs}(y^-,E_T)\big).
```
If $`E_T\ne\emptyset`$, each term is at most $`(1+t)\thinspace\mathrm{cs}(\lambda^+_S,\emptyset)\thinspace\mathrm{cs}(y^+,\emptyset)\thinspace24^{|E_S|}x(E_S)\thinspace12^{|E_T|}x(E_T)`$, and the sum
of the two is within the target because $`2\cdot12^{|E_T|}\le24^{|E_T|}`$. If $`E_T=\emptyset`$, the first term is at most
$`(1+t)\thinspace\mathrm{cs}(\lambda^+,\emptyset)24^{|E|}x(E)`$ and the second at most $`\varepsilon\thinspace\mathrm{cs}(\lambda^+,\emptyset)12^{|E|}x(E)`$ by the layer loss; the total
is within $`(1+t+\varepsilon)\thinspace\mathrm{cs}(\lambda^+,\emptyset)24^{|E|}x(E)`$. The new loss is $`t+\varepsilon\le(9/16)2^{-l-1}+(9/32)2^{-l}=(9/16)2^{-l}`$, and
the levels come out right. At depth $`l+1`$ the inner levels are $`(\sqrt z)^{4l+12}=z^{2l+6}`$ and $`(\sqrt z)^{4l+13}`$, so
$`\lambda^+`$ has level $`z^{2l+6}z^{b}=z^{4l+8}`$, and both pieces of $`\lambda^-`$ have level at most $`\max(z^{2l+6.5}z^{b},z^{2l+6}z^{b+1})=z^{4l+9}`$.

T2 is $`\mathrm{Sys}(n,0)`$ for $`n`$ large: the level is $`z^9\le z^{12}`$, the loss is at most $`9/16`$, so
$`\mathrm{cs}(\lambda^-,\emptyset)\ge(7/16)\thinspace\mathrm{cs}(\lambda^+,\emptyset)\ge(7/16)V`$, $`\mathrm{cs}(\lambda^+,\emptyset)\le(16/7)V`$, and the coefficient bound is (c)
with $`C=24`$.

**T3 (rough numbers in intervals)** (`T3_rough_interval`). For $`2\le z\le y`$ and $`x\ge 0`$, the number of $`z`$-rough integers in $`(x,x+y]`$ is at most
$`Cy/\log z`$.
*Proof.* If $`z\lt K^{24}`$, with $`K`$ from T2, the count is at most $`y+1\le 2y\le 48\log K\cdot y/\log z`$. Otherwise sift by the primes of
$`(K,w]`$ with $`w=z^{1/24}\ge K`$; $`z`$-rough integers are coprime to them. By T2 the count is at most
$`\sum_d\lambda^+_d\operatorname{card}\lbrace n\in(x,x+y]: d\mid n\rbrace\le y\sum_d\lambda^+_d/d+\operatorname{card}\lbrace d\le w^{12}\rbrace\le Cy\log K/\log w+z^{1/2}`$, using $`|\lambda^+_d|\le 1`$, and
$`z^{1/2}\le Cy/\log z`$. The exponent $`1/24`$ is needed: at level $`w^{12}=z^{1/2}`$ the error term is $`z^{1/2}`$, not $`z`$. ∎

**T4 (mean value)** (`T4_mean_value`). If $`a_n`$ is supported on $`[N,16N]`$, $`N\ge 1`$, $`T\ge 0`$, then
$`\int_{-T}^T|\sum a_nn^{-it}|^2dt\le C(T+N)\sum|a_n|^2`$. Montgomery and Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974),
Corollary 3 ($`\int_0^T=\sum|a_n|^2(T+O(n))`$).

**T5 (discrete mean value)** (`T5_discrete_mean_value`). Same $`a_n`$, $`T\ge 1`$, and $`t_1,\dots,t_R\in[-T,T]`$ with $`|t_i-t_j|\ge 1`$ for $`i\ne j`$:
$`\sum_r|\sum a_nn^{-it_r}|^2\le C(T+N)\log(2N)\sum|a_n|^2`$. From T4 applied to $`D`$ and $`D'`$ (coefficients $`a_n\log n`$) and
$`|D(t_r)|^2\le\int_{|t-t_r|\le 1/2}(|D|^2+2|DD'|)`$ (Gallagher's Sobolev step).

**T6 (Gallagher)** (`T6_gallagher`). For finitely supported $`a_n`$ on $`n\ge 1`$ and $`T\gt0`$,
```math
\int_{-T}^T\Big|\sum_n a_nn^{-it}\Big|^2dt\le CT^2\int_0^\infty\Big|\sum_{y\lt n\le e^{1/T}y}a_n\Big|^2\frac{dy}{y}.
```
Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), Lemma 1, with frequencies $`\log n`$ and $`y=e^x`$.
Gallagher writes the lemma for $`e(\nu t)`$; with $`n^{-it}=e(-t\log n/2\pi)`$ his window has length $`4\pi^2/T`$ in $`\log n`$, not $`1/T`$. Split each
window $`(y,e^{4\pi^2/T}y]`$ into $`\lceil4\pi^2\rceil`$ consecutive windows of length at most $`1/T`$ in $`\log n`$ and apply Cauchy-Schwarz; after the
change of variable $`y\mapsto e^{j/T}y`$ this gives the $`1/T`$ form with a larger constant.

**T7 (second derivative test, sums)** (`T7_second_derivative_sum`). Let $`0\le a\le b`$, $`0\lt\lambda\le 1`$, $`h\ge 1`$, $`\lambda\le\varphi''\le h\lambda`$ on
$`[a,b]`$, $`|G|\le G_0`$, $`|G'|\le G_1`$ there. Then
```math
\Big|\sum_{a\lt n\le b}G(n)e(\varphi(n))\Big|\le Ch\thinspace(G_0+G_1(b-a))\big((b-a)\lambda^{1/2}+\lambda^{-1/2}\big).
```
Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Theorem 5.9, and partial summation. Titchmarsh assumes $`b\ge a+1`$, which
short intervals violate; T7 drops it and assumes $`\lambda\le1`$ instead. That hypothesis is necessary (v2 omitted it).

**T8 (second derivative test, integrals)** (`T8_second_derivative_integral`). If $`\varphi''\ge\lambda\gt0`$ on $`[a,b]`$ and $`G`$ is as in T7,
$`|\int_a^bG\thinspace e^{i\varphi}|\le C(G_0+G_1(b-a))\lambda^{-1/2}`$. Titchmarsh, Lemma 4.4, and integration by parts against $`G`$.

**T9 (Euler-Maclaurin)** (`T9_euler_maclaurin`). For $`h\in C^2`$ with compact support, $`|\sum_{n\in\mathbb Z}h(n)-\int h|\le\int|h''|`$.

**T10 (Mertens)** (`T10_mertens`, `T10_mertens_prod`). For $`2\le u\le v`$: $`|\sum_{u\lt p\le v}1/p-\log(\log v/\log u)|\le C/\log u`$, and
$`\prod_{u\lt p\le v}(1-1/p)^{-1}\le C\log v/\log u`$, $`\prod_{u\lt p\le v}(1-1/p)\le C\log u/\log v`$. Hardy and Wright, Theorems 427 and 429.

**T11 (Fejér kernel, Plancherel)** (`T11_fourier_tri`, `T11_fejer`, `T11_sinc`, `T11_plancherel`). With $`\psi_Q(u)=Q\max(0,1-Q|u|)`$:
$`\int\psi_Q(x)e^{-itx}dx=\mathrm{sinc}^2(t/2Q)`$, $`0\le 1-\mathrm{sinc}^2(x/2)\le\min(1,|x|)`$, and $`\int|\hat u|^2=2\pi\int|u|^2`$ for continuous
compactly supported $`u`$.

**T12 (duality)** (`T12_duality`). If $`\sum_{r'}|\langle v_r,v_{r'}\rangle|\le\Delta`$ for every $`r`$, then $`\sum_r|\langle b,v_r\rangle|^2\le\Delta\Vert b\Vert^2`$.
(Expand $`\Vert\sum_r c_rv_r\Vert^2`$ and use Schur's test; one line.)

## 4. The input

Idea from Korsky, arXiv 2608.07910 (interval coding by $`T_a(x)=ax-1`$ with feedback on prime exponents). The partition, control, potential
and stopping argument below are different and give the full statement for every large exponent. Lean: `E424/Input`. The finite data are
the integers in `Inp.Utab` (also `docs/input-certificate.py` in the public repository), checked exactly by `Inp.cert`.

$`q=2^{24}\thinspace3^{27}\thinspace5^{12}\thinspace7^2`$. The *letters* are $`2,3,5,9,14`$, all in $`A`$ ($`5=2\cdot3-1`$, $`9=2\cdot5-1`$, $`14=3\cdot5-1`$).

**Theorem I** (`Inp.exists_dense`, `Inp.extend`, `Inp.slope_ge`). There are $`\kappa\in(0,1]`$ and an integer $`m_0\ge 1`$ such that for every
$`m\ge 0`$ and $`n=m+m_0`$ there is a set $`\mathcal C`$ of at least $`\kappa q^n`$ integers $`0\lt c\lt q^n`$ with $`q^nx-c\in A`$ for all $`x\in A`$, $`x\gt14`$.

**Corollary** (`Inp.inputK`). There are $`\kappa\in(0,1]`$ and $`K`$ such that for every $`M\gt0`$ some $`n\in[M,M+K]`$ has such a set $`\mathcal C`$.
(Take $`K=m_0`$ and $`n=M+m_0`$.) This weaker form is the one the later sections use.

**Valid maps** (`Inp.IsMap`). $`(Q,c)`$ is valid if $`c\lt Q`$ and $`x\in A`$, $`x\gt14`$ imply $`Qx-c\in A`$ and $`Qx-c\gt14`$. $`(1,0)`$ is valid. If $`(Q,c)`$ is valid
and $`a`$ is a letter then $`(aQ,ac+1)`$ is valid (`IsMap.step`): $`aQx-(ac+1)=a(Qx-c)-1`$, and $`Qx-c\gt14\ge a`$ makes the two factors distinct. In
particular words in the letters map $`A\cap(14,\infty)`$ into $`A`$ (Lemma 2, `L2`).

**Nodes.** A node is $`(\nu,N)`$ with $`\nu=(e_2,e_3,e_5,e_7)\in\mathbb N^4`$ and $`N\in\mathbb N`$, with slope $`S(\nu)=2^{e_2}3^{e_3}5^{e_5}7^{e_7}`$, clock
$`\Omega(\nu)=e_2+e_3+e_5+e_7`$, state $`j=N\bmod 36`$, and map $`x\mapsto S(\nu)x-\lfloor N/36\rfloor`$. States $`3,\dots,35`$ are *alive*. Imbalances:

```math
h_1=2e_2-2e_3+2e_5-9e_7,\qquad h_2=e_2-2e_3+e_5+9e_7,\qquad h_3=e_2-2e_5 ,
```

all zero at $`(24,27,12,2)`$. The letter $`a(\nu,j)`$ (`Inp.act`):

| $`j`$ | 3-4 | 5-7 | 8-12 | 13 | 14-19 | 20 | 21 | 22 | 23 | 24-35 |
|---|---|---|---|---|---|---|---|---|---|---|
| letter | 14 | 9 | 5 | 3 if $`h_1\gt0`$, else 5 | 3 | 3 if $`h_2\gt0`$, else 2 | 3 | 2 | 2 if $`h_3\gt0`$, else 3 | 2 |

The children of an alive node with letter $`a`$ are $`(\nu\cdot a,\ aN+r)`$, $`0\le r\lt a`$, where $`\nu\cdot a`$ adds the exponents of $`a`$.

**Lemma I.1** (`Inp.act_range`, `child_mod`, `child_isMap`). For alive $`j`$ and its letter $`a`$: $`39\le aj`$ and $`aj+a\le 72`$. Hence the children are
alive, $`\lfloor (aN+r)/36\rfloor=a\lfloor N/36\rfloor+1`$, and children of valid nodes are valid. (Finite check.)

**The stopped tree** (`Inp.leaves`). Fix $`L`$. Starting from the root $`((0,0,0,0),3)`$, subdivide every node with $`\Omega\lt L`$. Letters have $`\Omega=1`$
or $`2`$, so every leaf has $`\Omega\in\lbrace L,L+1\rbrace`$ (`leaves_om`). Leaves under different children of a node are different (`leaves_disj`), all leaves
are alive and valid (`leaves_valid`), and $`\sum_{\text{leaves}}S(\nu')^{-1}=1`$ (`mass`, induction: each of the $`a`$ children carries $`1/a`$).

**Potential.** $`\zeta=51/50`$, $`\lambda_*=2499/2500`$, $`g_0,\dots,g_5=h_1,-h_1,h_2,-h_2,h_3,-h_3`$, integers $`U_i(j)\in[3000,5000]`$ for alive $`j`$
(`Inp.U`), and $`\Phi(\nu,N)=\sum_i\zeta^{g_i(\nu)}U_i(N\bmod 36)`$ (`Inp.V`).

**Certificate** (`Inp.cert`, finite check). Let $`\delta_i(a)`$ be the increment of $`g_i`$ under letter $`a`$ ($`|\delta|\le 10`$). For each $`i`$,
alive $`j`$, and each letter $`a`$ that state $`j`$ can use when $`g_i\gt0`$ (for the control state of $`g_i`$ that is one letter; for the other two
control states both count):
```math
\sum_{r\lt a}U_i(aj-36+r)\thinspace\zeta^{\delta_i(a)}\le a\thinspace\lambda_*^{\Omega(a)}\thinspace U_i(j).
```

**Lemma I.2 (drift)** (`Inp.drift`). With $`c_0=6\cdot5000\cdot \zeta^{10}`$, an alive node with letter $`a`$ has
$`\sum_{r\lt a}\Phi(\text{child}_r)\le a(\lambda_*^{\Omega(a)}\Phi(\nu,N)+c_0)`$.
*Proof.* Term by term in $`i`$. If $`g_i\gt0`$ the certificate applies. If $`g_i\le 0`$, each child has $`\zeta^{g_i}\le \zeta^{10}`$ and $`U\le 5000`$. ∎

The three controls are separate: the inequality for $`\pm h_1`$ holds whatever letters states 20 and 23 use, and likewise for $`h_2,h_3`$.

**Lemma I.3** (`Inp.vmass`, `Inp.vbound`). $`\sum_{\text{leaves}}S(\nu')^{-1}\Phi(\text{leaf})\le\Phi_0:=\Phi(0,3)+c_0/(1-\lambda_*)+1`$ for every $`L`$.
*Proof.* For a node $`(\nu,N)`$ put $`m=\max(L-\Omega(\nu),0)`$. We show by induction on $`m`$ that the leaves below it satisfy
```math
\sum_{\text{leaves }\nu'\text{ below}}\frac{S(\nu)}{S(\nu')}\thinspace\Phi(\text{leaf})\le\lambda_*^m\thinspace\Phi(\nu,N)+c_0\sum_{i\lt m}\lambda_*^i .
```
If $`m=0`$ the node is a leaf (this covers the leaves with $`\Omega=L+1`$) and both sides are $`\Phi(\nu,N)`$. If $`m\ge1`$, the node has $`\Omega\lt L`$
and is subdivided with some letter $`a`$. Each child has $`m'=\max(L-\Omega-\Omega(a),0)`$, so $`m'\le m-1`$ and $`m'+\Omega(a)\ge m`$. Each child
carries relative mass $`1/a`$, so by the induction hypothesis and Lemma I.2 the left side is at most
```math
\lambda_*^{m'}\big(\lambda_*^{\Omega(a)}\Phi(\nu,N)+c_0\big)+c_0\sum_{i\lt m'}\lambda_*^i\le\lambda_*^{m}\Phi(\nu,N)+c_0\sum_{i\le m'}\lambda_*^i\le\lambda_*^{m}\Phi(\nu,N)+c_0\sum_{i\lt m}\lambda_*^i .
```
At the root $`S=1`$, which gives the claim. ∎

**Lemma I.4** (`Inp.near_of_g`). $`195\thinspace\nu=\Omega\thinspace(72,81,36,6)+h_1(22,-24,11,-9)+h_2(14,-33,7,12)+h_3(65,0,-65,0)`$. So if
$`65m\le\Omega\le 65m+1`$ and $`|h_i|\le R`$, then every coordinate of $`\nu`$ is within $`R+1`$ of $`m(24,27,12,2)`$.

*Proof of Theorem I.* Take $`L=65m`$. By Markov and Lemma I.3 the leaves with $`\Phi\le 2\Phi_0`$ carry mass at least $`1/2`$. On them
$`\zeta^{\pm h_i}\le 2\Phi_0`$, so $`|h_i|\le R`$ with $`R`$ independent of $`m`$, and by Lemma I.4 they have at most $`P=(2m_0+1)^4`$ different $`\nu`$,
$`m_0=R+1`$ (`Inp.exists_dense`). Some $`\nu`$ carries mass at least
$`1/(2P)`$, hence at least $`S(\nu)/(2P)`$ leaves, with distinct $`N`$; at most 36 share $`\lfloor N/36\rfloor`$, so there are at least $`S(\nu)/(72P)`$ distinct
offsets $`c`$, each with $`(S(\nu),c)`$ valid. Now append to all of them the same word $`14^{d_7}2^{d_2}3^{d_3}5^{d_5}`$ with $`n=m+m_0`$,
$`d_7=2n-e_7`$, $`d_2=24n-e_2-d_7`$, $`d_3=27n-e_3`$, $`d_5=12n-e_5`$, all $`\ge 0`$ and $`d_5\gt0`$ (`Inp.extend`). The slope becomes $`q^n`$, the offsets
change by a fixed injective affine map and become positive, and validity is kept by `IsMap.step`. Since $`q^n\le q^{m_0}210^{m_0}S(\nu)`$ (`slope_ge`),
$`\kappa=1/(72Pq^{m_0}210^{m_0})`$ works. ∎

**Lemma 3** (`Inp.lower_density`, `L3`; `L3_top`; `L3_log`). There are $`\alpha\in(0,1]`$ and $`x_0\ge 1`$ with $`|A\cap(0,x]|\ge\alpha x`$ and
$`|A\cap(\alpha x/2,x]|\ge\alpha x/2`$ for $`x\ge x_0`$, and (with another $`\alpha`$) $`\Sigma_{(u,v]}1_A\ge\alpha\log(v/u)-1`$ for $`x_0\le u\le v`$.
*Proof.* Pick $`t`$ with $`17q^{t+K}\le x\lt17q^{t+K+1}`$ and $`n\in[t,t+K]`$ from the Corollary; the $`17q^n-c`$, $`c\in\mathcal C`$, are distinct elements of $`A`$ below
$`x`$, at least $`\kappa q^n\ge\kappa x/(17q^{K+1})`$ of them. The second claim subtracts $`\alpha x/2`$; the third is partial summation. ∎

**Lemma 4** (`A_subset_U`, `L4`, `mem_U_iff_of_mod`, `mem_84`). $`A\subset U`$ (induction: $`a,b\not\equiv1`$ gives $`ab\not\equiv 2`$). If $`s\in A`$,
$`y\in U`$, $`s\ne y`$, then $`f(sy-1)\le f(y)`$. If $`s\equiv 2\bmod 3`$ and $`y\ge 1`$ then $`sy-1\in U\iff y\in U`$. $`84=5\cdot17-1\in A`$.

## 5. Rough elements of A

**Lemmas 5-6** (`L6`). Let $`P\ge 1`$ be coprime to 6. There is $`k\ge 2`$ such that for $`r\in\lbrace0,8\rbrace`$ there are offsets $`o(i)\lt6^k`$ ($`i\ge 0`$) with
$`6^kx-o(x\bmod P)\in A`$ for $`x\in A`$, $`x\gt14`$, and for every $`x\ge 1`$: $`P\mid 6^kx-o(x\bmod P)`$ and $`6^kx-o(x\bmod P)\equiv r\bmod 9`$.
*Proof.* $`U_1=T_2T_3: x\mapsto 6x-3`$ and $`V_1=T_3T_2: x\mapsto 6x-4`$. A word of $`k`$ blocks with digit $`c_e\in\lbrace3,4\rbrace`$ at exponent $`e`$ (exponent 0
outermost) is $`x\mapsto 6^kx-\sum_ec_e6^e`$ (`L6word_evalInt`). Modulo 9 only $`c_0,c_1`$ matter: $`(c_0,c_1)=(3,4)`$ gives $`0`$, $`(4,4)`$ gives $`8`$.
Take $`k=P\varphi(P)+2`$ and put $`V_1`$ at $`t`$ of the exponents $`2+m\varphi(P)`$, $`0\le m\lt P`$, and $`U_1`$ at the others. Since
$`6^{2+m\varphi(P)}\equiv 36\bmod P`$, the offset is $`\text{base}+36t`$ mod $`P`$, and since 36 is a unit mod $`P`$ some $`t\lt P`$ makes it $`\equiv 6^ki`$, so
the word sends $`x\equiv i`$ to a multiple of $`P`$. The offset is below $`6^k`$ (`L6off_lt`). Membership in $`A`$ is Lemma 2. ∎

**Lemma 7** (`L7`, `sfun_bounds`, `sfun_injOn`). With $`k,o`$ from Lemma 6 and $`s(x)=84(6^kx-o(x\bmod P))-1`$: for $`\rho\in\lbrace53,23\rbrace`$ (from $`r=0,8`$),
$`s(x)\in A`$ for $`x\in A`$, $`x\gt14`$; for $`x\ge 1`$, $`s(x)\equiv\rho\bmod 54`$, $`84P\mid s(x)+1`$, $`84\cdot6^k(x-1)\le s(x)\lt84\cdot 6^kx`$; and $`s`$ is injective
on $`x\ge 1`$. (Membership: $`84\in A`$ and $`6^kx-o\gt84`$. Class: $`84w-1\bmod 54`$ depends on $`w\bmod 9`$ and equals 53, 23 for $`w\equiv 0,8`$.)

**Lemma 8 (bilinear large sieve)** (`L8`). There is $`C`$ such that the following holds. Let $`P`$ be squarefree, coprime to 6, $`35\mid P`$; let $`k\ge0`$ and
$`o:\mathbb N\to\mathbb N`$ be any functions with $`o(i)\lt6^k`$ (not only those of Lemma 6), and $`s(x)=84(6^kx-o(x\bmod P))-1`$; $`n\ge 1`$, $`Q=q^n`$; $`\alpha,\kappa\gt0`$, $`Z\ge 1`$; $`\mathcal Z\subset[1,Z]`$ with $`|\mathcal Z|\ge\alpha Z/2`$; $`\mathcal C\subset(0,Q)`$ with
$`|\mathcal C|\ge\kappa Q`$. Then there is $`w:\mathbb N\to\mathbb R`$ with
```math
N_d:=\operatorname{card}\lbrace(v,c)\in\mathcal Z\times\mathcal C:\ d\mid s(Qv-c)\rbrace=\frac1d\Big(|\mathcal Z||\mathcal C|+\sum_{e\mid d,\ e\gt1}w(e)\Big)\qquad(d\ge1,\ (d,6P)=1),
```
and for every integer $`E\ge 1`$ with $`4E^2P\le\min(Q,Z)`$,
```math
\sum_{E\lt e\le 2E,\ (e,6P)=1}|w(e)|\le\sqrt{C/(\alpha\kappa)}\ |\mathcal Z||\mathcal C| .
```
*Proof.* Orthogonality and grouping $`\xi/d`$ by reduced denominator give $`dN_d=\sum_{e\mid d}w(e)`$ with
$`w(e)=\mathrm{Re}\sum^*_{\xi\bmod e}\sum_{(v,c)}e(\xi s(Qv-c)/e)`$ and $`w(1)=|\mathcal Z||\mathcal C|`$. With $`u=84\cdot 6^k`$ (`ee_sfun`),
```math
e\Big(\frac{\xi s(x)}{e}\Big)=\phi_\xi(x\bmod P)\thinspace e\Big(\frac{u\xi x}{e}\Big),\qquad |\phi_\xi|=1 .
```
Expanding $`i\mapsto\phi_\xi(i)`$ in additive characters mod $`P`$ (coefficients of modulus at most 1) gives (`bilinear_le`)
```math
\Big|\sum_{(v,c)}e(\xi s(Qv-c)/e)\Big|\le\sum_{a\bmod P}|\hat{\mathcal Z}(Q\gamma)|\thinspace|\hat{\mathcal C}(\gamma)|,\qquad \gamma=\frac{u\xi}{e}+\frac aP,\quad \hat S(\gamma)=\sum_{m\in S}e(m\gamma).
```
For $`(e,6P)=1`$ the points $`\gamma`$ over $`E\lt e\le 2E`$, $`\xi`$ reduced mod $`e`$, $`a\bmod P`$ are distinct mod 1 and $`1/(4E^2P)`$-separated (`points_sep`, since
$`(u,e)=1`$). T1 gives $`\sum|\hat{\mathcal C}(\gamma)|^2\le C_1(Q+4E^2P)|\mathcal C|\le 2C_1Q|\mathcal C|`$. Write $`P=35P'`$, $`Q=35Q'`$; then
$`Q\gamma\equiv Qu\xi/e+Q'a/P'`$ mod 1, so the points $`Q\gamma`$ are the points $`Qu\xi/e+Q'a'/P'`$, each taken 35 times. They are
$`1/(4E^2P')`$-separated because $`(Qu,e)=(Q',P')=1`$, and T1 gives $`\sum|\hat{\mathcal Z}(Q\gamma)|^2\le 35C_1(Z+1+4E^2P')|\mathcal Z|\le 105C_1Z|\mathcal Z|`$.
Cauchy-Schwarz over $`(e,\xi,a)`$ and $`Z\le 2|\mathcal Z|/\alpha`$, $`Q\le|\mathcal C|/\kappa`$ give the claim with $`C=420C_1^2`$. ∎

**Lemma 9 (sieve)** (`L9`). There are $`0\lt a\le 1\le b`$, $`a\lt b`$, $`c\gt0`$, $`X_0\gt1`$ such that for $`X\ge X_0`$ and $`\rho\in\lbrace53,23\rbrace`$,
$$\operatorname{card}\lbrace s\in A\cap(aX,bX]:\ s\equiv\rho\bmod 54,\ s\ \text{is}\ X^{1/100}\text{-rough}\rbrace\ \ge\ cX/\log X .$$
*Proof.* Fix $`\kappa,K`$ from the Corollary, $`\alpha`$ from Lemma 3, $`c_2,C_2,K_T`$ from T2 ($`c,C,K`$ there), $`C_8`$ from Lemma 8, and
$`C_{10}`$ from T10 (the constant in $`\prod_{u\lt p\le v}(1-1/p)^{-1}\le C_{10}\log v/\log u`$). Choose $`K_0\ge\max(K_T,7,C_2^4)`$ with
$`C_2\sqrt{C_8/(\alpha\kappa)}(1-2^{-3/4})^{-1}(K_0/2)^{-3/4}\le c_2/2`$, then $`P=\prod_{4\lt p\le K_0}p`$ (squarefree, coprime to 6, $`35\mid P`$), $`k`$ from Lemma 7,
$`g=6^k`$, $`a=\min(1,10g\alpha)`$, $`b=84g`$. For $`X`$ large put $`z=X^{1/100}`$, pick a good exponent with $`Q=q^n\in[X^{1/3},X^{2/3}]`$ (possible as
$`X^{1/3}\ge q^{K+1}`$), $`Z=X/Q`$, $`\mathcal Z=A\cap(\alpha Z/2,Z]`$, $`\mathcal C`$ from the Corollary. Each $`x=Qv-c`$ ($`v\in\mathcal Z`$, $`c\in\mathcal C`$) is in $`A`$, exceeds 14, and
determines $`(v,c)`$; so $`s(x)\in A`$, $`s(x)\equiv\rho`$, $`s(x)\in(aX,bX]`$, and the map $`(v,c)\mapsto s(Qv-c)`$ is injective. Since $`84P\mid s+1`$, $`s`$ has no prime factor
$`\le K_0`$, so $`s`$ is $`z`$-rough as soon as $`(s,\mathcal P)=1`$, $`\mathcal P=\prod_{K_0\lt p\le z}p`$. By T2 and Lemma 8, with $`\Pi=|\mathcal Z||\mathcal C|\ge\alpha\kappa X/2`$,
```math
\operatorname{card}\lbrace(v,c): (s,\mathcal P)=1\rbrace\ge\sum_{d\mid\mathcal P}\lambda^-_dN_d=\Pi\sum_d\frac{\lambda^-_d}{d}+\sum_{e\mid\mathcal P,\ e\gt1}w(e)\sum_{d\mid\mathcal P,\ e\mid d}\frac{\lambda^-_d}{d}.
```
Every $`e\gt1`$ dividing $`\mathcal P`$ has all prime factors above $`K_0\ge C_2^4`$, so $`C_2^{\omega(e)}\le e^{1/4}`$ and $`e\gt K_0`$; also $`e\le z^{12}=X^{0.12}`$, so
$`4E^2P\le X^{1/3}\le\min(Q,Z)`$ on the relevant dyadic ranges. Summing Lemma 8 over dyadic $`E\ge K_0/2`$ bounds the second term by
$`\Pi V\cdot C_2\sqrt{C_8/(\alpha\kappa)}(1-2^{-3/4})^{-1}(K_0/2)^{-3/4}\le\Pi Vc_2/2`$. So the count is $`\ge\Pi Vc_2/2`$, and
$`V\ge\log K_0/(C_{10}\log z)`$ by T10. This gives $`c=25c_2\alpha\kappa\log K_0/C_{10}`$. ∎

**Lemma 10 (macroscopic family)** (`L10`). There is $`c_{10}\gt0`$ such that for every $`\tau\in(0,1]`$ there is $`Y_0`$ with: for $`Y\ge Y_0`$ and
$`\rho\in\lbrace53,23\rbrace`$ there is $`S`$ with $`\mathrm{Macro}(c_{10},\tau,Y,\rho)`$.
*Proof.* With $`a,b,c`$ from Lemma 9, $`r=b/a`$, $`n=\lfloor\tau\log Y/\log r\rfloor`$, $`X_i=(Y/a)r^i`$ for $`i\lt n`$. The ranges $`(aX_i,bX_i]=(Yr^i,Yr^{i+1}]`$ are
disjoint and lie in $`(Y,Y^{1+\tau}]`$; since $`X_i\ge Y`$, the elements are $`Y^{1/100}`$-rough. Each range contributes mass at least
$`c/(b\log X_i)\ge c/(2b\log Y)`$, and $`n\ge\tau\log Y/(2\log r)`$. ∎ (Starting at $`Y/a\ge Y`$ gives roughness $`Y^{1/100}`$ directly.)

**Lemma 11 (block)** (`L11`). There are $`c_{11}\gt0`$ and $`z_0`$ such that for $`z\ge z_0`$ and $`\rho`$ there is $`S`$ with $`\mathrm{Block}(c_{11},z,\rho)`$
(Lemma 10 with $`Y=z^{100}`$, $`\tau=1`$). The proof gives $`c_{11}=c_{10}`$, but the statement only says $`c_{11}`$ exists, so later proofs that
need both take $`\min(c_{10},c_{11})`$.

In later statements $`c_S\gt0`$ is a free parameter, the mass constant of whatever family is given.

**Lemma 12** (`L12_lcm4`, `L12_mass`, `L12_gcd`, `L12_short`). There is $`C`$ such that for every θ-family $`S`$ at $`z\ge 2`$:
```math
\sum_{s_1,\dots,s_4\in S}\frac1{\mathrm{lcm}(s_1,\dots,s_4)}\le C,\qquad m_S\le C,\qquad \sum_{s,s'\in S}\frac{\gcd(s,s')}{ss'}\le C,
```
and for $`x\gt0`$, $`l\gt0`$ with $`xl\ge z`$: $`\sum_{s\in S,\ x\lt s\le x(1+l)}1/s\le Cl/\log z`$.
*Proof.* Each $`s`$ has fewer than $`200`$ prime factors (all exceed $`z`$, $`s\le z^{200}`$). Group 4-tuples by $`L=\mathrm{lcm}`$, a $`z`$-rough integer
$`\le z^{800}`$ with $`\Omega(L)\le 800`$; each $`s_i`$ divides $`L`$, so at most $`2^{3200}`$ tuples share $`L`$, and $`\sum_L1/L\le\prod_{z\lt p\le z^{800}}(1-1/p)^{-1}\le C`$
by T10. The mass and gcd sums are special cases ($`\gcd/(ss')=1/\mathrm{lcm}`$). The short sum is $`x^{-1}`$ times the number of $`z`$-rough integers in
an interval of length $`xl\ge z`$, bounded by T3. ∎

## 6. Divisor statistics on windows

Here $`W`$ is any window with $`1\le N_1\le N_2`$ (Lemma 13 needs only $`N_1\gt0`$); the statements are un-normalised and need no residue class.

**Lemma 13** (`L13`, `sum_one_le`). For $`D\ge 1`$ and any $`r`$: $`\big|\sum_{n\in W,\ n\equiv r(D)}1/n-|W|/D\big|\le 1/N_1`$.
(Compare the sum with $`D^{-1}\int dx/x`$ term by term; only the two ends contribute.)

**Lemma 14** (`L14`, `L14_pointwise`). There is $`C`$ with $`\Sigma_W r_S^4\le C|W|+|S|^4/N_1`$ for every θ-family $`S`$ at $`z\ge 2`$.
And if every $`s\in S`$ is $`z`$-rough, $`z\ge 2`$, $`1\le n\le z^k`$, then $`r_S(n)\le 2^k`$.
(Expand $`r_S^4=\sum_{s_1..s_4}1[\mathrm{lcm}\mid n]`$, apply Lemma 13 and Lemma 12. The pointwise bound: $`n`$ has fewer than $`k`$ prime factors above $`z`$.)

**Lemma 15 (smoothed Turán-Kubilius)** (`L15`). There is $`C`$ such that for $`J`$ blocks $`T`$, $`H\ge 1`$ and $`h_1\in\lbrace1,54\rbrace`$,
```math
\Sigma_W\Big(\frac1H\sum_{i=1}^Hr_T(n+h_1i)-m_T\Big)^2\le\frac{CJ}{H}|W|+\frac{4|T|^2}{N_1}.
```
*Proof.* Expand the square. For $`s,s'\in T`$ with $`g=\gcd(s,s')`$ the condition $`s\mid n+h_1i`$, $`s'\mid n+h_1i'`$ is one class mod $`\mathrm{lcm}(s,s')`$ if
$`g\mid i-i'`$ (all prime factors of $`s`$ exceed 3, so $`(g,h_1)=1`$) and empty otherwise. Lemma 13 turns each term into $`|W|/\mathrm{lcm}`$ up to
$`1/N_1`$; the total error is at most $`4|T|^2/N_1`$. If $`g=1`$ every pair $`(i,i')`$ is admissible and the main terms cancel exactly against
$`m_T^2`$. If $`g\gt1`$, then $`s,s'`$ lie in one block, and the fraction of admissible pairs is at most $`1/g+1/H`$, leaving
$`H^{-1}\sum_j\sum_{s,s'\in S_j}\gcd(s,s')/(ss')\le CJ/H`$ by Lemma 12. ∎

**Lemma 16 (fourth moment over blocks)** (`L16`, from `L16_dev`). There is $`C`$ with $`\Sigma_W(r_T-m_T)^4\le CJ^2|W|+16|T|^4/N_1`$ for $`J`$ blocks $`T`$.
*Proof.* $`(r_T-m_T)^4=\sum_{s_1..s_4}\prod_i(1[s_i\mid n]-1/s_i)`$. Expanding the product and applying Lemma 13 to each $`1[\mathrm{lcm}_I\mid n]`$ gives
$`|W|\thinspace G(s)`$ up to $`16/N_1`$, where $`G(s)=\sum_I\prod_{k\notin I}(-1/s_k)/\mathrm{lcm}_I`$ satisfies $`|G(s)|\le 16/\mathrm{lcm}(s_1..s_4)`$
(`Gt_abs_le`) and $`G(s)=0`$ if some $`s_i`$ is coprime to the other three (`Gt_eq_zero`: pair $`I`$ with $`I\cup\lbrace i\rbrace`$). Elements of different blocks
are coprime, so a nonzero term has its indices paired inside blocks (`Gt_pair`). Pairs of same-block pairs contribute at most
$`J^2(C_4+C_G^2)`$ with $`C_4,C_G`$ from Lemma 12 (`Pset_sum_le`); the three pairings give the factor 3. ∎

**Lemma 17 (window calculus)** (`L17_dilate`, `L17_family`, `L17_div`, `L17_shift`, `L17_mul`). For $`s\ge 1`$, $`c\ge 1`$, $`0\le G\le 1`$, with
$`c`$ an integer in the last inequality:
```math
\Sigma_W\big[1_{s\mid n}G(n/s)\big]=\frac1s\Sigma_{W/s}G,\qquad \Sigma_W\sum_{s\in S,\ s\mid n}G_s(n/s)=\sum_{s\in S}\frac1s\Sigma_{W/s}G_s,
```
```math
|\Sigma_{W/c}G-\Sigma_WG|\le\log c+c/N_1,\qquad|\Sigma_W G(\cdot+h)-\Sigma_WG|\le 4hM/N_1\ (|G|\le M),\qquad \Sigma_WG(c\thinspace\cdot)\le c(\Sigma_WG+\log c+1/N_1).
```
The first two are exact (this is why windows are normalised by $`|W|`$).

**Window calculus on $`\mathcal W_\eta`$** (`Calc`: `dilate_le_edge`, `E_div_le`, `E_mul_le`, `mu_mul_le`, `E_family_le`, `E_shift_le`, `small_le_edge`).
For every $`\eta\gt0`$ there is $`N_0`$ such that for $`W\in\mathcal W_\eta(N_0)`$, $`1\le c\le\exp\sqrt{\log N_1}`$, $`0\le G\le 1`$, and $`S`$ with
$`1\le s\le\exp\sqrt{\log N_1}`$:
```math
|E_{W/c}G-E_WG|\le\mathrm{edge}(W),\qquad E_WG(c\thinspace\cdot)\le c(E_WG+\mathrm{edge}),\qquad\Big|E_W\sum_{s\in S,\ s\mid n}G(n/s)-m_SE_WG\Big|\le m_S\thinspace\mathrm{edge},
```
and $`|E_WG(\cdot+k)-E_WG|\le 4kM/(N_1|W|)`$, with $`4/(N_1|W|)\le\mathrm{edge}`$. (From Lemma 17 and $`\sqrt{\log N_1}/(\eta\log N_1)\le(\log N_1)^{-1/3}`$.)

## 7. Rigidity on a window

**The blocks** (`exists_rig`, `RigHyp`). There is an absolute $`K\ge1`$ such that for every $`\eta\gt0`$ there is $`N_0`$ with: every $`W\in\mathcal W_\eta(N_0)`$
has $`J\ge3`$ and sets $`T_{53},T_{23}`$ with $`J\le K\log\log N_1`$, $`\log\log N_1\le KJ`$, and for $`\rho\in\lbrace53,23\rbrace`$:
every $`s\in T_\rho`$ is in $`A`$, $`s\equiv\rho\bmod 54`$, $`s\le\exp\sqrt{\log N_1}`$; $`J\le Km_{T_\rho}`$, $`m_{T_\rho}\le KJ`$;
$`E_W(r_T-m_T)^4\le KJ^2`$; and $`E_W(H^{-1}\sum_{i=1}^Hr_T(n+54i)-m_T)^2\le KJ/H+N_1^{-0.01}`$ for all $`H\ge1`$.
*Construction.* $`L_2=\log\log N_1`$, $`J=\lfloor L_2/20\rfloor`$, $`z_j=\exp(L_2^3200^j)`$, $`T_\rho=\bigcup_{j\lt J}S_j`$ with $`S_j`$ from Lemma 11 at $`z_j`$.
Then $`z_{J-1}^{200}\le\exp(e^{L_2/2})=\exp\sqrt{\log N_1}`$ (`scales_fit`), Lemma 11 gives $`m_T\ge c_{11}J`$, Lemma 12 gives $`m_T\le CJ`$, and Lemmas 15, 16
give the moments; the errors $`|T|^k/N_1`$ are tiny because $`|T|\le\exp\sqrt{\log N_1}`$.

Fix $`\eta`$ and such $`W,J,T`$. Write $`M=m_{T_\rho}`$, $`R=r_{T_\rho}`$, $`b(r)=E_W[f\thinspace1_{n\equiv r(54)}]`$ (`bcl`), and

```math
\Delta_a=\frac1M\Big|E_W\big[1_{n\equiv a(54)}\thinspace f(n-1)\thinspace(M-R(n))\big]\Big|\qquad(\texttt{Dl}).
```

$`M`$, $`R`$, $`b`$ and $`\Delta_a`$ depend on $`\rho`$; we drop it from the notation.

Lemmas 18-24 assume only an upper bound $`x\ge 0`$ for all $`\Delta_a`$, $`a\lt54`$, $`\rho\in\lbrace53,23\rbrace`$ (`Setup`), and conclude with

$$\delta'=x+J^{-2}+\mathrm{edge}(W)\qquad(\texttt{dp}).$$

Lemma 25 then takes $`x=\max\Delta_a`$. Each statement holds for $`W\in\mathcal W_\eta(N_0)`$ with $`C,N_0`$ depending on $`K,\eta`$ only.

**Defects are nonnegative** (`defect_nonneg`, `exp_sq_lt`). If $`s\in A`$, $`s\equiv 2\bmod 3`$, $`s\mid n`$, $`s^2\ne n`$, then $`f(n/s)\ge f(n-1)`$
(Lemma 4 with $`y=n/s`$; if $`n/s\notin U`$ then $`n-1\notin U`$). On $`W`$ we have $`n\gt N_1\gt(\exp\sqrt{\log N_1})^2\ge s^2`$.

**Lemma 18** (`L18_aux`, `L18`). For $`\rho\in\lbrace53,23\rbrace`$ and $`r\lt54`$, with $`a\equiv\rho r`$:
```math
\Big|E_W\Big[\sum_{s\mid n}1_{n\equiv a}\big(f(n/s)-f(n-1)\big)\Big]-M\big(b(r)-b(\rho r-1)\big)\Big|\le M(x+2\thinspace\mathrm{edge}).
```
Hence $`M^{-1}E_W[\sum_{s\mid n}(f(n/s)-f(n-1))]\le 54(x+2\thinspace\mathrm{edge})`$ and $`|b(r)-b(\rho r-1)|\le 55(x+2\thinspace\mathrm{edge})`$ for all $`r\lt54`$.
*Proof.* Since $`s\equiv\rho`$ and $`\rho`$ is a unit mod 54, $`sy\equiv a\iff y\equiv r`$; so the first part is $`\sum_ss^{-1}b_{W/s}(r)=Mb(r)\pm M\thinspace\mathrm{edge}`$.
The second part is $`ME_W[1_{n\equiv a}f(n-1)]`$ up to $`M\Delta_a\le Mx`$, and the shift by one gives $`b(a-1)\pm\mathrm{edge}`$, with $`a-1\equiv\rho r-1`$.
All summands are nonnegative, and summing over $`r`$ the $`b`$-terms cancel because $`r\mapsto\rho r-1`$ permutes $`\mathbb Z/54`$. ∎

**Lemma 19** (`L19`). If $`|\beta(r)-\beta(\rho r-1)|\le c`$ for $`\rho\in\lbrace53,23\rbrace`$ and all $`r\lt54`$, then $`|\beta(r)-\beta(r_0)|\le 36c`$ for $`r\in U\bmod 54`$,
where $`r_0=0`$ if $`r\equiv 0,5\bmod 6`$ and $`r_0=2`$ if $`r\equiv 2,3\bmod 6`$. (The two maps have exactly these two orbits on the 36 classes of $`U`$; finite
check.) Also $`T_s(U)=\lbrace su-1:u\in U\rbrace`$ is a union of 18, 12, 4 classes mod 54 for $`s=2,3,9`$, with 9, 6, 2 in each orbit (`Tcl`).

**Lemma 20** (`L20`). $`\mu_W(E_s)\le C\delta'`$ for $`s=2,3,9`$, where $`E_s=\lbrace y\in U: f(y)\ne f(sy-1)\rbrace`$.
*Proof.* For $`y\in W\cap U`$ we have $`y\gt9\ge s`$, so $`1_{E_s}(y)=f(y)-f(sy-1)`$ by Lemma 4, and $`\mu_W(E_s)\le E_Wf-E_WG`$ with $`G(y)=1_U(y)f(sy-1)`$. By
Lemmas 18, 19 every $`b(r)`$ is within $`36\cdot55(x+2\thinspace\mathrm{edge})`$ of $`b(0)`$ or $`b(2)`$, so $`E_Wf=\sum_{r\in U}b(r)\le 18b(0)+18b(2)+C\delta'`$. Reading
the exact dilation backwards (`E_dilate_lower`), $`E_WG\ge sE_W[1_{s\mid n}G(n/s)]-s\thinspace\mathrm{edge}`$, and after a shift by one
$`E_W[1_{s\mid n+1}G((n+1)/s)]=\sum_{c\in T_s(U)}b(c)\pm\mathrm{edge}`$. By Lemma 19 this is $`\ge(18b(0)+18b(2)-C\delta')/s`$. ∎

**Lemma 21** (`G_subsets`, `L21`). With $`G_1=\lbrace w\in U:F(w)\ne f(w)\rbrace`$, $`G_2=\lbrace z:F(2z)\ne F(z)\rbrace`$, $`G_3=\lbrace z:F(3z)\ne F(z)\rbrace`$:
$`\mu_W(G_1),\mu_W(G_2),\mu_W(G_3)\le C\delta'`$.
*Proof.* $`G_1\subset\lbrace3w\in E_3\rbrace\cup E_9`$ ($`f(3w)`$ vs $`f(9w-1)`$ vs $`f(w)`$); $`G_3\subset\lbrace z:3z\in G_1\rbrace`$ (equality holds for $`z\ge1`$; only $`\subset`$ is used); $`G_2\subset\lbrace9z\in E_2\rbrace\cup\lbrace6z\in E_3\rbrace\cup G_3`$
($`F(2z)=f(6z)=f(18z-1)=f(9z)=F(3z)=F(z)`$). Then `mu_mul_le` and Lemma 20. ∎

**Lemma 22** (`defect_nine`, `bad_le`, `L22`). $`E_W[\mathrm{bad}_{T_\rho}]/M\le C\delta'`$.
*Proof.* For $`s\mid n`$ (`bad_le`): $`1[F(n)\ne F(n/s)]\le 1[3n\in E_3]+\big(f(9n/s)-f(9n-1)\big)+1[n/s\in G_3]`$, the middle term being a nonnegative
defect at $`(s,9n)`$. The first sums to $`E_W[R\thinspace1_{3n\in E_3}]\le 2M\mu_W\lbrace3n\in E_3\rbrace+E_W[R\thinspace1_{R\gt2M}]`$, and $`R1_{R\gt2M}\le 2(R-M)^4/M^3`$, so this is
$`\le CM\delta'+CJ^2/M^3`$. The second is at most $`9E_W[\sum_{s\mid m}(f(m/s)-f(m-1))]+9M\thinspace\mathrm{edge}`$ (`defect_nine`). Here $`s`$ is prime to 3, so $`s\mid n`$ iff
$`s\mid 9n`$, and with $`m=9n`$ the sum over $`n\in W`$ is $`9/|W|`$ times a sum of nonnegative defects $`d(m)=\sum_{s\mid m}(f(m/s)-f(m-1))`$ over
$`m\in 9W`$, weighted by $`1/m`$. This is not the comparison of Lemma 17, because $`d(m)`$ is not bounded by 1. Instead, $`9W`$ and $`W`$ differ by
the pieces $`(N_1,9N_1]`$ and $`(N_2,9N_2]`$, and $`d(m)\le R(m)`$, so the extra piece carries at most
$`\sum_{N_2\lt m\le9N_2}R(m)/m=M\log 9+O(|T|/N_2)`$ by Lemma 13; divided by $`|W|`$ this is at most $`M\thinspace\mathrm{edge}`$. Lemma 18 then gives $`\le CM\delta'`$. The third is $`M(\mu_W(G_3)+\mathrm{edge})`$. Finally
$`J^2/M^4\le K^4J^{-2}`$. ∎

**Lemma 23** (`L23_aux`, `L23`). $`D_W(1)\le C\delta'`$.
*Proof.* For $`n\not\equiv 2\bmod 3`$ (so $`n-1\in U`$), pointwise
```math
1[F(n)\ne F(n-1)]\le 1_{G_1}(n-1)+\frac{16(R-M)^4}{M^4}+\frac2M\Big(\sum_{s\mid n}(f(n/s)-f(n-1))+\sum_{s\mid n}1_{G_1}(n/s)+\mathrm{bad}(n)\Big):
```
if $`R(n)\ge M/2`$ and $`F(n)\ne F(n-1)`$, then every $`s\mid n`$ in $`T_{53}`$ is a defect pair, or has $`n/s\in G_1`$, or $`F(n)\ne F(n/s)`$, because
otherwise $`F(n-1)=f(n-1)=f(n/s)=F(n/s)=F(n)`$ (here $`n/s\in U`$ by Lemma 4). Average with Lemmas 16, 18, 21, 22. For $`n\equiv 2\bmod 3`$:
$`F(n-1)=F(2n-2)`$ unless $`n-1\in G_2`$; $`F(2n-2)=F(2n-1)`$ by the first case at $`2n-1\equiv 0`$; $`F(2n-1)=f(2n-1)=f(n)=F(n)`$ unless
$`2n-1\in G_1`$, $`n\in E_2`$ or $`n\in G_1`$. The map $`n\mapsto 2n-1`$ costs a factor 2 and an edge. ∎

**Lemma 24** (`L24_double`, `D_add`, `L24`). $`D_W(2h)\le D_W(h)+C\delta'`$ for $`1\le h\le N_1^{0.01}`$, hence $`D_W(h)\le C(1+\log h)\delta'`$.
*Proof.* For even $`n=2m`$, $`F(2m+2h)\ne F(2m)`$ forces $`m\in G_2`$, $`m+h\in G_2`$ or $`F(m+h)\ne F(m)`$; these have measure at most
$`\frac12(D_W(h)+2\mu_W(G_2))+\mathrm{edge}`$. For odd $`n`$ compare $`n`$ and $`n+2h`$ with $`n-1`$ and $`n+2h-1`$, at cost $`2D_W(1)`$ plus shifts. Then use
$`D(a+b)\le D(a)+D(b)+4a/(N_1|W|)`$ along the binary digits of $`h`$. ∎

**Lemma 25** (`shift_core`, `L25_step`, `bootstrap`, `L25`). If $`y`$ bounds $`D_W(h)`$ for $`h\le 54J^6`$ and $`\mu_W(G_1)`$, then for all $`\rho`$, $`a\lt54`$:
```math
\Delta_a\le C\big(J^{-2}+J^{-1/2}y^{3/4}+\mathrm{edge}\big).
```
Consequently, if also $`54J^6\le N_1^{0.01}`$, then $`x=\max_{\rho,a}\Delta_a`$ satisfies the hypotheses of Lemmas 18-24 and
$$\delta'\le C\big(J^{-2}(\log J)^3+\mathrm{edge}\big).$$
*Proof of the step* (`shift_core`, with $`c=1_{n\equiv a}`$, $`H=J^6`$, $`\sigma=J^2`$). Put $`p(n)=1_{n\equiv a}1[n\not\equiv 2\bmod 3]`$.
(1) $`1_{n\equiv a}f(n-1)`$ and $`p(n)F(n-1)`$ differ only when $`n-1\in G_1`$ (if $`n\equiv 2`$ both sides vanish or $`f(n-1)=0`$), so Hölder with exponents
$`(4/3,4)`$ and $`E(M-R)^4\le KJ^2`$ costs $`(\mu_W(G_1)+\mathrm{edge})^{3/4}(KJ^2)^{1/4}`$.
(2) Shift the whole expression $`n\mapsto n+54i`$, $`1\le i\le H`$, at cost $`54H(M+|T|)\cdot 4/(N_1|W|)`$, which is tiny; $`p`$ is 54-periodic.
(3) Replace $`F(n+54i-1)`$ by $`F(n-1)`$ at cost $`(D_W(54i)+\mathrm{edge})^{3/4}(KJ^2)^{1/4}`$, again by Hölder.
(4) Average over $`i`$: what remains is $`E_W[pF(n-1)(M-H^{-1}\sum_ir(n+54i))]`$, bounded by $`\sigma\thinspace E(\cdot)^2+(1+\mathrm{edge})/\sigma`$ with the second moment
$`\le KJ/H+N_1^{-0.01}`$. Divide by $`M\ge J/K`$.
*Proof of the consequence.* $`y=C\log J\cdot\delta'`$ works by Lemmas 21 and 24. The step gives
$`\delta'\le C(J^{-2}+\mathrm{edge})+b\thinspace\delta'^{3/4}`$ with $`b=CJ^{-1/2}(\log J)^{3/4}`$, and $`u\le A+bu^{3/4}`$ implies $`u\le 2A+16b^4`$ (`bootstrap`). ∎

**Proposition D** (`PropD`). For every $`\eta\gt0`$, integer $`C_3`$ and $`e\gt0`$ there is $`N_0`$ such that every $`W\in\mathcal W_\eta(N_0)`$ satisfies:
1. $`\mu_W(E_2),\mu_W(E_3),\mu_W(E_9),\mu_W(G_1),\mu_W(G_2),\mu_W(G_3)\le e`$;
2. $`D_W(h)\le e`$ for $`1\le h\le(\log N_1)^{C_3}`$;
3. for every θ-family $`S`$ at $`z\ge 3`$ with $`S\subset A`$, all $`s\equiv 2\bmod 3`$, and $`z^{200}\le\exp\sqrt{\log N_1}`$: $`E_W[\mathrm{bad}_S]\le e`$.

*Proof.* (1), (2): Lemmas 20, 21, 24, 25 with $`J\asymp\log\log N_1`$; the bound is
$`C(1+C_3\log\log N_1)(J^{-2}\log^3J+\mathrm{edge})\to 0`$ (`rate_tendsto`). (3) (`fam_defect`, `famRigid`): let $`y\le 1`$ bound the quantities in (1)
and $`D_W(h)`$ for $`h\le 100\log N_1`$. The $`f`$-defect of $`S`$ is
```math
E_W\Big[\sum_{s\mid n}\big(f(n/s)-f(n-1)\big)\Big]=\Big(\sum_{s\in S}\frac1sE_{W/s}f-m_SE_Wf(\cdot-1)\Big)+E_W\big[f(n-1)(m_S-r_S(n))\big];
```
the first part is at most $`2m_S\thinspace\mathrm{edge}`$. The second is bounded by `shift_core` with $`c=1`$, $`H=\lfloor\log N_1\rfloor`$, Lemma 14 and
Lemma 15. `shift_core` always shifts by $`54i`$, so with $`c=1`$ it needs $`D_W(54i)`$ for $`i\le\log N_1`$; that is why $`y`$ bounds $`D_W(h)`$ up to
$`h\le100\log N_1`$ (`famRigid`). This gives
$`E_W[\sum_{s\mid n}(f(n/s)-f(n-1))]\le C(y^{3/4}+\mathrm{edge})`$. Then the chain of Lemma 22, with $`E_W[r_S1_{3n\in E_3}]\le\mu^{3/4}(E_Wr_S^4)^{1/4}`$
in place of the fourth-moment step, gives $`E_W[\mathrm{bad}_S]\le C(y^{3/4}+\mathrm{edge})`$. ∎

Remark (why fourth moments). Second moments give only $`\delta'\le C(\log J)/J`$, hence $`D(h)`$ small only for $`h\le(\log N_1)^{o(1)}`$. Section 10
needs $`h`$ up to a large fixed power of $`\log N_1`$.

## 8. Extremal windows

**β** (`exists_beta`). For $`\eta\gt0`$ there is $`\beta\ge 0`$ such that for every $`\varepsilon\gt0`$: there is $`N`$ with $`E_WF\le\beta+\varepsilon`$ for all
$`W\in\mathcal W_\eta(N)`$, and for every $`N`$ some $`W\in\mathcal W_\eta(N)`$ has $`E_WF\ge\beta-\varepsilon`$. ($`\beta=\inf_N\sup_{\mathcal W_\eta(N)}E_WF`$.)
$`\mathrm{Ext}(\eta,\beta,\varepsilon,N_\varepsilon)`$ means $`E_WF\le\beta+\varepsilon`$ for all $`W\in\mathcal W_\eta(N_\varepsilon)`$.

**Cutting** (`cut_windows`). Let $`0\lt\eta\le 1/1000`$, $`t\ge 2.1`$. If $`\Sigma_Wg\le c|W|`$ for all windows with $`N_1\ge\max(3,N)`$ and
$`\eta\log N_1\le|W|\le t\eta\log N_1`$, then the same holds for all windows with $`N_1\ge\max(3,N)`$ and $`|W|\ge\eta\log N_1`$.
(Cut off pieces of length exactly $`\eta\log N_1`$ from the left; the remainder of a window longer than $`2.1\eta\log N_1`$ still has length at least
$`\eta`$ times the log of its own left end, because $`\eta\le 1/1000`$.)

**Lemma 26** (`L26`). For $`\eta\in(0,1/1000]`$, $`\varepsilon\gt0`$ and $`N`$ there is $`W\in\mathcal W_\eta(N)`$ with $`|W|\le 2.1\eta\log N_1`$ and
$`E_WF\ge\beta-\varepsilon`$. (Otherwise every $`W\in\mathcal W_\eta(N)`$ with $`|W|\le2.1\eta\log N_1`$ has $`\Sigma_WF\le(\beta-\varepsilon)|W|`$, cutting with
$`t=2.1`$ gives $`E_WF\le\beta-\varepsilon`$ on every window of $`\mathcal W_\eta(N)`$, and this contradicts the lower property of $`\beta`$ at $`\varepsilon/2`$:
some $`W\in\mathcal W_\eta(N)`$ has $`E_WF\ge\beta-\varepsilon/2`$.)

**Lemma 27 (macroscopic rigidity)** (`L27`). Let $`\eta\in(0,1/1000]`$, $`c_S\gt0`$, $`\tau\in(0,1/100]`$, $`e\gt0`$. There is $`N_0`$ (depending on these only) such
that for all real $`\beta`$, all $`\varepsilon,\varepsilon'\ge 0`$ and $`N_\varepsilon`$ with $`\mathrm{Ext}(\eta,\beta,\varepsilon,N_\varepsilon)`$, all $`W\in\mathcal W_\eta(N_0)`$ with
$`|W|\le 4\eta\log N_1`$ and $`E_WF\ge\beta-\varepsilon'`$, all $`\chi\in[0.3,0.46]`$ with $`N_\varepsilon\le N_1^{1-\chi(1+\tau)}`$, and all $`S`$ with
$`\mathrm{Macro}(c_S,\tau,N_1^\chi,\rho)`$:
```math
\text{(i)}\ \ \frac{E_W[\mathrm{bad}_S]}{m_S}\le\varepsilon+\varepsilon'+e,\qquad\text{(ii)}\ \ E_{W/N_1^\chi}F\ge\beta-\varepsilon'-e-\frac{2\tau}{\eta}.
```
*Proof.* Put $`Y=N_1^\chi`$, so $`s\le N_1^{0.47}`$ and $`W/s\in\mathcal W_\eta(N_\varepsilon)`$. Since $`F`$ is 0/1 (`badCount_eq_id`),
```math
\mathrm{bad}_S(n)=\sum_{s\mid n}F(n/s)-F(n)r_S(n)+2\thinspace\mathrm{Bad}^+(n),\qquad\mathrm{Bad}^+(n)=\operatorname{card}\lbrace s\mid n: F(n)\gt F(n/s)\rbrace.
```
(a) For $`n=sy`$: $`F(sy)=f(3sy)=f(9sy-1)`$ unless $`3n\in E_3`$; $`f(9sy-1)\le f(9y)`$ by Lemma 4, because $`s\in A`$ and $`s\ne 9y`$ ($`9\nmid s`$); and
$`f(9y)=F(3y)=F(y)`$ unless $`y\in G_3`$ (`F_mul_le_of_not_bad`). So $`\mathrm{Bad}^+(n)\le r_S(n)1_{3n\in E_3}+\sum_{s\mid n}1_{G_3}(n/s)`$ (`badPlus_le`).
With $`r_S\le r_{\max}=2^{335}`$ on $`[1,N_2+H]`$ (Lemma 14, $`S`$ is $`N_1^{0.003}`$-rough) and Proposition D(1) on $`W`$ and on each $`W/s`$, $`E_W\mathrm{Bad}^+\le m_Se/8`$ for
the chosen tolerance.
(b) (`F_rc_ge`) With $`H=\lfloor\log N_1\rfloor`$: $`E_W[Fr_S]\ge m_SE_WF-C(H^{-1/2}+r_{\max}\max_{h\le H}D_W(h)+\text{tiny})`$. Shift $`n\mapsto n+h`$, replace
$`F(n+h)`$ by $`F(n)`$ at cost $`r_{\max}D_W(h)`$, average over $`h\le H`$ and use Lemma 15 ($`J=1`$, $`h_1=1`$) with Cauchy-Schwarz. Proposition D(2) with
$`C_3=1`$ makes this $`\ge m_S(\beta-\varepsilon')-m_Se/4`$.
(c) $`E_W\sum_{s\mid n}F(n/s)=\sum_ss^{-1}E_{W/s}F\le m_S(\beta+\varepsilon)`$ by extremality (`E_family_eq`).
Combining with $`E_W\mathrm{bad}_S\ge 0`$ gives (i). For (ii) (`E_div_diff`), $`|E_{W/s}F-E_{W/Y}F|\le(2\log(s/Y)+4(s/Y)/(N_1/Y))/|W|\le 2\tau\chi/\eta+e/2`$
for $`Y\le s\le Y^{1+\tau}`$, so $`m_S(E_{W/Y}F+2\tau/\eta+e/2)\ge\sum_ss^{-1}E_{W/s}F\ge E_W[Fr_S]-2E_W\mathrm{Bad}^+`$ (`L27_final`). ∎

## 9. The Dirichlet polynomial identity

$`g`$ (`gw`) is smooth ($`C^3`$), $`0\le g\le 1`$, supported in $`[1,4]`$, and $`\sum_{k\lt n}g(x/2^k)=1`$ for $`4\le x\le 2^n`$ (`gw_sum`).
```math
F_N(t)=\sum_ng(n/N)F(n)n^{-1-it},\qquad \mathrm{Err}^S_N(t)=F_N(t)-m_S^{-1}\sum_{s\in S}s^{-1-it}F_{N/s}(t).
```
$`\mathcal N(W)=\lbrace N=2^k: 4N_1\le N,\ 16N\le N_2\rbrace`$ (`Win.dy`). Constants: $`K_2=(\log N_1)^{200000}`$, $`H_1=K_2^{200}`$ (`K2`, `H1`).
$`\mathrm{errSum}(W,S)=\sum_{N\in\mathcal N(W)}\int_{|t|\le N/H_1}|\mathrm{Err}^S_N|^2`$.

**Lemma 28** (`L28`). $`\mathrm{Err}^S_N(t)=\sum_ng(n/N)\thinspace e^S(n)\thinspace n^{-1-it}`$ with $`e^S(n)=F(n)-m_S^{-1}\sum_{s\in S,\thinspace s\mid n}F(n/s)=m_S^{-1}(e_1+e_2)`$,
$`e_1=F(n)(m_S-r_S(n))`$, $`e_2=\sum_{s\mid n}(F(n)-F(n/s))`$.

**Lemma 29 (error bound)** (`L29`). There are $`C,N_0`$ such that: let $`N_1\ge\max(3,N_0)`$, $`|W|\ge 1`$, $`S`$ a θ-family at $`z\ge 3`$ with every
$`s\le N_1^{0.49}`$ and $`m_S\gt0`$, $`1\le H\le N_1^{0.001}`$, and $`y,V,b`$ with $`D_W(h)\le y`$ and $`E_W(m_S-r_S(n+h))^4\le V`$ for all $`h\le 8H`$, and
$`E_W[r_S\thinspace\mathrm{bad}_S]\le b`$. Then
```math
\sum_{N\in\mathcal N(W)}\int_{|t|\le N/H}|\mathrm{Err}^S_N|^2\le\frac{C|W|}{m_S^2}\Big(\frac1H+N_1^{-0.01}+\sqrt{yV}+b\Big).
```
*Proof.* One scale (`L29_scale`), for $`N\ge40H`$. Write $`\mathrm{wt}(n)=g(n/N)/n`$, supported on $`N\lt n\lt4N`$, so that
$`\mathrm{Err}^S_N=m_S^{-1}\sum_n\mathrm{wt}(n)(e_1(n)+e_2(n))n^{-it}`$, and treat the two parts separately.

The $`e_2`$ part (`e2_step`). T4 with $`T=N/H\le N`$ gives $`\int|\sum\mathrm{wt}\thinspace e_2\thinspace n^{-it}|^2\le C\sum_{N\lt n\lt4N}e_2(n)^2/n`$. By Cauchy-Schwarz,
$`e_2(n)^2\le r_S(n)\thinspace\mathrm{bad}_S(n)`$, because $`e_2`$ is a sum of $`r_S(n)`$ terms of which $`\mathrm{bad}_S(n)`$ are nonzero and those are $`\pm1`$.

The $`e_1`$ part. Put $`a(n)=\mathrm{wt}(n)F(n)(m_S-r_S(n))`$, $`T=N/H`$, $`\delta=e^{1/T}-1=e^{H/N}-1`$, and for an integer $`p`$ let
$`L_p=\lceil\delta p\rceil-1`$ and $`\mathrm{Sh}(a,p,\ell)=\sum_{1\le h\le\ell}a(p+h)`$. For $`y\in[p,p+1)`$ the window $`(y,e^{1/T}y]`$ contains exactly the
integers of $`(p,p+\ell]`$ for some $`\ell=L_p+j`$, $`j\lt4`$. So T6 gives (`gallagher_disc`)
```math
\int_{-T}^T\Big|\sum_na(n)n^{-it}\Big|^2dt\le CT^2\sum_{N/2\le p\le4N}\frac1p\sum_{j\lt4}\mathrm{Sh}(a,p,L_p+j)^2 .
```
For $`p`$ in this range, $`H/2\lt L_p\le8H`$. Next (`step_bound`), freeze the weight: $`|\mathrm{wt}(p+h)-\mathrm{wt}(p)|\le Kh/N^2`$, so replacing
$`\mathrm{wt}(p+h)`$ by $`\mathrm{wt}(p)\le 2/N`$ costs at most $`(8H\cdot K\cdot8H/N^2\cdot|S|)^2`$ in each squared shift sum, since $`|F(m-r)|\le|S|`$.
Then split (`Sh_split`)
```math
\mathrm{Sh}\big(F(m-r),p,\ell\big)^2\le2\thinspace\mathrm{Sh}(m-r,p,\ell)^2+2\ell\sum_{h\le\ell}1[F(p+h)\ne F(p)]\thinspace(m-r(p+h))^2,
```
from $`F(p+h)=F(p)+(F(p+h)-F(p))`$ and Cauchy-Schwarz on the second sum. Multiplying by $`T^2\cdot(2/N)^2=4/H^2`$:
```math
\int_{-T}^T\Big|\sum_na(n)n^{-it}\Big|^2\le\frac C{H^2}\Big(\sum_p\frac1p\sum_{j\lt4}\mathrm{Sh}(m-r,p,L_p+j)^2+32H\cdot\mathrm{Dsum}\Big)+\frac{CH^2|S|^2}{N^2},
```
```math
\mathrm{Dsum}=\sum_{h\le8H}\ \sum_{N\lt p\lt4N}1[F(p+h)\ne F(p)]\thinspace\frac{(m-r(p+h))^2}p .
```
The first sum (`variance_sum`). $`L_p`$ is nondecreasing in $`p`$ and takes $`O(H)`$ values on $`[N/2,4N]`$. On a run of $`p`$ with $`L_p+j=\ell`$
fixed, $`\ell^{-2}\mathrm{Sh}(m-r,p,\ell)^2=(\ell^{-1}\sum_{i\le\ell}r(p+i)-m)^2`$, and Lemma 15 with $`J=1`$, $`h_1=1`$, $`H=\ell`$ on the window
spanned by the run bounds $`\sum_p p^{-1}(\cdots)^2`$ by $`C/\ell`$ times the run's log-length plus $`4|S|^2/N`$. Summing over the runs and
$`j\lt4`$, with $`\ell\le8H`$ and total log-length $`O(1)`$, gives $`\sum_pp^{-1}\sum_j\mathrm{Sh}^2\le C(H+H^3|S|^2/N)`$. Altogether
```math
\int_{|t|\le N/H}|\mathrm{Err}^S_N|^2\le\frac{C}{m_S^2}\Big(\frac1H+\frac{H|S|^2}N+\frac{\mathrm{Dsum}}H+\sum_{N\lt n\lt4N}\frac{r_S\mathrm{bad}_S}{n}\Big).
```
Summing over $`N\in\mathcal N(W)`$: the ranges $`(N,4N)`$ lie in $`W`$ (as $`4N_1\le N`$ and $`16N\le N_2`$) and overlap at most twice,
$`|\mathcal N(W)|\le 2|W|`$, the error $`H^2|S|^2/N^2`$ is below $`H|S|^2/N`$, and $`H|S|^2/N\le N_1^{-0.01}`$ since $`|S|\le N_1^{0.49}`$ and $`H\le N_1^{0.001}`$. For each $`h\le8H`$, Cauchy-Schwarz
in the form $`\Sigma_W1_qu^2\le|W|\sqrt{E_W1_q\thinspace E_Wu^4}`$ (`window_cs`), with $`q(p)=\lbrace F(p+h)\ne F(p)\rbrace`$ and $`u(p)=m-r(p+h)`$, gives
$`|W|\sqrt{yV}`$; so $`\sum_N\mathrm{Dsum}\le16H|W|\sqrt{yV}`$ (`Dsum_total`). ∎

**Lemma 29(a)** (`L29a`). For $`\eta\in(0,1/1000]`$, $`c_S\gt0`$, $`e\gt0`$ there is $`N_0`$ such that for $`W\in\mathcal W_\eta(N_0)`$ and $`S`$ with
$`\mathrm{Block}(c_S,K_2,\rho)`$: $`\mathrm{errSum}(W,S)\le e|W|`$.
*Proof.* Lemma 29 with $`H=H_1`$. $`y`$: Proposition D(2) (here $`8H_1`$ is a power of $`\log N_1`$). $`V`$: $`E_W(m-r(\cdot+h))^4\le 16m^4+8E_Wr(\cdot+h)^4\le C`$
(Lemma 14 and `E_shift4_le`). $`b`$: pointwise $`rb\le u/2+(u/2)r^4+b/(2u)`$ for $`0\le b\le r`$ and $`u\gt0`$ (`pt_rb_le`), so
$`E_W[r\thinspace\mathrm{bad}]\le u(1+C)+E_W[\mathrm{bad}]/(2u)`$, and $`E_W[\mathrm{bad}]`$ is small by Proposition D(3) ($`K_2^{200}\le\exp\sqrt{\log N_1}`$). Choose $`u`$ small,
then $`N_0`$. ∎

**Lemma 29(b)** (`L29b`). For $`\eta\in(0,1/1000]`$, $`c_S\gt0`$ there is $`C`$ such that for every $`e\gt0`$ there is $`N_0`$ with: for all
real $`\beta`$, $`\varepsilon,\varepsilon'\ge0`$, $`N_\varepsilon`$ with $`\mathrm{Ext}(\eta,\beta,\varepsilon,N_\varepsilon)`$, all $`W\in\mathcal W_\eta(N_0)`$ with $`|W|\le 4\eta\log N_1`$,
$`E_WF\ge\beta-\varepsilon'`$, $`N_\varepsilon\le N_1^{1/2}`$, and $`S`$ with $`\mathrm{Macro}(c_S,1/100,N_1^{0.45},\rho)`$:
$`\mathrm{errSum}(W,S)\le(C(\varepsilon+\varepsilon')+e)|W|`$.
*Proof.* Lemma 29 with $`H=H_1`$; $`s\le N_1^{0.4545}`$; $`r_S\le r_{\max}=2^{224}`$ pointwise (Lemma 14), so $`V\le(m_S+r_{\max})^4`$ and
$`E_W[r\thinspace\mathrm{bad}]\le r_{\max}m_S(\varepsilon+\varepsilon'+e')`$ by Lemma 27(i) at $`\chi=0.45`$; $`y`$ from Proposition D(2); $`m_S\ge c_S/100`$. ∎

## 10. High band

Setting of this section: $`\eta\in(0,1/1000]`$ and $`W\in\mathcal W_\eta(N_0)`$. Lemmas 31-34 and Proposition G also assume $`|W|\le 4\eta\log N_1`$
(so $`N_2\le N_1^{1.004}`$); Lemmas 30 and 35 do not need it. $`\xi=(\log N_1)^{100}`$ (`xi`).
For a set $`S`$ and integer $`v`$, the *cell polynomial* is $`P_v(t)=\sum_{s\in S,\ \lfloor\xi\log s\rfloor=v}s^{-1-it}`$ (`Pv`), and

```math
\mathcal U(S)=\lbrace t:\ |P_v(t)|\gt(\log N_1)^{-200}\ \text{for some}\ v\rbrace\ (\texttt{Ubad}),\qquad\mathrm{Band}_N=\lbrace N^{0.58}\le|t|\le N/H_1\rbrace,\qquad\mathrm{Low}_N=\lbrace|t|\le N/H_1\rbrace.
```

Note $`(\log N_1)^{-200}=K_2^{-1/1000}`$.

**Lemma 30 (off $`\mathcal U`$)** (`L30`, `L30_core`). For $`c_S,e\gt0`$ there is $`N_0`$ such that for $`S`$ with $`\mathrm{Block}(c_S,K_2,\rho)`$:
```math
\sum_{N\in\mathcal N(W)}\int_{\mathrm{Low}_N\setminus\mathcal U(S)}|F_N|^2\le e|W|+3\thinspace\mathrm{errSum}(W,S).
```
*Proof.* Put $`N_v=Ne^{-v/\xi}`$ and $`v(s)=\lfloor\xi\log s\rfloor`$. Exactly (`Fp_decomp`),
```math
F_N=m_S^{-1}\sum_{v\lt V_c}P_vF_{N_v}+\mathrm{Cell}_N+\mathrm{Err}^S_N,\qquad\mathrm{Cell}_N=m_S^{-1}\sum_ss^{-1-it}\big(F_{N/s}-F_{N_{v(s)}}\big),
```
with $`V_c=\lfloor 200\xi\log K_2\rfloor+1`$ cells. Since $`\xi\ge 2`$, $`sN_{v(s)}\in[N,2N)`$ (`scale_cell`), so $`\mathrm{Cell}_N`$ is a Dirichlet polynomial on
$`(N,8N)`$ with coefficients at most $`Cm_S^{-1}\xi^{-1}r_S(m)/m`$ ($`g`$ is Lipschitz; `cellCoeff_bound`). T4 gives
$`\int_{\mathrm{Low}_N}|\mathrm{Cell}_N|^2\le Cm_S^{-2}\xi^{-2}\sum_{N\lt m\lt8N}r_S(m)^2/m`$, and summed over $`N`$ this is $`\le C\xi^{-2}(|W|+1)`$ by Lemma 14.
Off $`\mathcal U`$, Cauchy-Schwarz over cells gives $`|m^{-1}\sum_vP_vF_{N_v}|^2\le m^{-2}V_c(\log N_1)^{-400}\sum_v|F_{N_v}|^2`$, and
$`\int_{\mathrm{Low}_N}|F_{N_v}|^2\le C`$ because $`N/H_1\le N_v`$ (`scaleV_ge`, T4). The total is $`Cm^{-2}V_c^2(\log N_1)^{-400}|W|`$, and
$`V_c^2(\log N_1)^{-400}\le C(\log N_1)^{-200}(\log\log N_1)^2\to 0`$. Finally $`|a+b+c|^2\le 3(|a|^2+|b|^2+|c|^2)`$. ∎

**Lemma 31 ($`\mathcal U`$ is sparse)** (`L31`, `cell_sep`). There is $`N_0`$ such that for $`N_1\ge N_0`$, any $`c_S,\rho`$, any $`S`$ with
$`\mathrm{Block}(c_S,K_2,\rho)`$ and any $`N\in[N_1,N_1^{1.01}]`$, there is a set $`\mathcal K\subset\mathbb Z`$ with $`|\mathcal K|\le N^{0.006}`$ and
$`\lfloor t\rfloor\in\mathcal K`$ for every $`t\in\mathcal U(S)`$ with $`|t|\le N`$.
*Proof.* Write $`L=\log N_1`$, $`u=\log N\in[L,1.01L]`$, $`\delta=L^{-200}`$, and $`V_c=200\xi\log K_2+1`$, which bounds the number of cells.
It suffices to show (`cell_sep`) that for each cell $`v`$, every 1-separated set $`\mathcal T\subset[-N,N]`$ with $`|P_v|\gt\delta`$ on $`\mathcal T`$ has
$`|\mathcal T|\le N^{0.006}/(2V_c)`$. Indeed, then any 1-separated subset of $`\mathcal U\cap[-N,N]`$ has at most $`N^{0.006}/2`$ points. Take for
$`\mathcal K`$ the integers $`\lfloor t\rfloor`$, $`t\in\mathcal U\cap[-N,N]`$, and pick one $`t`$ per $`k\in\mathcal K`$. Points with $`k`$ of the same parity are
1-separated, so each parity class of $`\mathcal K`$ has at most $`N^{0.006}/2`$ elements (`card_le_of_separated`).

Fix a nonempty cell $`v`$ and put $`a=e^{v/\xi}`$. Since every $`s\ge K_2^{100}`$, we have $`a\in[K_2^{99},K_2^{200}]`$, and the cell lies in
$`[a,ae^{1/\xi}]`$ (`cell_geom`). Its mass is at most 1 by Lemma 12 (`cell_mass`). Let $`k\ge1`$ be least with $`a^k\ge N`$. Then
$`P_v^k=\sum_nc(n)n^{-1-it}`$, where $`c(n)`$ counts ordered $`k`$-tuples from the cell with product $`n`$. So:
- $`c(n)`$ is supported on $`[a^k,a^ke^{k/\xi}]`$, and $`\sum_nc(n)/n=(\sum_{\text{cell}}1/s)^k\le1`$;
- $`c(n)\le((\Omega(n)+1)^{200})^{k-1}\le(200k+1)^{200(k-1)}=:c_{\max}`$, because each of the first $`k-1`$ entries divides $`n`$ and has at most
  200 prime factors, and the last entry is determined (`tupleCount_le_isFam`).

T5 on 16-adic blocks (`blocks_bound`). Cut $`[a^k,a^ke^{k/\xi}]`$ into blocks $`[16^iX_0,16^{i+1}X_0)`$, at most $`k/\xi+1`$ of them. On a block
starting at $`X_i\ge a^k\ge N`$, T5 with $`T=N\le X_i`$ and $`\sum_{\text{block}}|c(n)/n|^2\le(c_{\max}/X_i)\sum_{\text{block}}c(n)/n`$ gives
$`\sum_{t\in\mathcal T}|D_i(t)|^2\le 2C\log(2a^ke^{k/\xi})\thinspace c_{\max}\sum_{\text{block}}c(n)/n`$. Cauchy-Schwarz over the blocks then gives
```math
|\mathcal T|\thinspace\delta^{2k}\le\sum_{t\in\mathcal T}|P_v(t)|^{2k}\le\Big(\frac k\xi+1\Big)\cdot2C\log\big(2a^ke^{k/\xi}\big)\cdot c_{\max}.
```
Arithmetic (`arith_final`). Since $`a\ge K_2^{99}`$, $`\log a\ge 99\cdot200000\log L=1.98\cdot10^7\log L`$, and minimality of $`k`$ gives
$`(k-1)\log a\lt u\le1.01L`$, so $`k-1\le1.01L/(1.98\cdot10^7\log L)`$. Hence
```math
\delta^{-2k}=e^{400k\log L}\le L^{400}e^{400\cdot1.01L/1.98\cdot10^7}\le L^{400}N_1^{2.1\cdot10^{-5}},
```
```math
c_{\max}=e^{200(k-1)\log(200k+1)}\le e^{200\cdot1.01L\cdot1.01\log L/(1.98\cdot10^7\log L)}\le N_1^{1.1\cdot10^{-5}}
```
for $`L`$ large (using $`\log(200k+1)\le1.01\log L`$). The remaining factors are $`k/\xi+1\le2`$, $`\log(2a^ke^{k/\xi})\le3L`$ and $`2V_c`$, all
powers of $`L`$. So $`|\mathcal T|\cdot2V_c\le L^{O(1)}N_1^{3.2\cdot10^{-5}}\le N^{0.006}`$. ∎

**Lemma 32 (Gram bound)** (`L32`). There are $`C,Y_0`$ such that for $`Y\ge Y_0`$, integers $`0\le j,j'\le\log Y`$, and $`Y^{1.03}\le|t|,|t'|\le Y^{1.86}`$,
```math
\Big|Y\sum_yg\Big(\frac{y-j}Y\Big)g\Big(\frac{y-j'}Y\Big)(y-j)^{-1-it}(y-j')^{-1+it'}\Big|\le 1_{j=j'}\frac{C}{(1+|t'-t|)^2}+CY^{-0.015}.
```
*Proof.* Up to a unimodular factor the sum is $`Y^{-1}\sum_yH((y-j')/Y)`$ with $`H(v)=q(v-\varpi)q(v)\exp(i(t'\log v-t\log(v-\varpi)))`$, $`q(v)=g(v)/v`$,
$`\varpi=(j-j')/Y`$ (`gram_eq`). Let $`u=t'-t`$; note $`|t\varpi|\le Y^{0.86}\log Y\le Y^{0.9}/800`$.
(a) $`|u|\le Y^{0.9}`$: the phase has derivative $`O(|u|+|t\varpi|)`$, so $`\int|H''|\le CY^{1.8}`$ and T9 gives sum $`=\int H+O(Y^{-0.2})`$
(`L32_small_diff`). If $`j=j'`$, $`\int H=\int_0^{\log 4}G(x)e^{iux}dx`$ with $`G`$ smooth, and two integrations by parts give $`C/(1+|u|)^2`$ (`L32_caseA`).
If $`j\ne j'`$, after a sign choice $`t\varpi\gt0`$; in $`x=\log v`$ the phase has second derivative $`\ge c\thinspace t\varpi\ge cY^{0.03}`$, and T8 gives
$`C(t\varpi)^{-1/2}\le CY^{-0.015}`$ (`L32_caseB`, `L32_off_diag`).
(b) $`|u|\gt Y^{0.9}`$: after a sign choice, T7 with $`f''`$ between $`|u|/(cY^2)`$ and $`C|u|/Y^2`$ (the $`t\varpi`$ part is smaller) and $`\lambda\le 1`$ gives
$`C(\sqrt{|u|}+Y/\sqrt{|u|})`$ for the sum, i.e. $`C(\sqrt{|u|}/Y+|u|^{-1/2})\le CY^{-0.015}`$ after dividing by $`Y`$ (`L32_caseC`, `L32_large_diff`). ∎

**Lemma 33 (few frequencies at level $`Y`$)** (`L33`). There are $`C,Y_0`$ such that for $`Y\ge Y_0`$, a 1-separated set $`\mathcal T`$ of at most $`Y^{0.012}`$ points
with $`Y^{1.03}\le|t|\le Y^{1.86}`$, an integer $`1\le H\le\log Y`$ and $`b:\mathbb N\to[0,1]`$:
```math
\sum_{t\in\mathcal T}\Big|\sum_yg(y/Y)\thinspace b(y)\thinspace y^{-1-it}\Big|^2\le\frac CH+CY^{-0.003}+\frac CY\sum_{Y/2\lt y\le 8Y}\Big(b(y)-\frac1H\sum_{j\lt H}b(y+j)\Big)^2.
```
*Proof.* Write $`b=(b-\tilde b)+\tilde b`$ with $`\tilde b(y)=H^{-1}\sum_{j\lt H}b(y+j)`$ and use $`|A+B|^2\le 2|A|^2+2|B|^2`$. For $`b-\tilde b`$, apply T12 with
$`v_t(y)=g(y/Y)y^{-1-it}`$: $`\langle v_t,v_{t'}\rangle`$ is $`Y^{-1}`$ times the $`j=j'=0`$ case of Lemma 32, so row sums are $`\le CY^{-1}(1+Y^{0.012}Y^{-0.015})`$.
For $`\tilde b`$, $`\sum_y\tilde b(y)v_t(y)=\sum_nb(n)w_t(n)`$ with $`w_t(n)=H^{-1}\sum_{j\lt H}g((n-j)/Y)(n-j)^{-1-it}`$ (`avg_part_eq`), and
$`\langle w_t,w_{t'}\rangle`$ is $`Y^{-1}H^{-2}\sum_{j,j'}`$ of Lemma 32: the diagonal has weight $`1/H`$, so row sums are $`\le CY^{-1}(H^{-1}+Y^{-0.003})`$;
$`\Vert b\Vert^2\le 5Y`$. ∎

**Lemma 34 (on $`\mathcal U`$)** (`L34`). For $`c_S,e\gt0`$ there is $`N_0`$ such that for $`S_2`$ with $`\mathrm{Block}(c_S,K_2,\rho)`$ and $`S_3`$ with
$`\mathrm{Macro}(c_S,1/100,N_1^{0.45},\rho)`$:
```math
\sum_{N\in\mathcal N(W)}\int_{\mathcal U(S_2)\cap\mathrm{Band}_N}|F_N|^2\le e|W|+2\thinspace\mathrm{errSum}(W,S_3).
```
*Proof.* Pointwise $`|F_N|^2\le 2|\mathrm{Err}^{S_3}_N|^2+2m^{-1}\sum_{s\in S_3}s^{-1}|F_{N/s}|^2`$ (`Fp_sq_le`; Cauchy-Schwarz with weights $`1/s`$,
$`|s^{-it}|=1`$). For $`s\in S_3`$, $`Y=N/s\in[N_1^{0.5455},N_1^{0.56}]`$, so $`\mathrm{Band}_N\subset\lbrace Y^{1.03}+1\le|t|\le Y^{1.86}-1\rbrace`$ and
$`N^{0.006}\le Y^{0.012}`$ (`range_facts`). By Lemma 31, $`\mathcal U\cap\mathrm{Band}_N`$ is covered by $`[k,k+1)`$, $`k\in\mathcal K`$. For each
$`\sigma\in[0,1)`$ the points $`k+\sigma`$ are 1-separated, so Lemma 33 with $`b=F`$, $`H=\lfloor\log N_1/2\rfloor`$, integrated over $`\sigma`$, bounds
$`\int_{\mathcal U\cap\mathrm{Band}_N}|F_Y|^2`$ (`highband_integral`). The last term of Lemma 33 is at most $`H^{-1}\sum_{j\lt H}1[F(y+j)\ne F(y)]`$ by Jensen
(`jensen_centred`); summed over $`N`$ with the weights, it is $`\le 40\thinspace s^{-1}\sum_{y\in W/s}(\dots)/y\le 40|W|\max_{j\lt H}D_{W/s}(j)`$ (`dy_sum_bound`,
`sum_pts_le`), small by Proposition D(2) on $`W/s\in\mathcal W_\eta`$. The terms $`C/H+CY^{-0.003}`$ sum to $`O(|W|/\log N_1)`$. ∎

**Lemma 35 (smoothing on the log scale)** (`L35_bounds`, `L35`). Let $`Q=N_1^{0.59}`$ (`Qs`) and
```math
\bar F_Q(x)=\sum_n\frac{F(n)}n\psi_Q(x-\log n)\ (\texttt{Fb}),\qquad \mathrm{L2err}(W)=\int_{\log N_1+3}^{\log N_2-3}\big(F(\lfloor e^x\rfloor)-\bar F_Q(x)\big)^2dx .
```
(i) For $`N_1\ge N_0`$ and $`x,x'\ge\log N_1+1`$: $`0\le\bar F_Q(x)\le 1+N_1^{-0.4}`$ and $`|\bar F_Q(x)-\bar F_Q(x')|\le 4Q|x-x'|`$.
(ii) For $`\eta\in(0,1/1000]`$ there is $`C`$ such that for every $`e\gt0`$ there is $`N_0`$ with, for $`W\in\mathcal W_\eta(N_0)`$,
```math
\mathrm{L2err}(W)\le C\sum_{N\in\mathcal N(W)}\int_{\mathrm{Band}_N}|F_N|^2+e|W|.
```
*Proof of (i).* $`\sum_n\psi_Q(x-\log n)/n=1+O(Q/e^x)`$ (Riemann sum, `riemann`), and $`\psi_Q`$ is $`Q^2`$-Lipschitz with support of width $`2/Q`$.
*Proof of (ii)* (`explicit_bound` with $`T=H_1`$, $`H'=H_1\log N_1`$, $`M=\lceil 20H'\rceil`$, $`d=N_1^{-0.005}`$). For $`x`$ in the range,
$`F(\lfloor e^x\rfloor)=\sum_{N\in\mathcal N}g(e^x/N)F(\lfloor e^x\rfloor)`$ and $`\bar F_Q=\sum_N\mathrm{Sm}_N(Q)`$, where
$`\mathrm{Sm}_N(r)(x)=\sum_ng(n/N)F(n)n^{-1}\psi_r(x-\log n)`$ (`sum_gw`, `sum_Sm_eq_Fb`). At each $`x`$ at most 4 values of $`N`$ contribute. Write
```math
g(e^x/N)F(\lfloor e^x\rfloor)-\mathrm{Sm}_N(Q)=\big[g(e^x/N)F(\lfloor e^x\rfloor)-\mathrm{Sm}_N(N/H')\big]+\big[\mathrm{Sm}_N(N/H')-\mathrm{Sm}_N(Q)\big].
```
Step 1 (`step1`). With $`m=\lfloor e^x\rfloor`$ and $`K_M(m)=\sum_{1\le h\le M}(|F(m+h)-F(m)|+|F(m-h)-F(m)|)`$,
```math
\big|\mathrm{Sm}_N(N/H')(x)-g(e^x/N)F(m)\big|\le\frac C{H'}\big(1+K_M(m)\big).
```
($`\psi_{N/H'}(x-\log n)`$ vanishes unless $`|n-e^x|\le M`$; the kernel sums to $`1+O(1/H')`$; $`g`$ moves by $`O(H'/N)`$; and each $`F(n)`$ differs from
$`F(m)`$ by a term of $`K_M`$, with weight $`\le N/(H'n)\le 2/H'`$.) Squaring, $`(1+K)^2\le 2+4MK`$ since $`K\le 2M`$, and $`\int K_M(\lfloor e^x\rfloor)dx\le 2M|W|\max_{h\le M}D_W(h)`$
(`int_Kf`), so this part is $`\le C|W|(H'^{-2}+\max_{h\le M}D_W(h))`$; $`M\le 21H'\le(\log N_1)^{C_3}`$ and Proposition D(2) makes it small.
v2's version of this step ("if $`F`$ is constant near $`e^x`$, the error is $`C/H'`$; the other $`x`$ have small measure") is false as stated and is
replaced by this averaged bound.
Step 2 (`plancherel_Sm`, `weight_bound`). By T11, $`\mathrm{Sm}_N(r)`$ has Fourier transform $`\mathrm{sinc}^2(t/2r)F_N(t)`$, so
```math
\int(\mathrm{Sm}_N(N/H')-\mathrm{Sm}_N(Q))^2dx=\frac1{2\pi}\int\big(\mathrm{sinc}^2(tH'/2N)-\mathrm{sinc}^2(t/2Q)\big)^2|F_N(t)|^2dt .
```
For $`|t|\lt N^{0.58}`$ the weight is $`\le(N^{0.58}/Q)^2\le d^2`$ and T4 bounds $`\int_{|t|\le N}|F_N|^2\le C`$. For $`|t|\gt N/H_1`$ the weight is
$`\le C(N/(H'|t|))^4`$, and T4 on dyadic ranges gives $`C(H_1/H')^4=C(\log N_1)^{-4}`$. The middle range is $`\mathrm{Band}_N`$. Sum over $`N`$ with
$`|\mathcal N(W)|\le 2|W|`$. ∎

**Proposition G** (`PropG`). For $`\eta\in(0,1/1000]`$ there is $`C`$ such that for every $`e\gt0`$ there is $`N_0`$ with: for all real
$`\beta`$, all $`\varepsilon,\varepsilon'\ge0`$, $`N_\varepsilon`$ with $`\mathrm{Ext}(\eta,\beta,\varepsilon,N_\varepsilon)`$, and all $`W\in\mathcal W_\eta(N_0)`$ with $`|W|\le 4\eta\log N_1`$,
$`E_WF\ge\beta-\varepsilon'`$, $`N_\varepsilon\le N_1^{1/2}`$:
$$\mathrm{L2err}(W)\le\big(C(\varepsilon+\varepsilon')+e\big)|W| .$$
*Proof.* Put $`c_S=\min(c_{10},c_{11})`$; a family with mass constant $`c_{10}`$ or $`c_{11}`$ also has mass constant $`c_S`$. Take $`S_2`$ from
Lemma 11 at $`K_2`$ and $`S_3`$ from Lemma 10 at $`(N_1^{0.45},1/100)`$. $`\mathrm{Band}_N\subset(\mathrm{Low}_N\setminus\mathcal U(S_2))\cup(\mathcal U(S_2)\cap\mathrm{Band}_N)`$
(`Band_split`). Lemmas 35, 30, 34, 29(a), 29(b). ∎

## 11. Low band

Fix $`W`$ and $`\tau\gt0`$. $`Y_5=N_1^{0.4}`$, $`\ell=\log Y_5`$, $`L=\tau\ell`$, $`W_y=W/Y_5`$, $`Q_n=N_1^{0.59}`$, $`Q_y=(N_1^{0.6})^{0.59}=N_1^{0.354}`$,
$`\bar F_n=\bar F_{Q_n}`$, $`\bar F_y=\bar F_{Q_y}`$ (`Y5`, `ell`, `Lt`, `Wy`). $`X=[\log N_1+3,\ \log N_2-3-2L]`$, $`X_y=X-\ell`$, $`|X|=|W|-6-2L`$ (`Xlen`).
```math
d(u)=\frac1{|X|}\int_{X_y}\big|\bar F_n(x+u)-\bar F_y(x)\big|dx\ (\texttt{dq}),\qquad\varrho(x,x')=\frac1{|X|}\int_X\big|\bar F_n(z+x)-\bar F_n(z+x')\big|dz\ (\texttt{rhoq}),
```
```math
\mathcal U_v=\lbrace u\in[\ell-1,\ell+L+1]:\ d(u)\le 2\sqrt v\rbrace\ (\texttt{Uset}).
```
For $`\tau\le\eta/4`$ and $`|W|\ge\eta\log N_1`$ we have $`L\le|W|/10`$, so $`|X|\ge|W|/2`$.

**Lemma 36 ($`S`$-average of $`d`$)** (`L36`). For $`\eta\in(0,1/1000]`$ and $`c_S\gt0`$ there is $`C`$ such that for all $`\tau\in(0,\min(1/100,\eta/4)]`$ and
$`e\gt0`$ there is $`N_0`$ with: for $`W\in\mathcal W_\eta(N_0)`$ with $`|W|\le 2.1\eta\log N_1`$, $`S`$ with $`\mathrm{Macro}(c_S,\tau,Y_5,\rho)`$, and
$`\varsigma_n,\varsigma_y,q\ge0`$ with $`\mathrm{L2err}(W)\le\varsigma_n|W|`$, $`\mathrm{L2err}(W_y)\le\varsigma_y|W|`$, $`E_W[\mathrm{bad}_S]/m_S\le q`$:
```math
\frac1{m_S}\sum_{s\in S}\frac{d(\log s)}s\le C\Big(q+\frac{\sqrt{\varsigma_n}}\tau+\sqrt{\varsigma_y}\Big)+e .
```
*Proof* (`L36_core`). For each $`s`$ and each $`x\in[\log z,\log(z+1))`$, $`z`$ integer:
$`|\bar F_n(x+\log s)-\bar F_y(x)|\le|\bar F_n(\log sz)-F(sz)|+|F(sz)-F(z)|+|F(z)-\bar F_y(x)|+4Q_n/z`$, using the Lipschitz bound and
$`|x+\log s-\log sz|\le 1/z`$. The cell has length between $`1/(2z)`$ and $`1/z`$. Summing with weights $`1/s`$:
the first term gives $`\sum_nr_S(n)|\bar F_n(\log n)-F(n)|/n`$ over $`n\in W`$ (`dilate_sum_le`). With $`r_S\le r_{\max}=2^{252}`$ pointwise (Lemma 14; $`S`$ is rough at a fixed power of
$`N_1`$) and Cauchy-Schwarz against $`\mathrm{L2err}(W)`$ (`L36_first`), it is $`\le 2r_{\max}(\sqrt{\varsigma_n}+\delta)|W|`$.
The second term is $`\le\Sigma_W\mathrm{bad}_S`$. The third is $`\le m_S(\sqrt{\varsigma_y}+3\delta)|W|`$ by Cauchy-Schwarz against $`\mathrm{L2err}(W_y)`$; the
$`x`$-range $`X_y`$ is the same for every $`s`$, so no comparison between $`W/s`$ and $`W/Y_5`$ is needed. Here $`\delta\to0`$ as $`N_1\to\infty`$. Divide by
$`m_S|X|`$ with $`m_S\ge c_S\tau`$ and $`|X|\ge|W|/2`$: the first term carries $`1/\tau`$ (v2 lost this factor). ∎

**Lemma 37** (`L37`). For $`\tau\le\eta/4`$ and $`N_1`$ large, $`|d(u)-d(u')|\le 8Q_y|u-u'|`$ for $`u,u'\in[\ell-1,\ell+L+1]`$.
(Substitute $`x\mapsto x-(u-u')`$: $`\bar F_y`$ moves by $`\le 4Q_y|u-u'|`$, and the two ends of $`X_y`$ cost $`\le 4|u-u'|/|X|`$.)

**Lemma 38 ($`\mathcal U_v`$ is thick)** (`L38`). For $`c_S\gt0`$ there is $`c_1\gt0`$ such that for $`\eta\le 1/1000`$, $`0\lt\tau\le\min(1/100,\eta/4)`$, $`0\lt v\le 1/4`$
there is $`N_0`$ with: for $`W\in\mathcal W_\eta(N_0)`$ and $`S`$ with $`\mathrm{Macro}(c_S,\tau,Y_5,\rho)`$ and $`m_S^{-1}\sum_ss^{-1}d(\log s)\le v`$, the set
$`\mathcal U_v`$ is compact and $`|\mathcal U_v|\ge c_1L`$.
*Proof.* $`d`$ is continuous, so $`\mathcal U_v`$ is compact. Call $`s`$ good if $`d(\log s)\le\sqrt v`$; by Markov the good $`s`$ carry mass
$`\ge m_S/2\ge c_S\tau/2`$. Put $`Y=Y_5`$, so $`Q_y=Y^{0.885}`$, and $`\Lambda=\sqrt v/(8Q_y)`$. For a good $`s`$, Lemma 37 puts the cell
$`[\ell+k\Lambda,\ell+(k+1)\Lambda)`$ containing $`\log s`$ inside $`\mathcal U_v`$. In terms of $`s`$ a cell is $`(x,xe^\Lambda]`$ with $`x\ge Y`$, and
$`x\Lambda\ge Y^{0.115}\sqrt v/8\ge Y^{1/100}`$ once $`Y^{0.105}\ge 16/\sqrt v`$; since $`S`$ is $`Y^{1/100}`$-rough, Lemma 12 bounds the mass of a cell by
$`400C_{12}\Lambda/\log Y`$. So at least $`c_S\tau\log Y/(800C_{12}\Lambda)`$ cells contain a good $`s`$, and they are disjoint subsets of $`\mathcal U_v`$:
$`|\mathcal U_v|\ge c_S\tau\log Y/(800C_{12})=c_1L`$ with $`c_1=c_S/(800C_{12})`$. ∎

**Packing and connectedness** (`chain_core`). Let $`L,c_1\gt0`$, $`U\subset[a,a+2L]`$ compact with $`|U|\ge c_1L`$, and $`\varrho`$ symmetric with the triangle
inequality on $`[0,L]`$. If $`\varrho(x,y)\le D`$ whenever $`x,y\in[0,L]`$, $`u,u'\in U`$, $`x-y=u-u'`$, then $`\varrho(0,x)\le(12/c_1+4)D`$ on $`[0,L]`$.
*Proof.* Take $`x_1,\dots,x_r\in[0,L]`$ with $`x_i+U`$ pairwise disjoint and $`r`$ maximal; all lie in $`[a,a+3L]`$, so $`r\le 3/c_1`$. By maximality each
$`x\in[0,L]`$ has $`x-x_i\in U-U`$ for some $`i`$, i.e. $`[0,L]=\bigcup C_i`$ with $`C_i=\lbrace x\in[0,L]: x-x_i\in U-U\rbrace`$ closed and $`\varrho(x,x_i)\le D`$ on $`C_i`$.
$`[0,L]`$ is connected, so the graph with an edge when $`C_i\cap C_j\ne\emptyset`$ is connected; along a path, $`\varrho(x_i,x_j)\le 2D`$ per edge. ∎

**Lemma 39** (`L39`, `rhoq_le_dq`). For $`c_1\gt0`$ there is $`C`$ such that for $`\eta\le 1/1000`$, $`0\lt\tau\le\eta/4`$, $`0\lt v\le1/4`$ with $`\tau\le\eta\sqrt v`$
there is $`N_0`$ with: for $`W\in\mathcal W_\eta(N_0)`$, if $`\mathcal U_v`$ is compact with $`|\mathcal U_v|\ge c_1L`$, then $`\varrho(0,x)\le C\sqrt v`$ for $`x\in[0,L]`$.
*Proof.* For $`x-y=u-u'`$ with $`u,u'\in\mathcal U_v`$, the substitution $`z=x'+u-x`$ moves the window of $`\varrho`$ onto $`X_y`$ up to a shift of at most
$`L+1`$, so $`\varrho(x,y)\le d(u)+d(u')+164(L+1)/|X|\le 4\sqrt v+C\tau/\eta`$. The hypothesis $`\tau\le\eta\sqrt v`$ makes $`D\le C\sqrt v`$. Apply
packing and connectedness with $`U=\mathcal U_v\subset[\ell-1,\ell+L+1]`$. ∎

**Lemma 40** (`L40`, `core`, `L3_int`). For $`\eta\in(0,1/1000]`$ there is $`C`$ such that for $`0\lt\tau\le\eta/4`$ and $`e\gt0`$ there is $`N_0`$ with: for
$`W\in\mathcal W_\eta(N_0)`$, $`|W|\le 2.1\eta\log N_1`$, $`\varsigma_n,r_0\ge0`$ with $`\mathrm{L2err}(W)\le\varsigma_n|W|`$ and $`\varrho(0,x)\le r_0`$ on $`[0,L]`$:
```math
E_WF\le C\big(r_0+\sqrt{\varsigma_n}+\tau/\eta\big)+e .
```
*Proof.* On $`A`$, $`F=f=0`$ off $`G_1`$, so Lemma 3 gives $`\int_z^{z+L}\big((1-g)+\gamma\big)\ge\alpha L-3`$ with $`g(x)=F(\lfloor e^x\rfloor)`$,
$`\gamma(x)=1_{G_1}(\lfloor e^x\rfloor)`$ (`L3_int`). Since $`g`$ is 0/1, $`g(z)(1-g(z+x))\le|g(z)-h(z)|+|h(z)-h(z+x)|+|h(z+x)-g(z+x)|`$ with $`h=\bar F_n`$.
Integrating over $`z\in X`$, $`x\in[0,L]`$ (`core`):
```math
\alpha\int_Xg\le 2\int_{\log N_1+3}^{\log N_2-3}|h-g|+\frac{3|X|}L+\int\gamma+r_0|X| .
```
Cauchy-Schwarz gives $`\int|h-g|\le\sqrt{\varsigma_n}|W|`$; $`\int\gamma\le|W|(\mu_W(G_1)+o(1))`$ is small by Proposition D(1); $`3/L\to0`$. Finally
$`E_WF\le|W|^{-1}\int_Xg+(6+2L+O(1))/|W|`$ and $`2L/|W|\le C\tau/\eta`$. Here $`C`$ depends on $`\alpha`$. ∎

**Proposition L** (`beta_eq_zero`, `PropL_F`, `PropL`). For $`\eta\in(0,1/1000]`$ the $`\beta`$ of section 8 is $`0`$. Hence for every $`\eta\gt0`$ and
$`\varepsilon\gt0`$ there is $`N`$ with $`\Sigma_Wf\le\varepsilon|W|`$ for every window with $`N_1\ge\max(3,N)`$ and $`|W|\ge\eta\log N_1`$.
*Proof.* Fix $`\gamma\gt0`$; we show $`\beta\le\gamma`$. Constants: $`c_{10}`$ (Lemma 10, used as $`c_S`$ in Lemmas 36 and 38), $`C_G`$ (Prop G), $`C_{36}`$, $`c_1`$ (Lemma 38), $`C_{39}`$, $`C_{40}`$; none depends on
$`\tau`$. Choose $`w=\min(1/2,\gamma/(5C_{40}C_{39}))`$, $`v=w^2`$; then $`\tau\le\min(1/100,\eta/4,\eta w,\gamma\eta/(5C_{40}),\sigma_y\eta/(4C_G))`$ with
$`\sigma_y=(v/4C_{36})^2`$; then $`\delta\gt0`$ small in terms of $`v,\tau,\gamma`$; then $`N_\varepsilon`$ with $`\mathrm{Ext}(\eta,\beta,\delta,N_\varepsilon)`$; then all $`N_0`$'s;
then $`W`$ from Lemma 26 with $`E_WF\ge\beta-\delta`$, $`|W|\le 2.1\eta\log N_1`$, $`N_1`$ large. Take $`S`$ from Lemma 10 at $`(Y_5,\tau)`$, $`\rho=53`$.
$`W_y\in\mathcal W_\eta`$ with $`|W_y|=|W|\le 3.5\eta\log(N_1^{0.6})`$. Lemma 27 at $`\chi=0.4`$ gives $`E_W\mathrm{bad}_S/m_S\le 3\delta`$ and
$`E_{W_y}F\ge\beta-2\delta-2\tau/\eta`$. Proposition G on $`W`$ and on $`W_y`$ gives $`\varsigma_n=2C_G\delta+\delta`$ and
$`\varsigma_y=C_G(3\delta+2\tau/\eta)+\delta`$, so $`\sqrt{\varsigma_n}/\tau\le v/(4C_{36})`$ and $`\sqrt{\varsigma_y}\le v/(4C_{36})`$. Lemma 36 gives
$`m^{-1}\sum s^{-1}d(\log s)\le v`$; Lemma 38 makes $`\mathcal U_v`$ thick; Lemma 39 gives $`\varrho(0,x)\le C_{39}\sqrt v`$; Lemma 40 gives
$`\beta-\delta\le E_WF\le C_{40}(C_{39}w+\sqrt{\varsigma_n}+\tau/\eta)+\gamma/5\le\gamma-\delta`$.
For $`f`$: $`f\le F+1_{G_1}`$, Proposition D(1), and cutting extends the bound to all lengths $`\ge\eta\log N_1`$ (with $`\eta`$ replaced by
$`\min(\eta,1/1000)`$). ∎

## 12. Natural density

$`\mathrm{bcount}(X)=\operatorname{card}(B\cap(X,2X])`$ (`bcount`).

**Lemma 41 (Turán-Kubilius, natural density)** (`L41`). There is $`C`$ with $`\sum_{X\lt n\le 2X}(r_T(n)-m_T)^2\le CJX`$ for $`J`$ blocks $`T`$, $`X\ge 1`$,
all $`s\le X^{0.1}`$. (As Lemma 15 with $`H=1`$ and counting measure; errors $`O(|T|^2)\le O(X^{0.2})`$.)

**Lemma 42** (`L42`). There is $`C`$ such that for $`J`$ blocks $`T`$, $`X\ge 2`$, every $`s\in T`$ in $`A`$ with $`s\equiv 2\bmod 3`$ and $`s\le X^{0.1}`$:
```math
\mathrm{bcount}(X)\thinspace m_T\le\sum_{s\in T}\mathrm{bcount}(X/s)+C\sqrt J\thinspace X+m_T .
```
*Proof.* $`\mathrm{bcount}(X)-1\le\sum_{X\lt n\le 2X}f(n-1)`$, and $`f(n-1)m_T\le f(n-1)r_T(n)+|r_T(n)-m_T|`$. For $`s\mid n`$, $`n=sy`$, Lemma 4 gives
$`f(sy-1)\le f(y)`$ ($`s\ne y`$ because $`s^2\le X\lt sy`$; if $`y\notin U`$ both vanish), so $`\sum_nf(n-1)r_T(n)\le\sum_s\mathrm{bcount}(X/s)`$. Cauchy-Schwarz
and Lemma 41 bound $`\sum|r_T-m_T|`$ by $`\sqrt{2X\cdot CJX}`$. ∎

**Lemma 43** (`L43`). There is $`C`$ such that for a θ-family $`S`$ at $`z\ge 4`$ and $`X\ge 1`$:
```math
\sum_{s\in S}\mathrm{bcount}(X/s)\le\frac{CX}{\log z}\thinspace\Sigma_{(X/z^{200},\thinspace2X/z]}f .
```
(Exchange the sums: for fixed $`y`$ the $`s`$ with $`X/s\lt y\le 2X/s`$ lie in $`(X/y,2X/y]`$, an interval of length $`X/y\ge z/2`$ since $`s\gt z`$; T3 counts them.)

**Proof of the theorem** (`bcount_small`, `bsum_small`, `card_A`, `hasDensity_two_thirds`). Let $`\varepsilon\gt0`$. Take $`c_{11},z_0`$ from Lemma 11, $`C_{42}`$,
$`C_{43}`$, and $`J=(j+1)^2`$ with $`C_{42}\sqrt J\le c_{11}J\varepsilon/3`$. Put $`e_i=200^i/(10\cdot 200^J)`$, $`z_i=X^{e_i}`$ ($`i\lt J`$), so $`z_i^{200}=z_{i+1}`$ and
$`z_{J-1}^{200}=X^{0.1}`$, and $`\eta=199e_0`$, $`\varepsilon_1=c_{11}\varepsilon/(600C_{43})`$. Let $`N`$ come from Proposition L for $`(\eta,\varepsilon_1)`$. For $`X`$ large,
take blocks $`S_i`$ from Lemma 11 at $`z_i`$ with $`\rho=53`$; $`T=\bigcup S_i`$ has $`m_T\ge c_{11}J`$. Each window $`(X/z_i^{200},2X/z_i]`$ has left end $`\ge X^{0.9}`$
and length $`\log2+199\log z_i\ge\eta\log(\text{left end})`$, so Proposition L and Lemma 43 give $`\sum_{s\in S_i}\mathrm{bcount}(X/s)\le 200C_{43}\varepsilon_1X`$.
Lemma 42 then gives $`\mathrm{bcount}(X)m_T\le\varepsilon Xm_T`$, i.e. $`\mathrm{bcount}(X)\le\varepsilon X`$ for $`X\ge X_0(\varepsilon)`$. Summing dyadically,
$`\operatorname{card}(B\cap[1,x])\le K_\varepsilon+\varepsilon x`$, and $`|\operatorname{card}(A\cap[0,n))-2n/3|\le 2+\operatorname{card}(B\cap[1,n])`$ because $`A\subset U`$ and $`|\operatorname{card}(U\cap[0,n))-2n/3|\le 2`$. ∎

The statement on Formal Conjectures' definitions is `E424.exact_density : Erdos424.generatedSet.HasPosDensity`, with $`A`$ = `Erdos424.generatedSet`
by definition.

## Appendix A. Where the constants come from

| Constant | Value or source |
|---|---|
| θ-family | $`s\in(z,z^{200}]`$, $`z`$-rough; $`\theta=1/100`$ |
| $`r_{\max}`$ | $`2^{335}`$ (Lemma 27), $`2^{224}`$ (Lemma 29(b)), $`2^{252}`$ (Lemma 36) |
| $`K_2`$, $`H_1`$, $`\xi`$ | $`(\log N_1)^{200000}`$, $`K_2^{200}`$, $`(\log N_1)^{100}`$ |
| cell threshold | $`(\log N_1)^{-200}=K_2^{-1/1000}`$ |
| $`Q`$, Band | $`N_1^{0.59}`$; $`N^{0.58}\le\vert t\vert \le N/H_1`$ |
| $`H'`$ in Lemma 35 | $`H_1\log N_1`$ |
| $`H`$ in Lemma 33/34 | $`\lfloor\log N_1/2\rfloor`$ |
| $`H`$ in Lemma 25 | $`J^6`$, with $`\sigma=J^2`$ |
| $`Y_5`$, $`S_3`$ scale | $`N_1^{0.4}`$; $`N_1^{0.45}`$ with $`\tau_3=1/100`$ |
| $`J`$ in section 7 | $`\lfloor L_2/20\rfloor`$ with $`L_2=\log\log N_1`$; $`z_j=\exp(L_2^3200^j)`$ |
| final scales | $`z_i=X^{200^i/(10\cdot200^J)}`$ |

## Appendix B. Changes from v2

Each item names the Lean declaration that has the correct form.

1. Windows are $`(N_1,N_2]`$ normalised by $`\log(N_2/N_1)`$, so dilation and concatenation are exact (`Win`, `L17_dilate`, `L17_family`).
2. Lemmas 13-16 are un-normalised and need no residue class and no size condition on $`s`$; errors are $`|T|^k/N_1`$ (`L13`-`L16`).
3. Section 2 of v2 (Korsky's input) is replaced by section 4 here (`Inp.exists_dense`, `Inp.inputK`); every exponent $`n\ge m_0`$ is good.
4. Lemma 8: the constant 280 is wrong; the statement has $`\exists C`$, and the characters are hidden in $`w`$ (`L8`).
5. T2: $`|\lambda^+|\le1`$ added (T3 needs it); the coefficient bound (c) only for $`\lambda^-`$ (`T2_brun_hooley`).
6. T3 sifts to $`z^{1/24}`$, not $`z^{1/12}`$ (`T3_rough_interval`).
7. T7 needs $`\lambda\le1`$ (`T7_second_derivative_sum`).
8. Lemma 9: $`P=\prod_{4\lt p\le K_0}p`$ and the explicit choice of $`K_0`$ (`L9`). Lemma 10 starts the scales at $`Y/a\ge Y`$ (`L10`).
9. Lemmas 18-24 assume an arbitrary upper bound $`x`$ for all $`\Delta_a`$ and conclude with $`\delta'=x+J^{-2}+\mathrm{edge}`$ (`Setup`, `dp`).
   No bound $`R\le\log N_2`$ (false in v2); $`R\le|T|\le\exp\sqrt{\log N_1}`$.
10. $`J`$ is bounded above by $`K\log\log N_1`$ too, otherwise $`J\cdot\mathrm{edge}`$ is not small (`exists_rig`).
11. Lemma 25: the bootstrap is applied to $`\delta'`$ itself (`L25`); the step uses $`\sigma\thinspace E(\cdot)^2+1/\sigma`$ instead of Cauchy-Schwarz (`shift_core`).
12. Proposition D(2) holds for every fixed power $`C_3`$; D(3) is unnormalised and needs no lower bound $`z_0`$ (`PropD`).
13. Lemma 26: ratio up to $`2.1\eta`$; v2's $`2\eta`$ is not reachable by cutting (`L26`, `cut_windows`). Then $`W_y`$ has ratio $`\le3.5\eta`$.
14. Lemma 27: tolerance $`e`$ fixed before $`N_0`$ replaces $`\varepsilon_E/\tau`$; (ii) reads $`-2\tau/\eta`$ (`L27`).
15. $`\mathcal N(W)`$ requires $`[N/4,16N]\subset[N_1,N_2]`$; $`\mathrm{L2err}`$ integrates over $`[\log N_1+3,\log N_2-3]`$ (`Win.dy`, `L2err`).
16. Lemma 29: hypotheses on the shifted fourth moments for each $`h\le 8H`$, error $`N_1^{-0.01}`$, $`\sqrt{yV}`$; variable $`\ell`$ handled by runs of
    constant $`\ell`$ (`L29`, `variance_sum`). Use (a) of Lemma 29 replaces "Hölder with Lemma 14" by $`rb\le u/2+(u/2)r^4+b/(2u)`$ (`L29a`, `pt_rb_le`).
17. Lemma 30 needs $`\xi\ge2`$ for $`sN_{v(s)}\in[N,2N)`$ (`scale_cell`).
18. Lemma 32: three cases merged into $`1_{j=j'}C(1+|u|)^{-2}+CY^{-0.015}`$ (`L32`).
19. Lemma 34: no parity split needed for the points $`k+\sigma`$; Proposition D(2) is used on $`W/s`$ (`L34`).
20. Lemma 35: v2's step (1) is false; replaced by the averaged bound with $`K_M`$ (`step1`, `int_Kf`). The bump is the triangle $`\psi_{N/H'}`$, so
    everything is T11 (`explicit_bound`).
21. Lemma 36: factor $`1/\tau`$ on $`\sqrt{\varsigma_n}`$ (missing in v2); the comparison of $`W/s`$ with $`W/Y_5`$ is not needed (`L36`).
22. Lemma 37: constant $`8Q_y`$ (`L37`). Lemma 38: $`\mathcal U_v\subset[\ell-1,\ell+L+1]`$ instead of $`\pm\lambda`$; $`c_1`$ from $`c_S`$ and Lemma 12 (`L38`).
23. Lemma 39: the hypothesis $`\tau\le\eta\sqrt v`$ replaces "absorbed in $`v`$"; the packing bound is $`(12/c_1+4)D`$ (`L39`, `chain_core`).
24. Lemma 40: proved by a direct averaging inequality (`core`) instead of v2's $`\bar F(1-\bar F)`$ argument.
25. $`v,\varsigma_n,\varsigma_y,q`$ are free reals with hypotheses (Lemmas 36-40), and the order of choices is the one in Proposition L (`beta_eq_zero`).
26. Final step: $`z_i=X^{200^i/(10\cdot200^J)}`$, ascending (`bcount_small`). Lemma 42 compares $`f(n-1)`$ with $`f(n/s)`$ through $`\mathrm{bcount}(X)-1\le\sum f(n-1)`$.
