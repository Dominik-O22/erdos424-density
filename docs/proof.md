# Hofstadter's set has natural density 2/3 (Erdős 424), proof v3

*Part 1 of 3: [part 1](proof.md) (overview, notation, tools, input, rough elements), [part 2](proof-2.md) (sections 6 to 9), [part 3](proof-3.md) (sections 10 to 12, appendices). Split because GitHub renders at most about 1,300 formulas per page. Notation and lemma numbers run through all three parts.*

Status: 2 December 2026. Written by an AI agent from the Lean proof, then refereed by a second AI agent against the Lean statements; no human
has read it. The Lean proof is `E424.hasDensity_two_thirds` and `E424.exact_density`, verified by the erdosproblemaday.com referee on
2 December 2026 (commit d92fc26, branch `formal-conjectures`). Every lemma below carries the name of the Lean declaration it transcribes.
Where this text and the Lean differ, the Lean is right and this text has an error. It supersedes [proof-outline.md](proof-outline.md) (v2);
the differences are listed in Appendix B (part 3).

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
$`r_S(n)=\mathrm{card}\thinspace \lbrace s\in S: s\mid n\rbrace`$. A θ-family at $`z`$ (`IsFam`) is a set $`S`$ of $`z`$-rough integers in $`(z,z^{200}]`$. The name is the Lean's: with $`\theta=1/100`$, a family
of integers near $`Y`$ is $`Y^\theta`$-rough, so it is a θ-family at $`z=Y^\theta`$ as long as it stays below $`Y^2`$. $`J`$ blocks (`IsBlocks`) is a
union $`T=S_0\cup\dots\cup S_{J-1}`$ of θ-families at $`z_0,\dots,z_{J-1}`$ with $`z_j\ge 3`$ and $`z_j^{200}\le z_{j+1}`$; elements of different
blocks are coprime and the blocks are disjoint. $`\mathrm{bad}_S(n)=\mathrm{card}\thinspace \lbrace s\in S: s\mid n,\ F(n)\ne F(n/s)\rbrace`$ (`badCount`).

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
$`\sum_d\lambda^+_d\mathrm{card}\thinspace \lbrace n\in(x,x+y]: d\mid n\rbrace\le y\sum_d\lambda^+_d/d+\mathrm{card}\thinspace \lbrace d\le w^{12}\rbrace\le Cy\log K/\log w+z^{1/2}`$, using $`|\lambda^+_d|\le 1`$, and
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
N_d:=\mathrm{card}\thinspace \lbrace(v,c)\in\mathcal Z\times\mathcal C:\ d\mid s(Qv-c)\rbrace=\frac1d\Big(|\mathcal Z||\mathcal C|+\sum_{e\mid d,\ e\gt1}w(e)\Big)\qquad(d\ge1,\ (d,6P)=1),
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
$$\mathrm{card}\thinspace \lbrace s\in A\cap(aX,bX]:\ s\equiv\rho\bmod 54,\ s\ \text{is}\ X^{1/100}\text{-rough}\rbrace\ \ge\ cX/\log X .$$
*Proof.* Fix $`\kappa,K`$ from the Corollary, $`\alpha`$ from Lemma 3, $`c_2,C_2,K_T`$ from T2 ($`c,C,K`$ there), $`C_8`$ from Lemma 8, and
$`C_{10}`$ from T10 (the constant in $`\prod_{u\lt p\le v}(1-1/p)^{-1}\le C_{10}\log v/\log u`$). Choose $`K_0\ge\max(K_T,7,C_2^4)`$ with
$`C_2\sqrt{C_8/(\alpha\kappa)}(1-2^{-3/4})^{-1}(K_0/2)^{-3/4}\le c_2/2`$, then $`P=\prod_{4\lt p\le K_0}p`$ (squarefree, coprime to 6, $`35\mid P`$), $`k`$ from Lemma 7,
$`g=6^k`$, $`a=\min(1,10g\alpha)`$, $`b=84g`$. For $`X`$ large put $`z=X^{1/100}`$, pick a good exponent with $`Q=q^n\in[X^{1/3},X^{2/3}]`$ (possible as
$`X^{1/3}\ge q^{K+1}`$), $`Z=X/Q`$, $`\mathcal Z=A\cap(\alpha Z/2,Z]`$, $`\mathcal C`$ from the Corollary. Each $`x=Qv-c`$ ($`v\in\mathcal Z`$, $`c\in\mathcal C`$) is in $`A`$, exceeds 14, and
determines $`(v,c)`$; so $`s(x)\in A`$, $`s(x)\equiv\rho`$, $`s(x)\in(aX,bX]`$, and the map $`(v,c)\mapsto s(Qv-c)`$ is injective. Since $`84P\mid s+1`$, $`s`$ has no prime factor
$`\le K_0`$, so $`s`$ is $`z`$-rough as soon as $`(s,\mathcal P)=1`$, $`\mathcal P=\prod_{K_0\lt p\le z}p`$. By T2 and Lemma 8, with $`\Pi=|\mathcal Z||\mathcal C|\ge\alpha\kappa X/2`$,
```math
\mathrm{card}\thinspace \lbrace(v,c): (s,\mathcal P)=1\rbrace\ge\sum_{d\mid\mathcal P}\lambda^-_dN_d=\Pi\sum_d\frac{\lambda^-_d}{d}+\sum_{e\mid\mathcal P,\ e\gt1}w(e)\sum_{d\mid\mathcal P,\ e\mid d}\frac{\lambda^-_d}{d}.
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

