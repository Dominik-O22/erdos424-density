# Hofstadter's set has natural density 2/3 (Erdős 424), proof v3, part 2

*Part 2 of 3: [part 1](proof.md) (overview, notation, tools, input, rough elements), [part 2](proof-2.md) (sections 6 to 9), [part 3](proof-3.md) (sections 10 to 12, appendices). Split because GitHub renders at most about 1,300 formulas per page. Notation and lemma numbers run through all three parts.*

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
\mathrm{bad}_S(n)=\sum_{s\mid n}F(n/s)-F(n)r_S(n)+2\thinspace\mathrm{Bad}^+(n),\qquad\mathrm{Bad}^+(n)=\mathrm{card}\thinspace \lbrace s\mid n: F(n)\gt F(n/s)\rbrace.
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

