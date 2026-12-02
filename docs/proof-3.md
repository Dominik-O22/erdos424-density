# Hofstadter's set has natural density 2/3 (Erdős 424), proof v3, part 3

*Part 3 of 3: [part 1](proof.md) (overview, notation, tools, input, rough elements), [part 2](proof-2.md) (sections 6 to 9), [part 3](proof-3.md) (sections 10 to 12, appendices). Split because GitHub renders at most about 1,300 formulas per page. Notation and lemma numbers run through all three parts.*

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

$`\mathrm{bcount}(X)=\mathrm{card}\thinspace (B\cap(X,2X])`$ (`bcount`).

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
$`\mathrm{card}\thinspace (B\cap[1,x])\le K_\varepsilon+\varepsilon x`$, and $`|\mathrm{card}\thinspace (A\cap[0,n))-2n/3|\le 2+\mathrm{card}\thinspace (B\cap[1,n])`$ because $`A\subset U`$ and $`|\mathrm{card}\thinspace (U\cap[0,n))-2n/3|\le 2`$. ∎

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
