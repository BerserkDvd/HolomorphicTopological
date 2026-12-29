# Specification
**Status.** The table in `README.md` says which of the numbered statements are proved. **Sources.** Sections 1, 3, 4 and 7 take notation and formulae from
arXiv:2403.13049 (Gaiotto–Kulp–Wu), cited as [GKW] with the section title. Costello–Gwilliam, *Factorization algebras in quantum field theory*, Volume 2, is [CG], with the numbers of the authors' draft of 27 October 2020. The mixed propagator, a suggestion of K. Costello, the weights $`I_\Gamma`$, U4 and U7 are from arXiv:2207.14321 (Budzik–Gaiotto–Kulp–Wu–Yu) for $`(H,T)=(2,0)`$, with a sketch for all $`(H,T)`$ in its section "Further Generalizations", and from [GKW] in general. The vector field $`\eta`$ and D1 are from [GKW, "Brackets and QFTs"] and arXiv:2306.01039 (Budzik–Gaiotto–Kulp–Williams–Wu–Yu), appendix "Maurer–Cartan Equations and Quantum Field Theories". In Wang–Williams, arXiv:2407.08667v3, U3 corresponds to Proposition 3.15, U6 and U8(d) to Propositions 3.21 and 3.22, U8(a) to Theorem 3.9 and U8(c) to Proposition 3.20. For $`T=0`$ see Wang, arXiv:2401.08113, with U7 as Theorem 7. D4 corresponds for $`(1,0)`$ to Theorem 3.15 of Li, arXiv:1612.01292, for $`(0,1)`$ to Theorem 3.10 of Grady–Li–Li, arXiv:1507.01812, and for $`T\ge2`$, in one direction, to Theorem 3.27 of Wang–Williams. In Costello's formalism D3 and D4 correspond to Proposition 12.0.3 and Lemma 10.2.2 of arXiv:0706.1533, for compact manifolds. There a local functional, the obstruction, has the role of $`\eta(g)`$, up to a sign. For BCOV theory on $`\mathbb C^H`$ D3 corresponds to Proposition 3.20 of Li–Wang, arXiv:2612.36741. **How the statements fit.** D1 follows from U7 with F1 and F2, D2 from U8(a), U8(b), D3 from U8(c), U8(d) with F1,
D4 from D2, D3, F3. D5 is formal. Analysis enters in U0–U2, U4–U8 and F3. Section 7: one defect, interfaces between two couplings, and other couplings which depend on the position. The numbers D7, D10, D11 and D14 to D20 are not used here.
## 1. Notation
Fix integers $`H,T\ge0`$ with $`d:=H+T\ge1`$. Let $`X=\mathbb R^T\times\mathbb C^H`$ with coordinates $`x=(x^{\mathbb C},\bar x^{\mathbb C},x^{\mathbb R})`$ [GKW, "Superspace Notation"].
- $`\mathcal A(X)`$ is the algebra of smooth forms in $`d\bar x^{\mathbb C}`$ and $`dx^{\mathbb R}`$ only, with differential
  $`\mathbf d=dx^{\mathbb R}\,\partial_{x^{\mathbb R}}+d\bar x^{\mathbb C}\,\partial_{\bar x^{\mathbb C}}`$.
- $`\mathrm{dvol}=\prod_{a=1}^H dx^{\mathbb C}_a/(2\pi i)`$, and $`X`$ is oriented so that $`\int_Xf\,\mathrm{dvol}\,\prod_{a=1}^Hd\bar x^{\mathbb C}_a\,\prod_{b=1}^Tdx^{\mathbb R}_b=1`$ for
$`f=\pi^{-T/2}\,e^{-x^{\mathbb R}\cdot x^{\mathbb R}-x^{\mathbb C}\cdot\bar x^{\mathbb C}}`$.
- For formal $`z\in\mathbb C^H`$, $`f(x+z):=\sum_n\prod_a\frac{(z^a)^{n_a}}{n_a!}\partial_{x^{\mathbb C}_a}^{n_a}f(x)`$.
- The **mixed propagator** [GKW, "Feynman Integrals"] is the form on $`X\times\mathbb R_{>0}`$, $`t`$ a Schwinger time,
  $`\mathcal P(x;t)=\pi^{-T/2}\,e^{-s\cdot s-x^{\mathbb C}\cdot y}\,\prod_{a=1}^H dy^a\,\prod_{b=1}^T ds^b`$ with $`y=\bar x^{\mathbb C}/t`$, $`s=x^{\mathbb R}/t^{1/2}`$. It has degree
  $`d`$ in the differentials $`d\bar x^{\mathbb C},dx^{\mathbb R},dt`$. Write $`\mathcal P=K_t+dt\wedge p_t`$ with $`K_t`$ and $`p_t`$ free of $`dt`$, and
  $`P_\varepsilon^L:=\int_\varepsilon^L p_t\,dt`$ for $`0<\varepsilon<L`$. Here $`p_t=\big(\sum_a\partial_{x^{\mathbb C}_a}\iota_{\bar a}+\tfrac14\sum_b\partial_{x^{\mathbb R}_b}\iota_b\big)K_t`$, where $`\iota_{\bar a}`$ and $`\iota_b`$ remove $`d\bar x^{\mathbb C}_a`$ and
  $`dx^{\mathbb R}_b`$ from the left. So up to sign $`P_\varepsilon^L`$ is $`\int_\varepsilon^L(Q^{GF}\otimes1)K_t\,dt`$ for the gauge fixing $`Q^{GF}`$ of a flat metric. The propagator of [CG, 7.2.5] is the same integral from $`0`$ to $`L`$. The formula for $`p_t`$ is `gaugeFix_heat` in [GaugeHeat.lean](HTProof/Universal/GaugeHeat.lean).
- **U0** (the propagator; (b) by integration). (a) $`(\mathbf d+dt\,\partial_t)\,\mathcal P=0`$. (b) $`\int_X\mathrm{dvol}\,K_t=1`$ for every $`t>0`$, and
$`\int_X\mathrm{dvol}\,K_t\,f\to f(0)`$ as $`t\to0`$ for bounded continuous $`f`$. (c) $`\mathbf d\,p_t=\partial_tK_t`$, hence $`\mathbf d\,P_\varepsilon^L=K_L-K_\varepsilon`$.
## 2. Layer A: analysis, without graphs and fields
- **A1** (Gaussian integrals). For a complex symmetric matrix $`S`$ with positive definite real part and $`b\in\mathbb C^n`$
  $`\int_{\mathbb R^n}e^{-x\cdot Sx+b\cdot x}dx=\pi^{n/2}\det(S)^{-1/2}e^{b\cdot S^{-1}b/4}`$, with the root which is positive for real $`S`$. This is analytic in $`(S,b)`$,
  derivatives are taken under the integral, and a polynomial factor $`p(x)`$ gives $`p(\partial_b)`$ of it. Let $`\kappa\mu>0`$, $`\mathrm{Re}\,\bar x\cdot Ax>0`$ for
  $`0\ne x\in\mathbb C^n`$, and $`f(x,y)=p(x,y)\,e^{-y\cdot Ax+b\cdot x+c\cdot y}`$. Then $`\int f(\kappa x,\mu\bar x)=(\kappa\mu)^{-n}\int f(x,\bar x)`$.
- **A2** (fibre integration of forms) commutes with the differential, up to a sign, for a form whose coefficients and their first derivatives have Gaussian decay along
  the fibre, locally uniformly on the base.
- **A3** (Stokes with corners). If a form is closed inside and continuous up to the boundary, its integrals over the faces add up to zero: on a box, and on a simplex
  blown up along all coordinate faces, in the coordinates of U5.
- **A4** (sectors). Let $`f`$ be measurable on $`(0,1]^N`$, and in the sector $`t_{\pi(1)}\le\dots\le t_{\pi(N)}`$ of every order $`\pi`$ let
  $`|f|\le C_\pi\prod_j(t_{\pi(j)}/t_{\pi(j+1)})^{a_{\pi,j}}`$, with $`t_{\pi(N+1)}:=1`$. If all $`a_{\pi,j}>-j`$, then $`\int|f|\le\sum_\pi C_\pi\prod_j(a_{\pi,j}+j)^{-1}`$.
- **A5** (limits). If functions $`f_{p,q}`$ obey A4 with the same $`C_\pi`$, $`a_{\pi,j}`$ and are continuous in $`(p,q)`$ for almost all $`t`$, so is $`\int f_{p,q}`$, and the limit
  $`p\to p_0`$ is uniform for $`q`$ in a compact space.
## 3. Layer U: universal integrals, without fields
### 3.1 Graphs
A **graph** $`\Gamma`$ is connected, with finite sets $`\Gamma_0`$ of vertices and $`\Gamma_1`$ of edges; an edge $`e`$ has an ordered pair $`e(0)\ne e(1)`$ of ends; multiple
edges are allowed. An **ordered graph** has total orders on $`\Gamma_0`$ and $`\Gamma_1`$. For $`S\subset\Gamma_0`$, $`\Gamma[S]`$ is the induced graph; $`\Gamma(S)`$ is $`\Gamma`$
with $`S`$ contracted to one vertex, without the edges in $`S`$. Both inherit the orders of $`\Gamma`$, and the new vertex is the last one. Put
$`\tau(\Gamma):=|\Gamma_1|-1-d\,b_1(\Gamma)=d\,|\Gamma_0|-(d-1)\,|\Gamma_1|-d-1`$ with $`b_1(\Gamma)=|\Gamma_1|-|\Gamma_0|+1`$. Then
$`\tau(\Gamma)=\tau(\Gamma[S])+\tau(\Gamma(S))+1`$. $`\Gamma`$ is **Laman** if $`\tau(\Gamma)=0`$ and $`\tau(\Gamma[S])\ge0`$ for $`|S|\ge2`$ ($d$-Laman in [GKW, "Graph
Combinatorics"] and in Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, section 6.3).
### 3.2 The forms
Attach a position $`x_v\in X`$ to each vertex, a Schwinger time $`t_e>0`$ and a formal shift $`z_e\in\mathbb C^H`$ to each edge, and put
$`\mathcal P_e:=\mathcal P(x_{e(0)}-x_{e(1)}+z_e;\,t_e)`$.
- *Plane-wave data.* Let $`v_*`$ be the last vertex, $`x_{v_*}=0`$, and $`\lambda_v\in\mathbb C^H`$ formal for $`v\ne v_*`$, with
$`\lambda_{v_*}:=-\sum_{v\ne v_*}\lambda_v`$. Put $`\omega_\Gamma(\lambda,z):=\int_{X^{\Gamma_0\setminus v_*}}\Omega_\Gamma(\lambda,z)`$,
$`\Omega_\Gamma(\lambda,z):=\prod_{v\ne v_*}\big[\mathrm{dvol}_v\,e^{\lambda_v\cdot x^{\mathbb C}_v}\big]\prod_e\mathcal P_e`$.
- *Test data.* Let $`a`$ be a smooth form on $`X^{\Gamma_0}`$ in the differentials $`d\bar x^{\mathbb C}_v,dx^{\mathbb R}_v`$, with all derivatives bounded and support in
$`\{x_{v_0}\in C\}`$ for a vertex $`v_0`$ and a compact $`C`$. For local vertices it is a product $`\prod_va_v(x_v)`$. Define $`\Omega_\Gamma[a](z):=\prod_v\mathrm{dvol}_v\;a\,\prod_e\mathcal P_e`$, $`w_\Gamma[a](z):=\int_{X^{\Gamma_0}}\Omega_\Gamma[a](z)`$,
$`W^{\varepsilon,L}_\Gamma[a](z):=\int_{[\varepsilon,L]^{\Gamma_1}}w_\Gamma[a](z)`$.
- Products are taken in the given orders, the box is oriented by the order of $`\Gamma_1`$, and everything is a formal power series in $`\lambda`$ and $`z`$. $`\omega_\Gamma`$ is
a form on $`\mathbb R_{>0}^{\Gamma_1}`$ of degree $`d\,b_1(\Gamma)`$; $`w_\Gamma[a]`$ has components of several degrees. Put $`\chi(m):=(-1)^{(d+1)m(m-1)/2}`$ ($=1$ for odd
$`d`$). The amplitude of $`\Gamma`$, the integral over the positions of the propagators $`P_\varepsilon^L`$ of the edges, in their order, times $`a`$, is
$`\chi(|\Gamma_1|)\,W^{\varepsilon,L}_\Gamma[a]`$. The sign comes from moving the $`dt_e`$ past the propagators.
### 3.3 Statements
- **U1** (closed; A2). $`d_t\omega_\Gamma=0`$, $`d_tw_\Gamma[a]=\pm w_\Gamma[\mathbf da]`$ ($\mathbf d$ in all positions).
- **U2** (projective; from U1 and contraction with the Euler vector field). $`\omega_\Gamma`$ is invariant under $`t\mapsto ct`$ and annihilated by contraction with $`\sum_et_e\partial_{t_e}`$. So it
descends to $`\mathbb P_\Gamma:=\mathbb R_{>0}^{\Gamma_1}/\mathbb R_{>0}`$, as a closed form $`\bar\omega_\Gamma`$ of degree $`\dim\mathbb P_\Gamma-\tau(\Gamma)`$, a top form exactly when $`\tau(\Gamma)=0`$.
- **U3** (vanishing; algebra). If $`\tau(\Gamma[S])<0`$ for some $`S`$ with at least two elements, then $`\prod_{e\in\Gamma[S]_1}\mathcal P_e=0`$, hence $`\Omega_\Gamma(\lambda,z)=0`$
and $`\Omega_\Gamma[a](z)=0`$.
- **U4** (symmetries; (a) algebra, and a change of variables if $`\pi`$ moves the last vertex of $`\omega_\Gamma`$; (b) and (c) by integration). (a) A permutation $`\pi`$ of the order of $`\Gamma_0`$ or of
$`\Gamma_1`$ multiplies $`\omega_\Gamma`$ and $`w_\Gamma[a]`$ by $`\mathrm{sgn}(\pi)^d`$, reversing an edge $`e`$ by $`(-1)^d`$, with $`-z_e`$ in place of $`z_e`$. (b)
$`\big(\lambda_v+\sum_{e(0)=v}\partial_{z_e}-\sum_{e(1)=v}\partial_{z_e}\big)\,\omega_\Gamma(\lambda,z)=0`$ for every $`v`$ [GKW, "Identities"]. (c)
$`\omega_\Gamma(c^{-1}\lambda,cz)=c^{-H\,b_1(\Gamma)}\,\omega_\Gamma(\lambda,z)`$. So the coefficient of each monomial in $`z`$ of degree $`m`$ is a polynomial in $`\lambda`$ of degree $`m+H\,b_1(\Gamma)`$.
- **U5** (faces; A1; not used below). $`\bar\omega_\Gamma`$ extends to a smooth form on the closed $`\mathbb P_\Gamma`$ blown up along all its coordinate faces, in the coordinates
$`\sqrt{t_e}`$: for each order $`e_1,\dots,e_m`$ of $`\Gamma_1`$ its coefficients in $`u_1,\dots,u_{m-1}`$, where $`\sqrt{t_{e_i}}=u_iu_{i+1}\cdots u_m`$, are smooth up to $`u_i=0`$. On the
face where the times of the edges in $`F`$ vanish it is $`0`$, unless $`F=\bigcup_j\Gamma[S_j]_1`$ with disjoint $`S_j`$ and connected $`\Gamma[S_j]`$. Then it is
$`\pm\prod_j\bar\omega_{\Gamma[S_j]}(\lambda+\partial;z)\boxtimes\bar\omega_{\Gamma'}(\lambda;z)`$, where $`\Gamma'`$ is $`\Gamma`$ with every $`S_j`$ contracted. Wang (arXiv:2401.08113, section 3.1) developed this compactification for holomorphic theories, motivated by the compactified configuration spaces of Fulton–MacPherson, Axelrod–Singer and Kontsevich cited there. The smooth extension is proved for test forms by Wang for $`T=0`$ and by Wang–Williams (arXiv:2407.08667v3, Proposition 3.18) for all $`(H,T)`$, and for plane waves and $`T=0`$ by Wang (Lemma 5) and, in the Jouanolou model, by Gui–Wang–Williams (arXiv:2510.26608, Proposition 2.16). For $`(0,1)`$ Brown–Hu–Panzer (arXiv:2406.12734, section 6.1), following Bloch–Esnault–Kreimer (math/0510011, Proposition 7.3), blow up fewer faces, and prove the smooth extension and the product formula (proofs of Theorems 6.7 and 6.8) for their Pfaffian form, which is the form here up to a factor (Balduf–Hu, arXiv:2503.09558). [GKW, footnote 19] suggests a blow-up of this kind and expects the product formula.
- **U6** (the weights). If $`\Gamma`$ is Laman, $`\int_{\mathbb P_\Gamma}\bar\omega_\Gamma(\lambda,z)`$ converges absolutely, coefficient by coefficient. Call it $`I_\Gamma(\lambda;z)`$;
here $`\mathbb P_\Gamma`$ is oriented by $`\prod_edt_e`$, contracted with $`\sum_et_e\partial_{t_e}`$ in the first slot. By U4 a permutation of the edges changes it by
$`\mathrm{sgn}(\pi)^{d+1}`$, and a permutation of the vertices by $`\mathrm{sgn}(\pi)^d`$.
- **U7** (quadratic identities; signs: section 6). If $`\tau(\Gamma)=1`$, and $`\tau(\Gamma[S])\ge0`$ for $`|S|\ge2`$, then
$`\sum_S\sigma(\Gamma,S)\,I_{\Gamma[S]}(\lambda+\partial;z)\cdot I_{\Gamma(S)}(\lambda;z)=0`$, over the $`S\subset\Gamma_0`$ with $`\Gamma[S]`$ and $`\Gamma(S)`$ Laman [GKW,
"Identities"]. $`I_{\Gamma[S]}`$ has the momenta and shifts of $`\Gamma`$, the new vertex of $`\Gamma(S)`$ carries $`\sum_{v\in S}\lambda_v`$, the sign $`\sigma(\Gamma,S)`$ depends only on
the orders, and $`\partial_v=\sum_{e(0)=v,e(1)\notin S}\partial_{z_e}-\sum_{e(1)=v,e(0)\notin S}\partial_{z_e}`$ acts on $`I_{\Gamma(S)}`$.
- **U8** (positive scales). For every ordered graph $`\Gamma`$, test data $`a`$ and $`L>0`$: (a) *Finiteness.* $`W^L_\Gamma[a](z):=\lim_{\varepsilon\to0}W^{\varepsilon,L}_\Gamma[a](z)`$
exists. (b) *Small scales.* If $`\Gamma`$ has an edge, $`\lim_{L\to0}W^L_\Gamma[a](z)=0`$. (c) *Stokes on the box; exact for $`0<\varepsilon<L`$.* Let
$`\mathsf U^{\varepsilon,L}_\Gamma[a]`$ and $`\mathsf L^{\varepsilon,L}_\Gamma[a]`$ be the signed sums of the integrals of $`w_\Gamma[a]`$ over the upper faces $`\{t_e=L\}`$ and the
lower faces $`\{t_e=\varepsilon\}`$ of the box. Then $`\mathsf U^{\varepsilon,L}_\Gamma[a]-\mathsf L^{\varepsilon,L}_\Gamma[a]=\pm\,W^{\varepsilon,L}_\Gamma[\mathbf d a]`$. On an
upper face the edge $`e`$ carries $`K_L`$, on a lower one $`K_\varepsilon`$. (d) *The bridge.* Both limits exist, and $`\lim_{\varepsilon\to0}\mathsf L^{\varepsilon,L}_\Gamma[a](z)`$
is the sum of the terms $`\sigma(\Gamma,S)\,I_{\Gamma[S]}(\lambda+\partial;z)\,\triangleright\,W^L_{\Gamma(S)}\big[a^{(S)}\big](z)`$ over the $`S`$ with $`\Gamma[S]`$ Laman. Here
$`\lambda_v`$ acts as the holomorphic gradient of $`a`$ in the position $`x_v`$, $`\partial_v`$ acts on the shifts of the edges leaving $`S`$ as in U7, and then $`a`$ is restricted to the
locus where the $`x_v`$, $`v\in S`$, coincide; this is $`a^{(S)}`$ on $`X^{\Gamma(S)_0}`$. For $`S=\Gamma_0`$ the term is $`(-1)^d`$ times $`\int_X\mathrm{dvol}`$ of $`I_\Gamma(\partial;z)`$
applied to $`a`$ and restricted to the diagonal.
## 4. Layer F: fields as spectators
### 4.1 Data
- **Fields.** A finite-dimensional $\mathbb Z/2$-graded complex vector space $`V`$ and an $`\eta\in V\otimes V`$ of parity $`d-1`$, nondegenerate (not needed in D1–D5, D8, D9, D12, D13 and D21 (a), (c)), such
  that $`P_\varepsilon^L(x_1-x_2)\,\eta`$ is graded symmetric in its two factors [GKW, "From Integrals to Brackets"]. For a Grassmann algebra $`S`$, a **test field** over $`S`$ is an
  even element $`\phi`$ of $`\mathcal A_c(X)\otimes V\otimes S`$, the form degree counting towards parity.
- **Local operators** are the polynomials in the letters $`\partial^n\phi_a`$ at a point, with holomorphic derivatives only. (For $`T=0`$ and the free differential $`\bar\partial`$, [CG,
  Lemma 9.2.0.1] shows that a holomorphically translation-invariant solution of the classical master equation is equivalent to one of this form.) They are
  $`\mathbb C1\oplus\mathrm{Op}`$ with $`\mathrm{Op}:=\bigoplus_{m\ge1}\mathrm{Sym}^m\big(V[[z]]\big)^\vee`$. **Interactions** are the elements of
  $`\mathrm{In}:=\mathrm{Op}/\sum_i\partial_i\mathrm{Op}`$, with the total derivatives $`\partial_1,\dots,\partial_H`$. The class of $`O`$ stands for
  $`I_O(\phi):=\int_X\mathrm{dvol}\,O(\phi)\in S`$, of parity $`|O|+d`$, where $`O(\phi)`$ is $`O`$ on the Taylor series $`z\mapsto\phi(x+z)`$, and $`I_{\partial_iO}=0`$. As local operators
  $`1`$ and $`\partial_iO`$ are not zero.
- A **parameter algebra** is a finite-dimensional graded-commutative algebra $`R=\mathbb C\oplus\mathfrak m`$ with nilpotent $`\mathfrak m`$ and a chosen even $`\hbar\in R`$.
  Let $`\mathfrak g(R)`$ and $`\mathfrak g'(R)`$ be the parts of $`\mathrm{In}\otimes\mathfrak m`$ of parity $`d`$ and $`d+1`$. The **couplings** over $`R`$ are the $`g\in\mathfrak g(R)`$, so
  $`I_g`$ is even. For an odd $`\theta`$ with $`\theta^2=0`$, $`R[\theta]`$ is a parameter algebra, and $`g+\theta\xi\in\mathfrak g(R[\theta])`$ for $`\xi\in\mathfrak g'(R)`$. The
  $\theta$-coefficient of $`A+\theta B`$ is $`B`$.
### 4.2 Contraction along a graph
Let $`O_1,\dots,O_n\in\mathrm{Op}\otimes R`$ be monomials in letters, placed at the vertices $`1,\dots,n`$. A **pairing** $`p`$ is a set of disjoint pairs of letters, the two letters of
a pair belonging to different operators; its graph $`\Gamma_p`$ has one edge for each pair. All pairs are first moved to the front, in the order of the edges. Pairing the generating
letters $`\phi_a(z_i)`$, $`\phi_b(z_j)`$ removes them, gives a factor $`\eta^{ab}`$ and sets the shift of the edge to $`z_e=z_i-z_j`$. The letters left at $`v`$ form the **remainder**
$`O^p_v`$. For a family $`J_\Gamma(\lambda;z)`$ indexed by ordered graphs, $`J_{\Gamma_p}(\partial;z)\triangleright(O_1,\dots,O_n)_p\in\mathrm{Op}\otimes R`$ results from substituting
these shifts, letting $`\lambda_v`$ act as the total derivative on $`O^p_v`$, and multiplying [GKW, "The BRST Anomaly"].
### 4.3 Definitions: the brackets, the eta function, the effective functional, the defect
```math
\ell_n(O_1,\dots,O_n):=(-1)^d\sum_{p\,:\,\Gamma_p\ \text{Laman}}\hbar^{\,b_1(\Gamma_p)}\,
\chi(|p|)\;I_{\Gamma_p}(\partial;z)\triangleright(O_1,\dots,O_n)_p ,\qquad
\eta(g):=\sum_{n\ge2}\frac1{n!}\,\ell_n(g,\dots,g)\in\mathfrak g'(R)\quad(g\in\mathfrak g(R)).
```
The sums run over the pairings that leave at least one letter, and are finite because $`\mathfrak m`$ is nilpotent. The factor $`(-1)^d`$ is that of the term $`S=\Gamma_0`$ in U8(d), and
$`\chi`$ is the sign of section 3.2. For a Laman graph $`|p|=1+d\,b_1(\Gamma_p)`$, so for $`d`$ even $`\chi`$ only replaces $`\hbar`$ by $`(-1)^{d/2}\hbar`$ here.
- **The effective functional.** For $`g\in\mathfrak g(R)`$, a test field $`\phi`$ and $`0<\varepsilon<L`$,
```math
W^{\varepsilon,L}(g)(\phi):=\sum_{n\ge1}\frac1{n!}\sum_{p\ \text{connected}}
\hbar^{\,b_1(\Gamma_p)}\,\chi(|p|)\;W^{\varepsilon,L}_{\Gamma_p}\big[a^p\big](z),\qquad a^p:=\prod_vO^p_v(\phi)(x_v),
```
over pairings of $`n`$ copies of $`g`$ that leave at least one letter. This is the sum over connected Feynman graphs with propagator $`P_\varepsilon^L\eta`$ and at least one external
leg; constants are dropped. Two letters of the same operator are not paired. Such a pair would give zero, because the pull backs of
$`P_\varepsilon^L(x_1-x_2)`$, $`K_L(x_1-x_2)`$ and their holomorphic derivatives to the diagonal $`x_1=x_2`$ vanish. This is not proved in Lean. The sign $`\chi(|p|)`$ puts the propagators in front of the remaining letters, as in Wick's theorem. The elements of $`S\otimes R`$ in $`a^p`$ are moved to
the right of its forms, and $`w_\Gamma[\alpha s]:=w_\Gamma[\alpha]\,s`$ for a form $`\alpha`$ and $`s\in S\otimes R`$.
- **The defect** of the master equation. $`\mathfrak D^{\varepsilon,L}(g)(\phi)`$ is the same sum with
$`\chi'(|p|)\big(\mathsf U^{\varepsilon,L}_{\Gamma_p}[a^p]\mp W^{\varepsilon,L}_{\Gamma_p}[\mathbf d a^p]\big)`$ in place of $`\chi(|p|)\,W^{\varepsilon,L}_{\Gamma_p}[a^p]`$, where
$`\chi'(m):=-(-1)^{(d+1)m(m+1)/2}`$. It is the left side of the quantum master equation for $`W=W^{\varepsilon,L}(g)`$, which reads $`QW+\hbar\Delta W+\tfrac12\{W,W\}=0`$ in [CG,
7.2.8], with the operator and the bracket of the kernel $`K_L`$. That these sums are $`Q`$, $`\hbar\Delta`$ and the bracket applied to the functional $`W`$ is not proved here. By U8(c) the defect is the sum of the lower faces with the same signs $`\chi'`$.
### 4.4 Statements
- **F1** (composition; combinatorics). Let $`J_\Gamma`$ and $`\mathcal W_\Gamma`$, for ordered graphs $`\Gamma`$, be power series in $`z`$ with the symmetries U4(a), U4(b), U6
of $`I_\Gamma`$, whose coefficients are polynomials in $`\lambda`$, for $`\mathcal W`$ also functionals of the remainders, as for $`\chi W`$. Let $`\eta_J`$ be $`\eta`$ with $`J`$ in
place of $`\chi I`$. By U4(b) it and the sum of the $`\mathcal W_{\Gamma_p}`$ are defined on interactions. For $`g\in\mathfrak g(R)`$ the
$`\sum_S\sigma(\Gamma_p,S)\,J_{\Gamma_p[S]}(\lambda+\partial;z)\triangleright\mathcal W_{\Gamma_p(S)}`$, over the $`S`$ with $`\Gamma_p[S]`$ Laman, summed over the connected
pairings that leave at least one letter, with the weights $`\hbar^{b_1(\Gamma_p)}/n!`$, add up, modulo total derivatives, to $`(-1)^d`$ times the $\theta$-coefficient of
the sum of the $`\mathcal W_{\Gamma_p}`$ at $`g+\theta\,\eta_J(g)`$. Here $`\theta`$ passes $`\mathcal W_\Gamma`$ with the parity $`d\,|\Gamma_0|+(d-1)\,|\Gamma_1|`$ of
$`W_\Gamma`$. For D3 take $`J=\chi I`$ and $`\mathcal W=\chi W`$: if $`\Gamma[S]`$ is Laman, $`\chi'(|\Gamma_1|)=(-1)^d\,\chi(|\Gamma[S]_1|)\,\chi(|\Gamma(S)_1|)`$.
- **F2** (total derivatives). $`\ell_n(\dots,\partial_iO,\dots)\in\sum_j\partial_j\mathrm{Op}\otimes R`$. So $`\ell_n`$ and $`\eta`$ are defined on $`\mathrm{In}`$ [from U4(b);
GKW, "Properties of $\lambda$-Brackets"].
- **F3** (faithfulness). $`I_O=0`$ on all test fields if and only if $`O\in\sum_i\partial_i\mathrm{Op}\otimes R`$.
## 5. Layer D: the deformation statements
The maps $`\eta:\mathfrak g(R)\to\mathfrak g'(R)`$ commute with morphisms of parameter algebras $`R`$; this family is the odd vector field of item 2 in [README.md](README.md#what-is-proved). The statements are
for all $`R`$, $`g\in\mathfrak g(R)`$, test fields $`\phi`$ and $`L>0`$.
- **D1** (eta squares to zero). The $\theta$-coefficient of $`\eta\big(g+\theta\,\eta(g)\big)`$ vanishes.
- **D2** (existence). (a) The integrals defining $`W^{\varepsilon,L}(g)(\phi)`$ converge absolutely. (b) Their sum has a limit $`W^L(g)(\phi)`$ as $`\varepsilon\to0`$. No
counterterm enters. (c) $`\lim_{L\to0}W^L(g)(\phi)=I_g(\phi)`$.
- **D3** (BRST variation). $`\mathfrak D^L(g)(\phi):=\lim_{\varepsilon\to0}\mathfrak D^{\varepsilon,L}(g)(\phi)`$ exists and equals the $\theta$-coefficient of
$`W^L\big(g+\theta\,\eta(g)\big)(\phi)`$, that is, minus the coefficient of $`\theta`$ written on the right, since $`W^L`$ is even. No equation on $`g`$ is assumed.
- **D4** (consistency). $`\eta(g)=0`$ if and only if $`\mathfrak D^L(g)=0`$ on all test fields, for one or for every $`L>0`$.
- **D5** (at a zero; formal). Let $`\eta(g_*)=0`$. Then $`h\mapsto\eta(g_*+h)`$ satisfies D1–D4 with $`g_*+h`$ in place of $`g`$. Its part linear in $`h`$ is a differential $`d_{g_*}`$ on
$`\mathrm{In}\otimes R`$ with $`d_{g_*}^2=0`$, and for a new parameter $`s`$ with $`s^2=0`$, $`\mathfrak D^L(g_*+sh)=0`$ if and only if $`d_{g_*}h=0`$. Its second and third derivatives at $`h=0`$ are a
bracket and a triple operation on $`\mathrm{In}\otimes R`$. Let $`X`$, $`Y`$ have the degrees $`m`$, $`n`$, that is, total parities $`d+1+m`$, $`d+1+n`$. For square-zero $`\xi`$, $`\zeta`$ of parities $`m+1`$, $`n+1`$,
here written on the right, the coefficient of $`\xi\zeta`$ in $`\eta(g_*+X\xi+Y\zeta)`$ is $`(-1)^{(m+1)n}[X,Y]`$. Then $`[X,Y]=-(-1)^{mn}[Y,X]`$, $`d_{g_*}[X,Y]=[d_{g_*}X,Y]+(-1)^m[X,d_{g_*}Y]`$, and the
Jacobi identity holds up to the homotopy given by the triple operation. If $`d_{g_*}X=d_{g_*}Y=0`$, a single $`Z`$ with $`\mathfrak D^L(g_*+X\xi+Y\zeta+Z\xi\zeta)=0`$ for all such $`\xi`$, $`\zeta`$ in all
parameter algebras $`R'`$ with a morphism $`R\to R'`$ exists if and only if $`[X,Y]`$ is in the image of $`d_{g_*}`$.
- **D6** (examples). For many theories the data $`(V,\eta,g)`$ are terms of the Lean structures, with a proof of $`\eta(g)=0`$ or a criterion for it. See [docs/Examples.md](docs/Examples.md).
## 6. Signs and orders
- Every sign is the Koszul sign of a reordering of odd symbols: the differentials $`d\bar x^{\mathbb C},dx^{\mathbb R},dt`$, elements of $`V`$, odd parameters;
  $`\mathrm{dvol}`$ is even. Fibre differentials are moved to the left, in their order. The Lean definitions of sections 1 and 3 fix the signs $`\pm`$ and
  $`\sigma(\Gamma,S)`$. All signs are derived here, so they can differ from those of [GKW]. The sign in U0(c) is the opposite of [CG, 7.2.3–7.2.5].
## 7. Linear defects
Let $`H=h+r`$ and $`T=t+s`$ with $`r+s\ge1`$, and $`p:=h+t`$. The defect is $`Y=\mathbb C^h\times\mathbb R^t\subset X`$ [GKW, "Further Structures and Defect Brackets" and "Defect Integrals"], for $`p=0`$ a point without fields of its own. That a defect adds to $`\eta`$ a vector field which changes only the couplings on the defect and depends on both kinds of couplings is from there, and so is the count of degrees behind the tight graphs below. The defect $`\mathfrak D`$ of the master equation in section 4.3 is called the anomaly here.
- **Data.** Besides $`(V,\eta)`$ there are fields $`V_Y`$ on $`Y`$ with their own pairing, as in section 4.1 for $`(h,t)`$; $`V_Y=0`$ is allowed. The letters on $`Y`$ are those of $`V_Y`$ and
the restrictions to $`Y`$ of the letters of $`V`$, with all their holomorphic derivatives. $`\mathrm{In}_Y`$ is $`\mathrm{In}`$ for these letters and the total derivatives along $`Y`$. The
couplings are pairs $`(g,\delta)`$, $`g\in\mathfrak g(R)`$, $`\delta\in\mathrm{In}_Y\otimes\mathfrak m`$ of parity $`p`$.
- **Graphs.** A pairing of $`b`$ copies of $`g`$ and $`a`$ copies of $`\delta`$ has a graph with $`b`$ bulk vertices in $`X`$ and $`a`$ defect vertices in $`Y`$. Two letters of $`V`$ are joined by a bulk edge with
$`\mathcal P_e`$, two of $`V_Y`$ by a defect edge with the propagator of $`Y`$. (A bulk edge between two defect vertices gives zero.) $`W_\Gamma`$ is defined as in section 3.2, and $`\chi(\Gamma)`$ is the sign
for which $`\chi(\Gamma)\,W^{\varepsilon,L}_\Gamma[\alpha]`$ is the integral of the propagators of the edges, in their order, times $`\alpha`$. For $`x`$ bulk and $`y`$ defect edges put
$`\chi'(\Gamma):=-(-1)^{(d-1)x+(p-1)y}\chi(\Gamma)`$. Without defect vertices these are the signs of sections 3.2 and 4.3, without bulk vertices the same with $`p`$ for $`d`$. With them
$`W^{\varepsilon,L}(g,\delta)`$ and $`\mathfrak D^{\varepsilon,L}(g,\delta)`$ of test fields for $`V`$ and $`V_Y`$ are defined as in 4.3, for $`n`$ copies of $`g+\delta`$ with $`1/n!`$.
- **The vector field.** Let $`\tau(\Gamma):=d\,b+p\,a-(d-1)x-(p-1)y-1-p`$ if $`\Gamma`$ has a defect vertex, and as in section 3.1 if not. $`\Gamma`$ is **tight** if it is connected,
has a defect vertex, $`\tau(\Gamma)=0`$, $`\tau(\Gamma[S])\ge0`$ for all $`S`$ for which $`\Gamma[S]`$ has an edge, and all edges between defect vertices are defect edges. For such graphs
$`I_\Gamma`$ is defined as in U6, with a defect vertex last, at position zero. As in U8(d), the whole graph contributes to the limit of the lower faces $`\sigma(\Gamma)`$ times the
integral over $`Y`$ of $`I_\Gamma(\partial;z)`$ applied to $`\alpha`$, restricted to the diagonal, with $`\sigma(\Gamma):=(-1)^{p(1+(d-1)x)}`$. Then
```math
\eta_Y(g,\delta):=(-1)^p\sum_{a\ge1,\,b\ge0}\frac1{a!\,b!}\sum_{q\,:\,\Gamma_q\ \text{tight}}\hbar^{\,b_1(\Gamma_q)}\,
\chi'(\Gamma_q)\,\sigma(\Gamma_q)\;I_{\Gamma_q}(\partial;z)\triangleright(g,\dots,g,\delta,\dots,\delta)_q .
```
At least one letter is left. $`\eta_Y(0,\delta)`$ is $`\eta`$ of section 4.3 for the letters on $`Y`$, paired as in $`V_Y`$.
- **D8** (a theory with a linear defect). D1–D4 hold for pairs, with $`I_g+\int_Y\delta`$ for $`I_g`$ and $`(\eta,\eta_Y)`$ for $`\eta`$: $`\mathfrak D^L(g,\delta)`$ is the $\theta$-coefficient of $`W^L`$ at
$`(g,\delta)+\theta(\eta(g),\eta_Y(g,\delta))`$. It is zero on all test fields, for one or every $`L>0`$, if and only if $`\eta(g)=0`$ and $`\eta_Y(g,\delta)=0`$.
- **D9** (single edges). Let $`F`$ and $`E`$ be densities of parity $`d`$ on $`X`$ and $`p`$ on $`Y`$. Suppose that $`s\ge2`$; or that the letters of $`V`$ are of two kinds, only letters of different kinds are paired,
each term of $`F`$ has at most one letter of the first kind and $`E`$ has none. Let the odd derivation $`\{F,\cdot\}`$ commute with all $`\partial_i`$, map $`\phi_a`$ to $`\sum_b\eta^{ba}\delta F/\delta\phi_b`$
(left derivatives) and be zero on $`V_Y`$. Then for even $`x,y\in\mathfrak m`$ $`\eta_Y(F\otimes x,E\otimes y)=(-1)^d\{F,E\}\otimes xy+\eta_Y(0,E\otimes y)`$, up to constants and total derivatives. For $`H=0`$,
$`t\ge1`$, $`s\ge2`$ the vanishing of the other graphs corresponds, if every bulk vertex has at least three edges, to Lemma 4 of Turchin–Willwacher, arXiv:1409.0163, and for $`s>t`$ to Lemma 10.2 of Lambrechts–Volić, arXiv:0808.0457.
- **D12** (coefficients outside $`\mathfrak m`$). Let $`p\ge1`$ and $`g\in\mathfrak g(R)`$. Let $`\delta`$ of parity $`p`$ be the sum of an element of $`\mathrm{In}_Y\otimes\mathfrak m`$ and one of
$`\mathrm{In}_Y\otimes R`$ without letters of $`V_Y`$. The sums of D8 are finite. D8 holds, D9 for $`\delta=E\otimes y`$, and $`\eta_Y(g,\delta)\in\mathrm{In}_Y\otimes\mathfrak m`$.
- **D13** (an interface, also called a wall, between two couplings of the bulk). Let $`(r,s)=(0,1)`$, $`p\ge1`$, $`X_\pm:=\{\pm u>0\}`$ for the coordinate $`u`$ normal to $`Y`$, $`g_-,g_+\in\mathfrak g(R)`$, and
$`\delta`$ as in D12. $`W^L`$ and $`\mathfrak D^L`$ are the sums of D8 in which each bulk vertex carries $`g_-`$ or $`g_+`$ and is integrated over $`X_-`$ or $`X_+`$. In the terms of $`\mathfrak D^L`$ with $`\mathbf d`$
the test fields are differentiated, but not the step functions of $`X_\pm`$. The integrals over the positions and then those over the times converge absolutely. $`W^L`$ exists, without counterterms, and tends to $`\int_{X_-}g_-+\int_{X_+}g_++\int_Y\delta`$ as $`L\to0`$. There
is exactly one $`\eta_Y=\eta_Y(g_-,g_+,\delta)`$ in $`\mathrm{In}_Y\otimes\mathfrak m`$ such that $`\mathfrak D^L`$ is, for all test fields and $`L>0`$, the $\theta$-coefficient of $`W^L`$
at $`g_\pm+\theta\,\eta(g_\pm)`$ and $`\delta+\theta\,\eta_Y`$. The three components square to zero, D4 holds for them, and for $`g_-=g_+`$ they are those of D12. Formula, for any
representatives of $`g_\pm`$: add to $`V`$ an even $`e`$ and an $`f`$ with $`\eta^{fe}=1`$. Then $`\eta_Y`$ is $`\eta_Y\big(g_-+e\,(g_+-g_-),\,\delta+(-1)^pf\big)`$ of D12 at $`e=\frac12`$,
$`\partial_ie=0`$. If $`g_+-g_-`$ and $`\delta`$ contain only bulk fields from a set of unpaired ones and each term of $`g_-`$ at most one other bulk field, it is $`(-1)^p(g_+-g_-)|_Y+\eta_Y(g_-,g_-,\delta)`$, and $`(-1)^p(g_+-g_-)|_Y+\eta_Y(0,\delta)`$ if there are no other bulk fields.
- **D21** (couplings which depend on the position). Let $`p\ge1`$. Add to $`V`$ finitely many fields $`f_{m,I}`$ of parity $`p+|I|`$, $`I\subset\{1,\dots,h\}`$, and $`e_{m,I}`$, paired only by $`\eta^{ef}=1`$. For
$`O_{m,I}`$ of parity $`p+1+|I|`$ and finitely many even $`k_{m,n}\in R`$ let $`\hat F:=F+\sum_{m,I}e_{m,I}(O_{m,I}-\sum_{j\notin I}\pm\partial_jf_{m,I\cup j})`$, with the sign $`(-1)^{|\{i\in I:\,i<j\}|}`$,
and $`\hat\delta:=\delta+\sum_{m,n}k_{m,n}\partial^nf_{m,\emptyset}`$ with normal derivatives $`\partial^n`$. In graphs $`e_{m,\emptyset}`$ becomes $`(-1)^{p(r+s-1)+rt}\sum_nk_{m,n}(-\partial)^n\omega`$,
$`\omega`$ the propagator of $`\mathbb C^r\times\mathbb R^s`$ integrated over the times, up to a factor and the scale of $`u`$ the generalized Bochner–Martinelli kernel (Wang–Williams, arXiv:2407.08667v3,
Definition 3.3): $`-\frac12\operatorname{sign}u`$ for $`(r,s)=(0,1)`$, $`-1/z`$ for $`(1,0)`$, a monopole for $`(1,1)`$. (a) For even $`x\in\mathfrak m`$ and two kinds of letters as in D9, none of the first kind in
$`O_{m,I}`$, $`g`$, $`\delta`$, $`\eta_Y(g+\hat F\otimes x,\hat\delta)=\eta_Y(g+F\otimes x,\delta)+(-1)^d\sum_{m,n}(\partial^nO_{m,\emptyset})|_Y\otimes xk_{m,n}`$. (b) If also $`\eta`$ is nondegenerate,
$`\{F,O_{m,I}\}=\sum_{j\notin I}\pm\partial_jO_{m,I\cup j}`$ and $`F`$ defines a theory, that is $`\eta(F\otimes x)=0`$ for all $`R`$ and even $`x\in\mathfrak m`$, so does $`\hat F`$. (c) For all $`V`$, $`g`$, $`\delta`$
over $`\mathfrak m`$ and even $`j_m\in\mathfrak m`$ with $`j_m\mathfrak m=0`$ the terms $`e_{m,\emptyset}O_m\otimes j_m`$ and $`\partial^nf_{m,\emptyset}\otimes k_{m,n}`$, $`O_m`$ of parity $`p+1`$, change $`\eta(g)`$ by
zero and $`\eta_Y(g,\delta)`$ by $`(-1)^d\sum_{m,n}(\partial^nO_m)|_Y\otimes j_mk_{m,n}`$.
- **D22** (two topological directions as a holomorphic one; Gwilliam–Rabinovich–Williams, arXiv:2107.06734, section 2.1, and [GKW, "Mismatching Twists…"]). Let $`T\ge2`$, $`\eta`$ nondegenerate, and $`F`$ a
density of parity $`H+T`$ with $`\{F,F\}=0`$ up to total derivatives. On $`\mathbb C^{H+1}\times\mathbb R^{T-2}`$, $`z`$ the new coordinate, let $`X_j`$ have the parity of $`\phi_j`$, and let $`b^j`$ be paired only
by $`\eta^{b^jX_j}=1`$. Then $`F_\kappa:=\sum_jb^j\{F,\phi_j\}(X)+\frac\kappa2\sum_{i,j}\omega_{ij}X_i\partial_zX_j`$, with $`\sum_i\eta^{ki}\omega_{ij}=(-1)^{(H+T+1)|\phi_k|}\delta_{kj}`$, defines a
theory for all $`\kappa\in\mathbb C`$.
- **Not stated here.** Operations with ordered points on a line. Quadratic terms in $`\delta`$ at which the fields of the bulk jump, and boundary conditions. The algebra of local
operators on the defect. Several defects, corners, and curved or inclined defects. Scheme independence. Fields on one side of a wall.
Factorization algebras. $`L\to\infty`$.
