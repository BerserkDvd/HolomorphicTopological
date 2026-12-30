# Examples

This note belongs to statement D6 of [SPEC.md](../SPEC.md). Theories with a defect are in [DefectExamples.md](DefectExamples.md), and
theories of matrices for all sizes at once, among them quiver gauge theories, in [Matrices.md](Matrices.md). "Exists" means: for the density `F` the coupling `F ⊗ r`
solves `η = 0` over every parameter algebra and for every even formal parameter `r` (`Consistent`). By the
[existence theorem](Existence.md) it then defines a perturbative theory at every scale. "Theory" means perturbative, on
flat space and with arbitrary complex levels: global anomalies and the quantization of levels are not seen. `H` is the
number of holomorphic directions and `T` the number of topological ones. The identifications with twists of
supersymmetric theories are not formalized. All `L` and `V` are finite-dimensional, and the matter in `V` is even. Every free
theory in the tables has a nondegenerate pairing.

## One theory for every pair with `0 < H+T ≤ 3`

Build the [downstream project](../scripts/BulkExamples/BulkExamples.lean) with `lake -d scripts/BulkExamples build`.
`BulkExamples.coverage` gives a nonzero interaction class and a nonzero formal coupling at every pair below.
For every even coefficient in the nilpotent ideal `Model.solve` gives a solution of $`\eta(g)=0`$, and with it the existence theorem and the quantum BRST differential on interactions.

| (H,T) | Interaction | Lean model | Why it is consistent |
| --- | --- | --- | --- |
| (0,1) | Quantum mechanics with constraint $`qp`$ | `mechanics` | every term of $`\eta`$ contains $`c^2=0`$ |
| (1,0) | One even and one odd matter field of charge one | `paired` | the two one-loop anomalies cancel |
| (0,2) | Landau–Ginzburg with potential $`XYZ`$ | `landau` | no two letters of the density are paired |
| (1,1) | Gauged $`XYZ`$ with charges $`1,-1,0`$ | `gaugedXYZ` | the potential is neutral |
| (2,0) | Abelian chiral matter with charges $`1,5,-7,-8,9`$ | `chiral` | the cubic one-loop anomaly cancels |
| (0,3), (1,2) | Chern–Simons with the cross product on $`\mathbb C^3`$ | `chernSimons` | Jacobi identity |
| (2,1) | Heisenberg BF | `bf` | no two letters of the density are paired |
| (3,0) | Charges $`59,158`$ on even fields and $`133,134`$ on odd fields | `quartic` | the quartic one-loop anomaly cancels |

So at (0,2) and (2,1) there are no graphs with edges, and the examples with $`T=0`$ test the cancellation of loops. The
project also has densities which do not define a theory, for example one charged field for $`T=0`$ (`anomalous`) and the charges of `quartic` for $`(H,T)=(1,0)`$ (`quartic_fails_in_one`).

## Theories which exist

Each line of the table is a theorem. Import the module in the last column. The names are in the namespace
`HTProof.Pairing.Examples`. These theorems are not
re-exported by `HTProof.Bulk`. A condition "if and only if" is about `F ⊗ r` itself, without corrections of `F` of higher order. For
corrections of the last order see [Corrections.lean](../scripts/BulkExamples/BulkExamples/Corrections.lean).

**Sources.** Most of these theories are known, and for many lines so is their existence, in other formulations. The headers of
most modules say more. For `T = 0` see also those of `AbelianAnomaly` and `HolomorphicGauge`.

- *Chern–Simons theories:* Axelrod–Singer (hep-th/9110056, hep-th/9304087) for `(0,3)`, on closed three-manifolds, Costello (arXiv:0706.1533, Theorem 15.2.1), who follows
  Kontsevich, for `H = 0` and `T ≥ 2`, Costello (arXiv:1303.2632) for `(1,2)`, for semisimple `L` in Theorem 5.2.1 and for every `L` with an invariant pairing by section
  0.16, and Wang–Williams (arXiv:2407.08667v3, Corollary 3.28) for all `T ≥ 2`. Theorem 3.27 there gives existence for all classical theories with `T ≥ 2`. For the
  density which D22 makes from them existence is proved by Gwilliam–Williams (arXiv:1910.05230, Theorem 5.1) for `(1,1)` and by Costello (arXiv:1303.2632, Theorem 5.2.1)
  for `(2,0)`. For the classical `(0,3)` theory Barnich–Henneaux (hep-th/9304057, section 5) showed that the Jacobi identity is necessary.
- *Theories with at most one momentum (defined below the table) in each term, `T ≥ 1`:* Gwilliam–Williams (arXiv:1910.05230, Theorem
  5.1) for `(1,1)` and Lie or `L_∞` algebras with a nondegenerate invariant pairing, and Gwilliam–Rabinovich–Williams
  (arXiv:2107.06734, Theorem 5.1) for every `T ≥ 1`. The second theorem is at one loop, and they note that BF theory has no graphs
  with more loops (section 1). For this Gwilliam–Williams (section 1.1) refer to Cattaneo and Mnev.
- *Twists of supersymmetric gauge theories:* Johansen (hep-th/9403017), Costello (arXiv:1111.4234), Kapustin (hep-th/0612119),
  Källén–Zabzine (arXiv:1202.1956), Aganagic–Costello–McNamara–Vafa (arXiv:1706.09977), Costello–Dimofte–Gaiotto (arXiv:2005.00083)
  and Elliott–Safronov–Williams (arXiv:2002.10517).
- *Existence for `(2,0)`:* Costello (arXiv:1111.4234, Corollary 16.6.3) for the pure `N=1`, `N=2` and `N=4` theories of a simple group,
  and again for `N=1` (arXiv:1303.2632, section 16), Saberi–Williams (arXiv:1910.04120, Proposition 7.1) for `N=2` with matter,
  Gwilliam–Rabinovich–Williams (arXiv:2107.06734, Proposition 6.5) for the pure `N=2` theory, and Elliott–Gwilliam–Williams
  (arXiv:2108.13392, Theorem 3.7) for `N=4`.
- *Anomalies for `T = 0`:* Losev–Moore–Nekrasov–Shatashvili (hep-th/9606082, section 5.3) for matter in a background gauge field and every
  `H`, Costello–Li (arXiv:1505.06703), Williams (arXiv:1809.02661, and arXiv:2404.16128, Propositions 3.7 and 3.9, for BF theory with matter
  and every `H`), Gwilliam–Williams (arXiv:1810.06534), Bomans–Wu (arXiv:2311.04304) and Bomans–Garner–Williams–Wu (arXiv:2509.16737, section
  3.3) for `H = 2`, and for `H = 3`, on twistor space, Costello (arXiv:2111.08879, section 2.1), Costello–Paquette (arXiv:2201.02595, section
  3) and, for the cancellation by matter, Costello (arXiv:2302.00770, section 1.2).
- *`(0,1)` and `(1,0)`:* the quantum master equation is a Maurer–Cartan equation by Grady–Li–Li (arXiv:1507.01812, Theorem 3.10) and
  Li (arXiv:1612.01292, Theorem 3.15).
- *Poisson sigma models:* Ikeda–Izawa (hep-th/9304012), Ikeda (hep-th/9312059), Schaller–Strobl (hep-th/9405110), Cattaneo–Felder
  (math/9902090), and in higher dimensions Ikeda (hep-th/0105286), Khan–Zeng (arXiv:2502.13227, section 2.2) for `(1,1)`, and Zeng
  (arXiv:2607.09486). For the classical `(0,2)` theory with `w = 0` Izawa (hep-th/9910133) showed that the Jacobi identity is
  necessary.
- *Virasoro theory:* Khan–Zeng (arXiv:2502.13227) and Garner–Williams–Balduf (arXiv:2611.23377).
- *Functions with a Poisson bracket:* Elliott–Williams (arXiv:2008.02302), who prove existence on `ℂ^(2n) × ℝ^m` for even `m` and for `m = 1, 3, 5` (Theorem 3.4), and speculate that it holds for all `m` (Remark 3.5).
- *The charges `1, 5, -7, -8, 9`:* Batra–Dobrescu–Spivak (hep-ph/0510181).

| Theory | `(H,T)` | Density `F` | Condition | Theorem | Module in `HTProof.Examples` |
| --- | --- | --- | --- | --- | --- |
| Chern–Simons theories: `(0,3)`, four-dimensional Chern–Simons `(1,2)` | `H+T` odd, `T ≥ 2` | `⅙ B([c,c],c)` | `B` symmetric, invariant and nondegenerate; any nonzero level. The density which D22 makes from it: `½ b[c,c] + ½ κ B(c, ∂_z c)` on `ℂ^(H+1) × ℝ^(T-2)` | `chernSimons`, `chernSimons_semisimple`, `chernSimons_gl`; `ChernSimons.converted_density`, `ChernSimons.converted_exists` | `ChernSimons`, `ConvertedChernSimons` |
| Odd fields with a cubic interaction without derivatives, `m` a skew-symmetric bracket which is invariant for `B` | `H+T` odd, `T ≥ 2` | `⅙ B(m(c,c),c)` | if and only if `m` satisfies the Jacobi identity. So among these densities there are only the Chern–Simons theories. | `CubicOdd.cubicOdd_iff` | `CubicOdd` |
| BF theory with matter in a representation `V` | `T ≥ 1` | `½ b[c,c] + b[c,X]` | none | `gauge_matter`, `gauge_pure` | `GaugeTheory` |
| The same with a superpotential and Chern–Simons levels. `(1,1)`: twisted 3d `N=2` gauge theories | `H+T` even, `T ≥ 1` | `… + w(X) + ½ ∑ K_z(c, ∂_z c)` | `w` and `K_z` invariant; any complex level | `gauge_superpotential`; for any extra term, if and only if: `gauge_iff` | `GaugeTheory` |
| Gauge theories with nilpotent `L` and `V` | every `(H,T)`, also `T = 0` | as above | in a basis adapted to the nilpotent structure; for the extra terms also `H+T` even and `w`, `K_z` invariant | `exists_gauge_nilpotent`, `gauge_nilpotent_superpotential`, `gauge_nilpotent_iff` | `GaugeTheory` |
| Superpotentials without gauge fields: Landau–Ginzburg B-model `(0,2)`, chiral multiplets in `(1,1)` and `(2,0)` | every `(H,T)` | `W(X)`, also with derivatives | parity of `H+T` | `superpotential`, `landauGinzburg` | `Superpotential` |
| Poisson sigma models with a potential. `(0,4)`: BF theory with cosmological term | `H+T` even, `T ≥ 2` | `½ π^{ij}(X) η_i η_j + w(X)` | if and only if the Jacobi identity holds and `w` is a Casimir function | `poissonSigma_iff`, `poissonSigma_lie`, `poissonSigma_cosmological` | `PoissonSigma` |
| Holomorphic vector fields with tensor matter | `T ≥ 1` | `b_j c^i ∂_i c^j + …` | none | `tensorFields`, `vectorFields`, `tensorDensities` | `VectorFields` |
| Virasoro theory, any central charge | `H = 1`, `T` odd | `b c ∂c + k c ∂³c` | none | `virasoro` | `VectorFields` |
| Poisson BF theory: functions with a constant Poisson bracket, with matter | `T ≥ 1` | `½ b {c,c} + …` | none | `hamiltonian`, `hamiltonianMatter` | `VectorFields` |
| Quantum mechanics with one constraint | `(0,1)` | `c h(q,p)` | none, because every term of `η` contains `c² = 0` | `oneConstraint` | `OneConstraint` |
| Holomorphic gauge theories with matter, any `L` and `V`. `(2,0)`: twisted 4d `N=1` gauge theories | `T = 0`, `H ≥ 1` | `½ b[c,c] + b[c,X]`, for `H` even also `+ w(X) + ½ ∑ K_z(c, ∂_z c)` with `w` and `K_z` invariant | if and only if the one-loop anomaly cancels, for `H = 2` the cubic one: `Tr_V x^{H+1} = Tr_L (ad x)^{H+1}` for all `x ∈ L`. For any extra term `W(c,X)`: if and only if also `𝒬W` is a total derivative, up to a constant | `holomorphicGauge_matter_iff`, `holomorphicGauge_superpotential_iff`, `holomorphicGauge_potential_iff`; for any extra term: `holomorphicGauge_exact` | `HolomorphicGaugeExact` |
| – if `L` has a nondegenerate invariant form, for example for reductive `L` | `T = 0`, `H` even | as above | if and only if `Tr_V x^{H+1} = 0` for all `x ∈ L` | `holomorphicGauge_chiral_iff` | `HolomorphicGaugeExact` |
| – pure gauge theories of semisimple Lie algebras; `(2,0)`: twisted super Yang–Mills theory | `T = 0`, `H` even | `½ b[c,c]` | none | `superYangMills` | `HolomorphicGaugeExact` |
| – matter in a self-dual representation. It applies to `R ⊕ R*` (SQCD) and to copies of the adjoint (`N=2`, `N=4`), which are not written out in Lean | `T = 0`, `H` even | as above | `L` and `V` self-dual, `w` invariant | `holomorphicGauge_selfdual` | `HolomorphicGaugeExact` |
| – `βγ` systems gauged by any Lie algebra | `(1,0)` | `½ b[c,c] + b[c,X]` | if and only if the trace form of `V` is the Killing form; for example `V = L` | `gaugedBetaGamma`, `gaugedBetaGamma_adjoint` | `HolomorphicGaugeExact` |
| Holomorphic abelian gauge theory with matter of charges `q_i`, parities `s_i` | `T = 0`, `H ≥ 1` | `∑ q_i Ψ_i c X^i` | if and only if `∑ (-1)^{s_i} q_i^{H+1} = 0` | `abelian_iff`, `abelian_eta_eq`; charges `1, 5, -7, -8, 9` on `ℂ²`: `abelian_chiral` | `AbelianExact` |
| Gauged `βγ` systems (`s_i = 0`) and `bc` systems (`s_i = 1`) | `(1,0)` | `∑ q_i Ψ_i c X^i` | if and only if `∑ (-1)^{s_i} q_i² = 0`, because `η = -½ ∑ (-1)^{s_i} q_i² [∂c c] ħ r²` | `betaGamma_iff`, `betaGamma_eta` | `BetaGamma` |
| BF theory with matter and the cubic term `P(c, ∂_z c, ∂_w c)`. `(2,1)` without matter: the deformation (6.27) of Zeng, arXiv:2607.09486 | `H+T` odd, `T ≥ 1` | `½ b[c,c] + b[c,X] + ∑ P_{pqr} c^p ∂_z c^q ∂_w c^r` | `P` symmetric and invariant; any complex level | `gauge_cubic`, `gauge_cubic_pure`, `gauge_cubic_trace` | `CubicLevel` |
| Abelian gauge theory with a superpotential `w(X)` | `H+T` even, `T ≥ 1` | `∑ q_i Ψ_i c X^i + w(X)` | if and only if `w` is neutral; otherwise `η ≠ 0` | `charged_iff`, `charged_eta_ne` | `ChargedPotential` |

## Four facts which organize the table

- For `T ≥ 2` the weight of every graph with a loop vanishes (`Graph.I_loop`), and only the graph with one edge contributes to `η`. So a theory exists if and only if
  it solves the classical master equation (`consistent_iff_classical`). In Costello's formalism this is Theorem 3.27 of Wang–Williams, arXiv:2407.08667v3.
- Call `b`, `Ψ_i`, `η_i` and the `p` in `h(q,p)` in the table the momenta of the fields with which they are paired.
  For `T ≥ 1` and interactions with at most one momentum in each term the same is true
  (`MomentumData.consistent_iff`).
- For `T = 0` and gauge theories with matter `η(F ⊗ r) = (-1)^H [𝒬W] ⊗ r² + Z ⊗ ħ r^{H+1}/(H+1)!`. Here `𝒬` is the BRST
  charge, `𝒬c = ½ [c,c]` and `𝒬X = [c,X]`, and the class `Z` does not depend on `W` (`holomorphicGauge_eta`). For a
  basis `b_a` of `L` it is `ε` times the sum over `a_0, …, a_H` of
  `(Tr_L − Tr_V)(b_{a_0} ⋯ b_{a_H}) [∑_π sign(π) ∂_{π(0)} c^{a_0} ⋯ ∂_{π(H-1)} c^{a_{H-1}} c^{a_H}]`, with `ε = -1` if
  `4` divides `H` and `ε = 1` if not (`HolomorphicGauge.loopClass_det`). This is the eta function of Lean, without
  the sign `χ` of `SPEC.md`, which only changes the sign of `Z` for `H ≡ 2` mod 4.
- In every dimension the classical master equation is necessary (`Consistent.classical`). For `T = 0` it is not
  sufficient: one charged field solves it (`abelian_classical`) and is not a theory (`abelian_single`). For `T = 1`
  and terms with several momenta, graphs with an even number of loops can contribute. An example with an anomaly at
  two loops, which is not in this library, is in Khan, arXiv:2612.36115, section 6. In general only this necessary
  condition is proved and, for `H = 0`, theories with an odd letter which is not contracted (`unpairedLetter`), for
  example `oneConstraint`.

## Densities with `η ≠ 0`

This is about the densities as they stand. Corrections of higher order in `ħ`, which the formalism of Costello and
Gwilliam allows, are not considered here.

- One field of charge `q ≠ 0`, even or odd, for `T = 0` and every `H ≥ 1`: `abelian_single`. The obstruction comes from the graphs with one loop and `H+1` vertices. If `c` is a
  background field, it is the charge anomaly of the free `βγ` system, which gives a central extension of the current algebra (Gwilliam–Williams, arXiv:1810.06534, Proposition 3.9).
- One charged field with the superpotential `w = X`, `H+T` even, `T ≥ 1`: `charged_chiral`. Here `η ≠ 0` over
  `ℂ[r,ħ]/(r,ħ)^3` (`charged_eta_ne`).
- Any `π` which violates the Jacobi identity, and any potential which is not a Casimir function, in
  `poissonSigma_iff`. Any non-neutral superpotential in `charged_iff`.

## Not covered

- Odd matter in a representation of `L`, except for one-dimensional `L` and `T = 0` (`abelian_iff`).
- Independence of the choice of basis, and equivalence of theories under field redefinitions.
