# HolomorphicTopological

**A Lean library for proving perturbative existence and deriving algebraic properties
uniformly for a broad class of holomorphic-topological (HT) theories.** This release covers bulk theories. An extension to theories
with defects is in preparation and will follow soon.

This is a piece of software infrastructure, not a paper. Davide Gaiotto guided the proofs, AI systems devised and wrote them, and Lean
has checked them. See [Who wrote this](#who-wrote-this).

The operatope approach of Budzik, Gaiotto, Kulp, Wu and Yu (arXiv:2207.14321, and with Williams arXiv:2306.01039) and of Gaiotto, Kulp and Wu
(arXiv:2403.13049) extracts algebraic operations from convergent graph integrals. The operations are the Taylor coefficients of an odd vector field
$`\eta`$ on the space of the couplings $`g`$ which deform a free HT theory. [Costello and Gwilliam](docs/Bulk.md#why-formal-deformations) give a reference
formulation of perturbative BV theory. The link between the two is a Ward identity, which is proved here for sums over graphs. For every $`g`$ the
left side of the master equation at a scale $`L>0`$ is the derivative of the effective action along $`\eta`$. The left side vanishes if and only if
$`\eta(g)=0`$.

## What is proved

We study the formal deformation space of a free HT theory on $`\mathbb R^T\times\mathbb C^H`$ with differential $`d+\bar\partial`$,
for all $`H+T>0`$. HT theories are topological along $`\mathbb R^T`$ and holomorphic along $`\mathbb C^H`$, and are also called
topological-holomorphic. See [SPEC.md](SPEC.md) for the precise statements and [Status](#status) for the scope of each proof.

Much of this was known: finiteness at all loops (Axelrod–Singer, Costello, Li, Wang, Wang–Williams), existence for $`T\ge2`$ (Costello for
Chern–Simons theories with $`H=0`$, Wang–Williams in general), and $`\eta`$ with its brackets and quadratic identities (Budzik, Gaiotto, Kulp,
Williams, Wu and Yu). [Sources](#sources) says who proved what, and what is different here. The theorems here are about sums over graphs.

1. **[Local operators and interactions](docs/Bulk.md#interactions-and-local-operators).** A local operator is a polynomial in fields and their holomorphic
   derivatives at a point. The identity and total derivatives are local operators. An interaction is an integrated
   density modulo constants and total derivatives. Its coefficients do not depend on the position, so it is invariant under translations.
2. **The homological vector field.** The free BRST charge induces an odd vector field $`\eta`$ with $`\eta^2=0`$.
   In Lean it is defined by its Taylor coefficients, which are finite sums of convergent graph integrals.
3. **[Existence](docs/Existence.md).** At every positive scale the effective action is finite without counterterms.
   The graph expression for its BRST variation is its derivative along $`\eta`$, and it vanishes if and only if $`\eta(g)=0`$.
   In this sense the zeros of $`\eta`$ are precisely the consistent theories.
4. **Algebra.** At a zero, the linearization of $`\eta`$ is the quantum BRST differential on interactions. The second
   derivative gives a graded bracket. The third gives an explicit homotopy for its Jacobi identity. These operations satisfy
   the identities of an $`L_\infty`$ algebra with up to three inputs. Its Maurer–Cartan equation is $`\eta=0`$. Operations with more
   inputs are not defined in Lean.

Couplings are formal, with nilpotent coefficients. With a short-distance cutoff the sums over graphs in 3 are sums of the usual Feynman
integrals, with the propagators in front of the remaining fields, as in Wick's theorem ([FeynmanSums.lean](HTProof/Fields/FeynmanSums.lean)). It is
not proved that the graph expression in 3 equals $`QW+\hbar\Delta W+\tfrac12\{W,W\}`$ for operators on functionals. [What the theorem does not say](docs/Existence.md#what-the-theorem-does-not-say)
lists the main limits, and the [status table](#status) says for each statement what is not proved.

## Using the library

The Lean library is called `HTProof`. It uses Lean and Mathlib 4.36 (the mathlib community, arXiv:1910.09336), and a client must use the same versions.

```toml
[[require]]
name = "HTProof"
git = "https://github.com/DGaiotto/HolomorphicTopological"
rev = "v0.1.0"
```

Start with [`import HTProof.Bulk`](HTProof/Bulk.lean). For a family of bulk HT theories, prove $`\eta(g)=0`$. In Lean this is
`G.eta hd hG (Bulk.signed H T P) g = 0`. The function `eta` is written without the sign $`\chi`$ of SPEC.md, and `Bulk.signed` restores it: it
replaces $`\hbar`$ by $`(-1)^{(H+T)/2}\hbar`$ if $`H+T`$ is even and changes nothing if $`H+T`$ is odd. From [one solution](docs/Bulk.md#one-solution)
you obtain perturbative existence, as stated in [docs/Existence.md](docs/Existence.md), and the algebraic operations.
Applications should require mainly algebraic work. See the [complete example](docs/Bulk.md#a-theory-from-scratch) and the [list of examples](docs/Examples.md), with one theory for every pair
$`(H,T)`$ such that $`0<H+T\le3`$.

`HTProof.Bulk` does not import the example theories, nor ten modules which are cited in these documents: `Fields/BracketLoops.lean`
and `Fields/LoopOrder.lean` (orders of loops, F2), `Fields/SquareZeroLifts.lean` and `Fields/EtaLastOrder.lean` (corrections of
a coupling in a square-zero ideal and in the last order, D5), `Universal/GraphCycleWeight.lean` and `Universal/GraphTwoEdge.lean`
(explicit weights, U6), `Fields/InteractionMaps.lean` (the universal property of interactions), and `Universal/WickIntegral.lean`,
`Universal/WickMaster.lean` and `Fields/FeynmanSums.lean` (the regulated sums as sums of Feynman integrals). `import HTProof` gives everything.

To build the library and the examples, and to check the axioms:

```sh
lake exe cache get
lake build
lake -d scripts/BulkExamples build
lake env lean CheckHTProof.lean
lake -d scripts/BulkExamples env lean scripts/CheckBulkExamples.lean
```

## Design principles

- **Formal deformations.** Express the results through the space of couplings and its vector field $`\eta`$.
- **Fields are spectators.** Treat theories in parallel by proving identities graph by graph before contracting fields.
- **Mixed propagators.** The propagator is a closed form on spacetime × Schwinger time. Products of
  this form enter the regulated integrals, their Ward identities and the brackets.
- **Analysis.** State each analytic fact as a reusable lemma independent of graphs and fields.
- **Abstraction from the outset.** No statement of layer A mentions a graph or a field, and no statement of layer U mentions a field.
  [CheckHTProof.lean](CheckHTProof.lean) checks this on the imports.

## Layers

| Layer | Content | May depend on |
| --- | --- | --- |
| A | analysis lemmas: Gaussian fibre integrals, Stokes on boxes, integrability | Mathlib |
| U | universal integrals: graphs, the forms on Schwinger space, their identities | A |
| F | fields as spectators: operators, contraction along a graph, the brackets | U |
| D | the deformation statements | F |

The separation of A and U from the other layers is strict. Between F and D it is not: eight files headed layer F import a file of layer D, for
example `Fields/MatchingAmplitude.lean`.

## Sources

- **Framework:** Costello, *Renormalization and Effective Field Theory*, and Costello–Gwilliam, *Factorization Algebras in Quantum Field Theory*.
- **Brackets, $`\eta`$ and quadratic identities:** Budzik–Gaiotto–Kulp–Wu–Yu (arXiv:2207.14321), Gaiotto–Kulp–Wu (arXiv:2403.13049) and Budzik–Gaiotto–Kulp–Williams–Wu–Yu (arXiv:2306.01039). The construction, the notation and the formulae are theirs, up to signs ([SPEC.md](SPEC.md), section 6). They prove the quadratic identities geometrically: the two ends of a one-dimensional family of configurations cancel, in the region of integration which they call the operatope. This was inspired by Kontsevich (q-alg/9709040) and Gaiotto–Moore–Witten (arXiv:1506.04087). The proof here uses Stokes' theorem on the space of Schwinger times instead, as does the proof of Wang (arXiv:2401.08113) for $`T=0`$ (see also Gui–Wang–Williams, arXiv:2510.26608). Two ideas in these papers are, as they say, suggestions of Costello: to combine the propagator and the heat kernel into one form, and the argument of Gaiotto–Kulp–Wu that no loop contributes for $`T\ge2`$.
- **Finiteness without counterterms:** for Chern–Simons theories Axelrod–Singer (hep-th/9110056) in three dimensions and Costello (arXiv:0706.1533, Theorem 15.2.1) on $`\mathbb R^T`$ for every $`T\ge2`$; Grady–Li–Li (arXiv:1507.01812, Theorem 3.10) for $`(H,T)=(0,1)`$; Li (arXiv:1112.4015) for $`(1,0)`$; for Laman graphs Budzik–Gaiotto–Kulp–Wu–Yu for $`(2,0)`$ and Gaiotto–Kulp–Wu for all $`(H,T)`$; at one loop Costello–Li (arXiv:1505.06703), Williams (arXiv:1809.02661) and Gwilliam–Rabinovich–Williams (arXiv:2107.06734); at all loops Wang (arXiv:2401.08113) for $`T=0`$ and Wang–Williams (arXiv:2407.08667) for all $`(H,T)`$.
- **Anomalies:** for $`T=0`$ Costello–Li compute the anomaly of holomorphic Chern–Simons theory at one loop, and Williams proves in general that the anomaly at one loop comes from closed loops with exactly $`H+1`$ vertices. Gwilliam–Rabinovich–Williams prove that there are no anomalies at one loop for $`T\ge1`$. Wang for $`T=0`$ and Wang–Williams for all $`(H,T)`$ prove that anomalies come from Laman graphs.
- **Vanishing of loops:** for $`T\ge1`$ an odd number of loops does not contribute, by a reflection. This is in Budzik–Gaiotto–Kulp–Wu–Yu for $`(0,2)`$ and $`(1,1)`$, and in Gaiotto–Kulp–Wu and Wang–Williams in general. For $`T\ge2`$ no loop contributes. This is the non-renormalization theorem of Gaiotto–Kulp–Wu, who derive it by comparing different twists. Wang–Williams prove it in Costello's formalism. For $`H=0`$ it is due to Kontsevich (q-alg/9709040, section 6.6). The identity $`\alpha_\Gamma\wedge\alpha_\Gamma=0`$ behind it was found in examples by Budzik–Gaiotto–Kulp–Wu–Yu and conjectured by Gaiotto–Kulp–Wu. It is proved by Wang–Williams (Lemma 3.24), by Balduf–Gaiotto (arXiv:2408.03192), and by Brown–Hu–Panzer (arXiv:2406.12734) for their Pfaffian form, which is $`\alpha_\Gamma`$ up to a factor (Balduf–Hu, arXiv:2503.09558).
- **Existence:** for $`T\ge2`$ Wang–Williams prove that every classical theory has a quantization, with a factorization algebra of observables. Costello (arXiv:0706.1533) proved before that for Chern–Simons theories with $`H=0`$ the quantum master equation holds without corrections. For theories with $`T\le1`$ see [docs/Examples.md](docs/Examples.md#theories-which-exist).
- **The master equation as a Maurer–Cartan equation:** Grady–Li–Li (arXiv:1507.01812) for $`(0,1)`$ and Li (arXiv:1612.01292) for $`(1,0)`$. Wang (arXiv:2401.08113, Remark 12) for $`T=0`$ and Wang–Williams (arXiv:2407.08667v3, Propositions 3.20 to 3.22) for all $`(H,T)`$ describe the failure of the master equation, graph by graph, as insertions of local terms which come from Laman graphs. That the consistent deformations are the zeros of $`\eta`$ is stated by Budzik–Gaiotto–Kulp–Williams–Wu–Yu, appendix "Maurer–Cartan Equations and Quantum Field Theories", and by Gaiotto–Kulp–Wu, section "Brackets and QFTs". For classical gauge theories the deformation of the master equation is due to Barnich–Henneaux (hep-th/9304057, section 4).
- **What is different here:** for all $`(H,T)`$ at once the master equation is equivalent to $`\eta(g)=0`$, with $`\eta`$ an explicit sum over graphs, and Lean checks the proofs. What is weaker: the theorems are about sums over graphs, not about functionals, the renormalization group flow or factorization algebras ([docs/Existence.md](docs/Existence.md)).

## Status

All names in the Lean column except `BulkExamples.coverage` are in the namespace `HTProof`, so `Graph` stands for `HTProof.Graph` and so on. Names without a prefix in the
rows F2 and D5, and `wick_pair_iff` in the last row, are in `HTProof.Pairing.Operator.PairingData`. $`\lvert\Gamma_0\rvert`$ is the number of vertices. In the rows D3 and D4 and in the last row "defect" means the left side of
the master equation as a sum over graphs (SPEC.md, section 4.3), not a defect of a theory.

| Statement of SPEC.md | State | Lean |
| --- | --- | --- |
| U0(a), U0(b), U0(c) | proved, of U0(c) the first equation | `HTProof.u0a`, `HTProof.u0b`, `HTProof.u0c` |
| A1–A5 | A2 is proved for coefficients which are dominated along the fibre together with their first derivatives. Of A3 only Stokes on a box is proved, for forms whose coefficients are differentiable on the closed box and whose differential is integrable. A1, A4 and A5 are not proved here. The proofs of U6–U8 work on boxes, and bound the integrands by products of powers of the times. | `Form.d_fibre`, `Gauss1.fibreDominated`; `Form.integral_box_d` |
| U1 | proved; for plane-wave data also for the coefficient of each monomial in $`z`$, for test data with the sign $`(-1)^{(H+T)\lvert\Gamma_0\rvert}`$ | theorems `HTProof.Graph.u1a`, `HTProof.Graph.u1b`, of the propositions `HTProof.Graph.U1a`, `HTProof.Graph.U1b`; `HTProof.Graph.omega_diffAt`, `HTProof.Graph.w_diffAt`; `Graph.omegaD_closed` |
| U2 | proved: the two properties and the degree, also for the coefficient of each monomial in $`z`$; the quotient $`\mathbb P_\Gamma`$ is not constructed | theorems `HTProof.Graph.omega_euler`, `HTProof.Graph.omega_dilate`, `HTProof.Graph.omega_degree`; `Graph.omegaD_euler`, `Graph.omegaD_dilate`, `Graph.omegaD_degree` |
| U3 | proved, with $`d\ge1`$ as in SPEC.md section 1 | theorems `HTProof.Graph.u3`, `HTProof.Graph.u3_testForm`, `HTProof.Graph.u3_anchoredForm` |
| U4(a) | proved; for $`\omega_\Gamma`$ the last vertex carries $`-\sum_v\lambda_v`$ | `Graph.omega_reverse`, `Graph.w_reverse`, `Graph.omega_permEdges`, `Graph.w_permEdges`, `Graph.omega_permVertices_all`, `Graph.w_permVertices`; for the coefficients in $`z`$: `Graph.omegaD_permEdges`, `Graph.omegaD_permVertices_all`, `Graph.omegaD_orient`, `Graph.Iz_orient` |
| U4(b) | proved for each coefficient, for a connected graph at positive Schwinger times; the last vertex carries $`-\sum_v\lambda_v`$ | `Graph.u4b`, `Graph.u4b_last`; finite form `Graph.omega_shift`, `Graph.omega_shift_last` |
| U4(c) | proved: the identity for complex $`c\ne0`$; each coefficient of $`\omega_\Gamma(\lambda,z)`$ is the sum over $`(j,k)`$ of homogeneous polynomials of degree $`j`$ in $`\lambda`$ and $`k`$ in $`z`$, which vanish unless $`j=k+H\,b_1(\Gamma)`$ | `Graph.omega_scale_complex`; `Graph.omega_coeff_hasSum`, `Graph.moment_eq_zero`, `Graph.moment_polynomial`, `Graph.moment_smul`; the coefficient of each monomial in $`z`$ is a homogeneous polynomial in $`\lambda`$: `Graph.coeff_omegaD_polynomial` |
| U5 | not proved here, and not used in the other proofs | |
| U6 | proved for a connected Laman graph and each complex $`\lambda`$: absolute convergence, on the section $`\max_et_e=1`$ of $`\mathbb P_\Gamma`$, of the coefficient of each monomial in $`z`$ (the integrand times a product of functions $`-y_e^a`$) and of $`\omega_\Gamma`$ at complex $`z`$; the two sign rules; the orientation is that of the divergence theorem on the box (`Graph.faceDensity_eq`). Each coefficient in $`z`$ of $`I_\Gamma`$ is a homogeneous polynomial in $`\lambda`$; the series in $`z`$ is the linear functional `Graph.Iz` on polynomials in $`\partial_z`$. For $`T\ge1`$ every weight with an odd number of loops vanishes, with arbitrary holomorphic shift words, and for $`T\ge2`$ every weight with a loop. These are Propositions 3.23 and 3.26 of Wang–Williams, arXiv:2407.08667v3. The first is already in Budzik–Gaiotto–Kulp–Wu–Yu and Gaiotto–Kulp–Wu, with the same reflection. The second is the non-renormalization theorem of Gaiotto–Kulp–Wu. For $`H=0`$ it is due to Kontsevich (q-alg/9709040, section 6.6). The identity behind it, $`\alpha_\Gamma\wedge\alpha_\Gamma=0`$ for every graph with a loop, is Lemma 3.24 of Wang–Williams and is proved independently by Balduf–Gaiotto, arXiv:2408.03192. The weight of one edge is $`e^{-\lambda\cdot z}`$. For $`T=0`$ the weight at zero shift of a closed loop through all $`H+1`$ vertices is $`\pm\det\lambda/H!`$ with an explicit sign, where $`\lambda`$ is the matrix of the momenta of all vertices but the last; for two parallel edges and $`H=1`$ it is $`-\lambda`$. Not proved: independence of the section. | `Graph.omegaD`, `Graph.u6`, `Graph.I_polynomial`, `Graph.norm_faceDensity_le`, `Graph.I`, `Graph.I_permEdges`, `Graph.I_permVertices`, `Graph.I_odd_loops`, `Graph.I_loop`, `Graph.Iz_oneEdge`, `Graph.ClosedLoop.I_eq`, `Graph.I_twoEdge` |
| U7 | Proved for connected graphs with $`d\ge1`$, $`\tau(\Gamma)=1`$ and $`\tau(\Gamma[S])\ge0`$ for $`\lvert S\rvert\ge2`$, coefficient by coefficient in the shifts. The signed sum of $`I_{\Gamma[S]}(\lambda+\partial)`$ acting on $`I_{\Gamma(S)}`$ vanishes. The contracted vertex carries the sum of the inner momenta. U7 and U8(d) use the same insertion polynomial and sign. | `Graph.u7`, `Graph.quadraticInsertion`, `Graph.quotientLam_last`, `Graph.quadraticSign_eq_insertionSign`, `Graph.lamanPair_eq_action`, `Graph.mem_maximalLamanSets_iff`, `Graph.quadratic_integral` |
| U8(a), U8(b) | proved for a connected graph and $`d=H+T\ge1`$, coefficient by coefficient in the shifts: the coefficient along a word in the $`z_e^a`$ is the integrand at $`z=0`$ times the product of the functions $`-y_e^a`$ over the word (`Graph.wD`, `Graph.WD`; for the empty word it is `Graph.W` at $`z=0`$). For a graph with at least one edge the limit is the integral over $`(0,L]^{\Gamma_1}`$ (`Graph.WL`), and $`\lvert W^L\rvert\le C\sqrt L`$ for $`L\le\Lambda`$. The relation of `Graph.wD` to derivatives in $`z`$ of `Graph.w` is not proved. For $`\varepsilon>0`$ the coefficient `Graph.WD` times $`\chi`$ is the integral over the positions of the propagators, with the holomorphic derivatives of the word, times $`a`$ (`Wick.wickOrder_WD`) | `Graph.u8a`, `Graph.u8b`, `Graph.tendsto_WD`, `Graph.exists_norm_WL_le`; `Graph.IsWeight.integral_shiftFun`, `Graph.exists_norm_integral_ysProd_le`, `enveloped_of_support`, `Graph.exists_norm_coeff_wA_le`, `Graph.cube_bound_wA`, `Graph.coeff_univ_wA_scale`, `Graph.tendsto_WA` |
| U8(c) | proved, with the sign $`(-1)^{(H+T)\lvert\Gamma_0\rvert}`$ of U1, at a complex shift $`z`$ and coefficient by coefficient in the shifts. The faces are defined as fluxes of $`w_\Gamma[a]`$. For the coefficients in the shifts, the edge $`e`$ of the face $`t_e=c`$ carries $`K_c`$ and the other edges carry $`P_\varepsilon^L`$, each with its holomorphic derivatives (`Wick.masterOrder_boxFaceD`) | `Graph.u8c`, with `Graph.W`, `Graph.boxFace`; `Graph.u8c_word`, with `Graph.WD`, `Graph.boxFaceD`, `Graph.d_wD`; `Wick.masterOrder_boxFaceD`; `Form.integral_box_d`, `IsTestData.d` |
| U8(d) | Proved for a connected graph with an edge, $`d\ge1`$ and every fixed $`L>0`$, coefficient by coefficient in the shifts. Both face sums have limits as $`\varepsilon\to0`$. The lower limit is the sum of the signed Laman insertions into the quotient amplitudes. The whole graph contributes the signed diagonal integral of $`I_\Gamma(\partial;z)a`$ of derivative order $`k+H b_1`$ when Laman and zero otherwise. Combining with U8(c) gives the positive-scale Ward identity before summation over pairings. | `Graph.tendsto_upperFaces`, `Graph.u8d`, `Graph.ward_insertion` in `GraphInsertionTheorem.lean` for the last two. The comparison of the mixed moments with the insertions uses `Graph.u8d_mixed`, `Graph.signed_collision_product_all`, `Graph.markedSlot_jet`, `Graph.exteriorJet_eval`, `Graph.faceIdentity`. |
| F1 | Proved in the two cases which are used, for the weights $`I`$ in D1 and for the amplitudes $`W`$ in D3, for couplings in a homogeneous basis, $`H+T>0`$ and a graded symmetric propagator. The general statement for families $`J`$ and $`\mathcal W`$ is not proved here. In words, F1 says that inserting Laman subgraphs into vertices is the derivative along eta. | for $`W`$: `Pairing.Operator.PairingData.ward_right`, with the symmetries `Pairing.TestField.exterior_move`, `Pairing.TestField.exterior_vertices`, `Pairing.TestField.exteriorValue_total`; for $`I`$: `Pairing.Operator.PairingData.insertion_block`, `Pairing.Operator.PairingData.etaSquare_rectangle`, `Pairing.Taylor.diagonal_sum_eq`, with `Pairing.cutEquiv`, `Pairing.signed_sum_cut`, `Pairing.direct_eq_compose`, `Pairing.eval_twice`, `Pairing.nestedFactor_eq`, `Pairing.wickBracket_permute`, `Pairing.orderedDirect_eq`, `Pairing.wickBracket_reindex`, `Pairing.direct_wickJet`, `Pairing.substitutedSum_eq`, `Pairing.firstJet_together` |
| F2 | Proved for arbitrary jet words in a homogeneous basis. On consecutive input words the map on jet polynomials descends through graded symmetry and total derivatives. The output lies in $`\mathrm{In}`$, the augmentation ideal of the free graded commutative jet algebra modulo its total derivatives. Repeated labels are allowed. The bracket with a loop parameter in any complex algebra $`R`$ takes values in $`\mathrm{In}\otimes R`$ and commutes with maps of algebras. For homogeneous coefficients in $`\mathfrak m`$ with $`\mathfrak m^N=0`$ the bracket with $`N`$ or more inputs is zero. A nonzero term with $`b`$ loops requires $`2+(H+T-1)b`$ inputs and, for $`T>0`$, even $`b`$. If $`ℏ\in\mathfrak m^q`$, changing its scale preserves $`\eta`$ modulo $`\mathfrak m^{2+(H+T-1+q)e}`$ with $`e=1`$ for $`T=0`$ and $`e=2`$ otherwise. For a finite presentation by homogeneous jet words of varying lengths, $`\eta`$ sums ordered tuples with repetitions and the Taylor factorial. It is independent of the nilpotence bound and the indexing, and commutes with changes of parameter algebra. Its order $`n`$ has parity $`d+1`$ and lies in $`\mathrm{In}\otimes\mathfrak m^n`$. Every coupling class admits such a presentation when the parity involution preserves the ideal. For a graded symmetric propagator the last input extends linearly to all classes. Permutation transports this extension to every slot. Thus each Taylor order depends only on the class. The resulting odd map commutes with morphisms of parameter algebras. | `Pairing.Operator.PairingData.descend_word`, `Pairing.Operator.PairingData.lastBracket_word`, `Pairing.Operator.PairingData.bracket_slot`, `Pairing.Operator.PairingData.etaOrder_congr`, `Pairing.Operator.PairingData.finiteEta_congr`, `Pairing.Operator.PairingData.eta_eq`, `Pairing.Operator.PairingData.eta_natural`, `Graph.Iz_vertexShift`, `Pairing.contract_total`, `Pairing.wickOnQuotient`, `Pairing.wickBracket_move`, `Pairing.Fields.bracket`, `Pairing.Operator.derivatives_commute`, `Pairing.Operator.PairingData.bracket`, `Pairing.Operator.PairingData.bracket_positive`, `Pairing.Operator.PairingData.loopBracket_word`, `Pairing.Operator.PairingData.loopBracket_map`, `Pairing.Operator.PairingData.loopBracket_cutoff`, `Pairing.Operator.PairingData.loopBracket_permute`, `Pairing.Operator.PairingData.evenBracket_word`, `Pairing.Operator.PairingData.evenBracket_cutoff`, `Pairing.Operator.PairingData.gradedBracket_word`, `Pairing.Operator.PairingData.gradedBracket_map`, `Pairing.Operator.PairingData.gradedBracket_cutoff`, `Pairing.Operator.reflectIn_twice`, `Pairing.Operator.PairingData.present_mem`, `Pairing.Operator.PairingData.finiteEta_independent`, `Pairing.Operator.PairingData.finiteEta_reindex`, `Pairing.Operator.PairingData.finiteEta_natural`, `Pairing.Operator.PairingData.etaOrder_mem`, `Pairing.Operator.PairingData.finiteEta_mem`, `Pairing.Operator.PairingData.wordClass_induction`, `Pairing.Operator.PairingData.coupling_iff_presented`, `contribution_arity`, `contribution_even_loops`, `wordBracket_loops`, `eta_loop_order`, `eta_loop_cutoff` |
| F3 | Proved for interactions, the elements of $`\mathrm{In}`$, in a homogeneous basis and with coefficients in any complex vector space. | `Pairing.probeForm_kernel`, `Pairing.Probe.Detector.integrate_orbit`, `Pairing.Probe.expansion`, `Pairing.Operator.PairingData.faithfulTests`, `Pairing.Operator.PairingData.integratedClass_eq_zero_iff` |
| D1 | Proved on coupling classes in a homogeneous basis for $`H+T>0`$ and a graded symmetric propagator. The parameter algebra has a parity involution, graded commutativity, a stable nilpotent ideal and an even central loop weight. The same natural map $`\eta`$ is evaluated over $`R`$ and over $`R[\theta]`$. The right coefficient of $`\theta`$ in $`\eta(g+\theta\eta(g))`$ is zero. | `Pairing.Operator.PairingData.eta_square`, `Pairing.Operator.PairingData.variation_eq`, `Pairing.Operator.PairingData.shiftCoupling`, `Pairing.Parameters.extend`, `Pairing.OddExtension.extended_nil`, `Pairing.Operator.PairingData.etaSquare_zero`, `Pairing.Operator.PairingData.etaSquare_rectangle`, `Pairing.Operator.PairingData.thetaFamily_zero`, `Pairing.Operator.PairingData.insertion_block`, `Pairing.Operator.PairingData.etaSquare_marked`, `Pairing.Taylor.unpolarize` |
| D2 | This row is about the sums without the signs $`\chi`$, $`\chi'`$. For the sums with these signs see the last row. For $`H+T>0`$ and a graded symmetric propagator, the effective action at positive scale is defined on coupling classes. For any finite homogeneous presentation and valid nilpotence bound the regulated expansion is absolutely convergent and has this same componentwise limit. The small-scale limit is the integral of the coupling, with componentwise error $`O(\sqrt L)`$. At a fixed lower cutoff $`\varepsilon>0`$ it is not proved that the sum is independent of the presentation. | `Pairing.Operator.PairingData.regulated_absolute`, `Pairing.Operator.PairingData.interaction_present`, `Pairing.Operator.PairingData.effectiveW_congr`, `Pairing.Operator.PairingData.effectiveAction_eq`, `Pairing.Operator.PairingData.tendsto_action`, `Pairing.Operator.PairingData.action_small`, `Pairing.Operator.PairingData.action_bound` |
| D3 | This row is about the sums without the signs $`\chi`$, $`\chi'`$, and $`\eta`$ is here the function `eta` of Lean at the loop parameter $`\hbar`$, which has no $`\chi`$ either. For the sums with these signs see the last row. Proved on coupling classes under the hypotheses of D2. At every $`L>0`$ the regulated defect converges componentwise to the variation of the effective action along $`\eta`$, with $`(-1)^{H+T+1}`$ for extraction on the right. | `Graph.WL_vertex`, `Pairing.TestField.exteriorValue_total`, `Pairing.Operator.PairingData.survivingBlock_eq`, `Pairing.Operator.PairingData.regulatedDefect_eq`, `Pairing.Operator.PairingData.ward_right`, `Pairing.Operator.PairingData.tendsto_quantumDefect`, `Pairing.Operator.PairingData.ward_class` |
| D4 | This row is about the sums without the signs $`\chi`$, $`\chi'`$, and $`\eta`$ is here the function `eta` of Lean at the loop parameter $`\hbar`$, which has no $`\chi`$ either. For the sums with these signs see the last row. Proved under the hypotheses of D2. $`\eta(g)=0`$ if and only if the defect vanishes on all test fields at one positive scale, equivalently at every positive scale. Modulo $`\mathfrak m^{k+1}`$ the variation in a direction of order $`k`$ is its integrated class, so F3 and nilpotence recover the direction at any fixed positive scale. | `Pairing.Operator.PairingData.actionVariation_mod`, `Pairing.Operator.PairingData.consistency_at`, `Pairing.Operator.PairingData.consistency_one`, `Pairing.Operator.PairingData.consistency_all` |
| D5 | The names in `Bulk` are for the sums with the signs $`\chi`$, $`\chi'`$. The other names about the master equation are for the sums without them. At any zero under D2, the linear part is a square-zero differential on $`\mathrm{In}\otimes R`$. A direction of coupling parity uses the fresh even parameter $`s=\theta_1\theta_2`$. Its right coefficient recovers the differential and D4 detects the kernel at any positive scale. The opposite parity uses one fresh odd parameter. The [unary Taylor operation](HTProof/Fields/Solutions/BulkSolution.lean) agrees with this differential on all interactions. In Lean the operations have up to three inputs: the differential, the bracket and a ternary homotopy, with the identities $`d^2=0`$, Leibniz and Jacobi up to homotopy. For perturbations in an existing stable square-zero ideal the criterion applies to the actual increment. D1–D4 apply directly at $`g_*+h`$. If $`η(g)`$ lies in a stable square-zero ideal $`J`$, the tangent differential on $`J`$ already squares to zero. The residual $`η(g)`$ is closed and its class modulo the image of the linear part vanishes exactly when some correction in $`J`$ solves the equation. Two corrections then differ by a closed direction. If the parameter ideal annihilates $`J`$ on both sides, no such correction changes $`η(g)`$. For two homogeneous cycles, a common mixed correction over all parameter changes exists exactly when their bracket is a boundary. Lean tests over all parameter algebras in the sense of row D1. The proof uses only those obtained from $`R`$ by adjoining odd parameters. | `Pairing.Operator.PairingData.eta_affine`, `Pairing.Operator.PairingData.linearPart_consistency`, `Pairing.Operator.PairingData.differential_sq`, `Pairing.Operator.PairingData.eta_dualPerturb`, `Pairing.Operator.PairingData.dual_consistency`, `Pairing.Operator.PairingData.odd_consistency`, `tangentDifferential_sq_mod`, `residual_closed`, `liftObstruction_eq_zero_iff`, `corrections_iff`, `eta_perturb_small`, `eta_eq_of_last_order`, `homologicalField_differential`; `Pairing.HomologicalField.bracket_skew`, `Pairing.HomologicalField.value_pair`, `Bulk.Solution.square`, `Bulk.Solution.derivation`, `Bulk.Solution.jacobi`, `Bulk.Solution.corrected_pair_iff` |
| D6 | Proved for the theories listed in [docs/Examples.md](docs/Examples.md): the density $`F`$ is such that $`F\otimes r`$ is a zero of eta over every parameter algebra and for every even $`r`$ in the ideal, or there is a criterion for this. Each line of the list names its theorem. There is a nonzero example for every pair $`(H,T)`$ with $`0<H+T\le3`$. | `Pairing.Operator.PairingData.Consistent`, `Bulk.family_iff`; `BulkExamples.coverage` in `scripts/BulkExamples` |
| D2–D4 with the signs $`\chi`$ and $`\chi'`$ | Proved as stated, D3 in the form for extraction of $`\theta`$ on the right. This is what `HTProof.Bulk` exports. D1 is proved for every loop parameter, so also with the sign. The rows D2–D4 use sums without these signs, and so does row D5 except for its names in `Bulk`. For $`H+T`$ odd $`\chi=1`$ and $`\chi'=-1`$, so the actions agree and the defects have opposite signs. For $`H+T`$ even $`\chi(m)=(-1)^{m(m-1)/2}`$ for $`m`$ edges. This is the sign of Wick's theorem: $`\chi(\lvert\Gamma_1\rvert)\,W^{\varepsilon,L}_\Gamma[a]`$ is the integral over the positions of the propagators $`P_\varepsilon^L`$ of the edges times $`a`$ (SPEC.md, section 3.2, `Wick.regulated_edges`). So the regulated action is the sum over the connected pairings of these Feynman integrals, and in this form $`\chi`$ does not appear (`Wick.regulated_sum`). In the same way the regulated defect is a sum over the connected pairings of integrals with $`K_L`$ on one edge and of integrals with $`\mathbf da`$. Their signs are those of $`\mathbf d(P_1\cdots P_m\,a)`$, where $`P_e`$ is $`P_\varepsilon^L`$ on the edge $`e`$, times $`(-1)^{(H+T)n}`$ for $`n`$ vertices (`Wick.defect_edges`, `Wick.defect_sum`). All these integrals converge absolutely (`Wick.integrable_propagators`, `Wick.integrable_propagatorsHeat`). The function eta of Lean has no $`\chi`$. For $`H+T`$ even the brackets of SPEC.md are its brackets with $`(-1)^{(H+T)/2}\hbar`$ in place of $`\hbar`$, and for $`H+T`$ odd they are the same (`wordBracket_sign`). `Bulk.firstOrder` and `Bulk.bothParities` prove the first-order criterion of D5 for $`\mathfrak D^L`$ with these signs, `Bulk.Solution.corrected_pair_iff` its criterion for two closed directions, and `Bulk.Solution.square`, `Bulk.Solution.derivation` and `Bulk.Solution.jacobi` its identities. `Bulk.solution_iff_regulated` detects a solution by scalar limits of the regulated master sum for one presentation at a single positive scale, and [`wick_pair_iff`](HTProof/Fields/Solutions/BulkBracketTest.lean) detects closedness of two homogeneous directions and vanishing of their bracket. Lean takes the coefficient of $`\theta`$ in D3 on the right, hence the minus sign in `Bulk.offShell`. The two forms agree because the action is even, which is not a theorem here. Not proved here: that the defect is $`QW+\hbar\Delta W+\tfrac12\{W,W\}`$ for operators on functionals. | $`\chi`$ is `wickOrder` and $`\chi'`$ is `masterOrder`. In [Bulk/Heat.lean](HTProof/Bulk/Heat.lean): `Bulk.offShell`, `Bulk.Solution.heat`, `Bulk.Solution.master`, `Bulk.solution_iff`, `Bulk.solution_iff_heat`. In `Pairing.Operator.PairingData`: `wickOrder_laman`, `masterOrder_laman`, `wordBracket_sign`, `eta_scale`, `tendsto_wickAction`, `wickAction_small`, `tendsto_wickDefect`, `wickDefect_variation`, `wick_consistency`, `eta_loopSign`, `existence` |

Where to look, under `HTProof/`:

- **U0–U2.** `Universal/Propagator.lean` (definitions), `PropagatorClosed.lean` (U0(a), U0(c)), `PropagatorHeat.lean` (U0(b)), `Graph.lean` and
  `GraphIntegral.lean` (definitions), `GraphClosed.lean` and `GraphTest.lean` (U1), `GraphProjective.lean` (U2).
- **U3, U4.** `Universal/GraphVanish.lean`, `GraphSymmetry.lean`, `GraphShift.lean`, `GraphScaling.lean`.
- **U6–U8.** `Universal/GraphConverge.lean` and `GraphSeries.lean` (the weights), `GraphQuadraticInsertion.lean` (U7), `GraphBoxLimit.lean`
  (U8(a), U8(b)), `GraphBoxWord.lean` (U8(c)), `GraphInsertionTheorem.lean` (U8(d)).
- **Feynman integrals.** `Universal/WickMaster.lean` (one graph) and `Fields/FeynmanSums.lean` (the sums): with a cutoff $`\varepsilon>0`$ the sums over graphs
  are sums of the usual Feynman integrals, with the propagators in front of the remaining fields, as in Wick's theorem.
- **F2, F3.** `Fields/OperatorBracket.lean`, `FiniteEta.lean`, `EtaField.lean` ($\eta$), `EtaNatural.lean`, `Faithfulness.lean`.
- **D1–D5.** `Fields/EtaNilpotent.lean` (D1), `WickAction.lean` and `HeatExistence.lean` (D2–D4 with $`\chi`$), `Differential.lean`, `DualConsistency.lean`,
  `Solutions/BulkSolution.lean`, `Solutions/HomologicalIdentities.lean` (D5 and the bracket).
- **The interface.** `Bulk.lean`, `Bulk/Heat.lean`, `Bulk/Operations.lean`, `Bulk/Corrections.lean`.

## Who wrote this

Davide Gaiotto guided the proofs. The AI systems Claude (Anthropic) and Codex (OpenAI) devised and wrote them, and they wrote most of the texts.

Lean has checked all proofs. They contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`
([CheckHTProof.lean](CheckHTProof.lean)). Lean does not check that the definitions and the statements mean what the texts say. If you find an error,
a missing reference or a wrong credit, please open an [issue](https://github.com/DGaiotto/HolomorphicTopological/issues).

Most of the library formalizes known results, see [Sources](#sources). On the way some proofs emerged for statements of which we know no written
proof. Two examples are that the master equation is equivalent to $`\eta(g)=0`$ for all $`(H,T)`$, and the exact condition for holomorphic gauge theories
with matter for every $`H`$ ([docs/Examples.md](docs/Examples.md)). Lean has checked these proofs, but no person has understood them yet. So we do not
present them as new scientific results, and we claim no priority. If you know a source, please tell us. If you later find a proof which people can
read, an acknowledgment of this library would be nice.

## How to cite

For a result which was known before, please cite the papers from which it comes, see [Sources](#sources). The library can be cited as software:

D. Gaiotto, *HTProof: a Lean library for holomorphic-topological field theories*, version 0.1.0, 2026.
https://github.com/DGaiotto/HolomorphicTopological

## License

In our view the work of AI systems cannot be copyrighted, because it is a distillation of the knowledge of humanity. We claim no copyright on it. As far as
copyright applies, the library is available under the Apache License 2.0, see [LICENSE](LICENSE).
