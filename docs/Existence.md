# Perturbative existence: what is proved and what is not

This note is about D2–D4 of [SPEC.md](../SPEC.md) and uses its notation. For theories with a defect see also [Defects.md](Defects.md#what-the-theorems-do-not-say). In Lean the existence theorem is `Bulk.Solution.heat` in
[Bulk/Heat.lean](../HTProof/Bulk/Heat.lean), and `PairingData.existence` in [HeatExistence.lean](../HTProof/Fields/HeatExistence.lean).

## Earlier results

Much of this is known in Costello's formalism. The limit without counterterms exists at all loops: Li (arXiv:1112.4015 and
arXiv:1612.01292, Theorem 3.11) for $`(H,T)=(1,0)`$, Grady–Li–Li (arXiv:1507.01812, Theorem 3.10) for $`(0,1)`$,
Elliott–Gwilliam (arXiv:2204.03702, Theorem 2.5) for all topological theories of AKSZ type, Wang (arXiv:2401.08113,
Theorem 5) for $`T=0`$, and Wang–Williams (arXiv:2407.08667v3, Theorem 3.9) for all $`(H,T)`$. For Chern–Simons theories with
$`H=0`$ and $`T\ge2`$ Costello (arXiv:0706.1533, Theorem 15.2.1), who follows Kontsevich, proved that there are no
counterterms and that the quantum master equation holds. For four-dimensional Chern–Simons theory, $`(H,T)=(1,2)`$, with a
semisimple Lie algebra Costello (arXiv:1303.2632, Theorem 5.2.1) proved that there is a unique quantization with certain
symmetries. For $`T\ge2`$ Wang and Williams construct from every solution of the classical master equation a quantum field
theory and its factorization algebra (Theorem 3.27). This is stronger than the existence below.

In Costello's formalism the failure of the quantum master equation is, up to a sign, the derivative of the effective action along a local functional, the obstruction, and the equation holds if and only if the
obstruction vanishes (arXiv:0706.1533, Proposition 12.0.3, for compact manifolds). For $`(0,1)`$ and $`(1,0)`$ the quantum master equation is equivalent to a Maurer–Cartan equation (Grady–Li–Li, arXiv:1507.01812, Theorem
3.10; Li, arXiv:1612.01292, Theorem 3.15). Wang (arXiv:2401.08113, Theorem 6, Proposition 11 and Remark 12) for $`T=0`$ and Wang and Williams (Propositions 3.20 to 3.22) for all $`(H,T)`$ describe the failure of the master
equation, graph by graph, as insertions of local terms which come from Laman graphs. For BCOV theory on $`\mathbb C^H`$ Li and Wang (arXiv:2612.36741, Proposition 3.20) prove this for functionals and for the sum over all
graphs. That the consistent deformations are in general the zeros of $`\eta`$ is stated by Budzik, Gaiotto, Kulp, Williams, Wu and Yu (arXiv:2306.01039, appendix "Maurer–Cartan Equations and Quantum Field Theories") and
by Gaiotto, Kulp and Wu (arXiv:2403.13049, section "Brackets and QFTs"). The theorem below is about sums over graphs, for all $`(H,T)`$, also for $`T\le1`$, where there can be anomalies, and is checked by Lean.

## Statement

Fix $`H+T\ge1`$, fields with parities, a pairing of parity $`H+T-1`$ for which the propagator is graded symmetric, and a
parameter algebra with a nilpotent ideal and an even central $`\hbar`$. A coupling $`g`$ is a finite sum of products of
fields and their holomorphic derivatives, modulo total derivatives and constants, of total parity $`H+T`$ and with
coefficients in the ideal. If $`\eta(g)=0`$, then $`g`$ defines a perturbative theory: on every test field there is an
effective action at every scale $`L>0`$. It is the limit of the regulated sums over connected graphs, without
counterterms, and tends to the integral of $`g`$ as $`L\to0`$. The left side of the regulated master equation tends to zero
at every scale.

Conversely the master equation at one scale implies $`\eta(g)=0`$ (`Bulk.solution_iff`, `Bulk.solution_iff_regulated`).
Convergence needs no equation on $`g`$, and all integrals in the regulated action converge absolutely, jointly in the
positions and the times (`Bulk.offShell`). "Existence" is
the direction from $`\eta(g)=0`$ to the theory.

## Signs

In the notation of [SPEC.md](../SPEC.md), sections 1, 3.2 and 4.3, $`W_\Gamma`$ is the integral over the box of Schwinger times of the
coefficient of $`dt_1\cdots dt_m`$ in the integral of $`a\,\mathcal P_1\cdots\mathcal P_m`$ over the positions. In Wick's theorem the propagators $`P_\varepsilon^L`$ stand in front of the
remaining fields. The two differ by $`\chi(m)=(-1)^{(H+T+1)m(m-1)/2}`$ for a graph with $`m`$ edges: $`\chi(m)\,W_\Gamma`$ is the integral over the
positions of the propagators $`P_\varepsilon^L`$ of the edges, in their order, times $`a`$ (`Wick.regulated_edges` in
[WickMaster.lean](../HTProof/Universal/WickMaster.lean)). So the regulated action is the sum over the connected pairings of these Feynman
integrals, and in this form $`\chi`$ does not appear (`Wick.regulated_sum` in [FeynmanSums.lean](../HTProof/Fields/FeynmanSums.lean)).
For $`H+T`$ odd the sign is $`1`$. For $`H+T`$ even it is $`+,+,-,-,+,\dots`$, which is not
multiplicative in $`m`$, so it cannot be absorbed in $`g`$, in $`\hbar`$ or in the pairing. The first tree with two edges
already has the wrong sign without it.

- The left side of the master equation has its own sign $`\chi'(m)=-(-1)^{(H+T+1)m(m+1)/2}`$ (`masterOrder_laman`). With it the
  regulated left side is, for each graph, a signed sum of the integrals with the heat kernel $`K_L`$ on one edge and $`P_\varepsilon^L`$ on the others,
  over all edges, and of the integral with $`\mathbf da`$ in place of $`a`$ (`Wick.defect_edges`, `Wick.defect_sum`). The signs are those of
  $`\mathbf d(P_1\cdots P_m\,a)`$, and there is a factor $`(-1)^{(H+T)n}`$ for $`n`$ vertices.
- The library also has the sums of the $`W_\Gamma`$ without $`\chi`$ and $`\chi'`$ (`effectiveAction`), with all their theorems. For $`H+T`$ odd
  $`\chi=1`$ and $`\chi'=-1`$, so the action is the same and the left side of the master equation has the opposite sign.
- For $`H+T`$ even $`\chi(m)`$ is a linear combination of $`i^m`$ and $`(-i)^m`$. So the action with the right signs (`wickAction`)
  is a combination of two sums without $`\chi`$, with the pairing multiplied by $`i`$ and by $`-i`$. The proofs use this.
- The brackets of SPEC.md are $`(-1)^{H+T}`$ times the sum over the Laman graphs with the sign $`\chi`$. For $`H+T`$ even $`\chi`$ only
  replaces $`\hbar`$ by $`(-1)^{(H+T)/2}\hbar`$ there (`wickOrder_laman`). The function `eta` of Lean has no $`\chi`$. So
  `Bulk.Solution.heat` and `PairingData.existence` assume that it vanishes at the loop parameter `loopSign (H+T) • ħ`
  (`Bulk.signed`), where it is the $`\eta`$ of SPEC.md (`wordBracket_sign`). In the equation $`\eta(g)=0`$ the difference is visible
  only for $`T=0`$ and $`H\equiv2`$ mod 4, because the weights of the graphs with an odd number of loops vanish for $`T\ge1`$ (`eta_loopSign`).

## What the theorem does not say

1. The master equation is a statement about sums over graphs. With a cutoff $`\varepsilon>0`$ these are sums of the usual Feynman
   integrals, with the propagators in Wick's order, and the integrals converge absolutely (`Wick.regulated_sum`, `Wick.defect_sum`,
   `Wick.integrable_propagators`, `Wick.integrable_propagatorsHeat`). No theorem identifies the sums with operators $`Q`$, $`\Delta`$ and $`\{\ ,\ \}`$ on
   functionals, or relates the actions at two scales by the renormalization group flow of functionals. Wang and Williams
   (arXiv:2407.08667v3) identify the operators in Lemma 2.7. Their Proposition 3.13 is the passage from the box of Schwinger times to
   the propagators.
2. Costello and Gwilliam, *Factorization algebras in quantum field theory*, Volume 2, Definition 7.2.9.1 of the authors' draft, use parametrices
   with proper support, and that of the heat kernel does not have it. The passage between the two is standard, but it uses
   the renormalization group flow of functionals (item 1). So the theorem does not give a quantum field theory in their sense.
3. The pairing is not assumed to be nondegenerate. With zero pairing every coupling is a theory.
4. Couplings are formal: all coefficients, also of quadratic terms, are nilpotent. ($\hbar$ need not be.) On a defect of positive dimension the terms
   without fields of the defect can have any coefficients (D12).
5. Constants are dropped. For $`(H,T)=(0,1)`$ a BRST charge whose square is a nonzero constant is accepted.
6. $`\eta(g)=0`$ is a condition on the full coupling. A classical solution with $`\eta\ne0`$ may become a zero after
   terms of higher order in $`\hbar`$ are added. Zeros which differ by a field redefinition are not identified.
7. Space is flat and has no boundary, and the interactions in the bulk are invariant under translations, except for a jump at an interface and for couplings with a source on a defect (D13, D21). The scale is finite, and there is only a parity, no integer degree. Global
   anomalies, the quantization of levels and $`L\to\infty`$ are not seen.
8. The effective action is a value for each scale and each test field, written as a finite sum of products (`TestField`). No
   theorem says that the value depends only on the field. At a fixed $`\varepsilon>0`$ the regulated sum is formed from a presentation
   of $`g`$, and it is not asserted that it is independent of the presentation.
9. Joint absolute convergence in the positions and the times is not stated for the integrals over the faces $`t_e=L`$. The integrals over the
   positions with the heat kernel $`K_L`$ on one edge converge absolutely (`Wick.integrable_propagatorsHeat`). In `Bulk.Master` the left side `wickDefect` is
   defined as the sum of the short-distance insertions. That it is the limit of the regulated left side is `tendsto_wickDefect`.
