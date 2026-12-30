# Using the bulk library

**Prove perturbative existence and derive algebraic properties uniformly for a broad class of bulk
holomorphic-topological (HT) theories.**

Two kinds of variation matter. Across free theories on the same geometry, graph integrals and their
identities are universal. The fields and pairings enter through contractions. For each free theory,
vary the interaction over its pointed formal deformation space. A point over a graded parameter
algebra is a coupling $`g`$ with coefficients in the chosen nilpotent ideal. The origin is the free theory.
Varying the parameter algebra accommodates infinitesimal directions and higher corrections.

## One solution

Import [`HTProof.Bulk`](../HTProof/Bulk.lean) for the heat theory and the algebra of interactions. The theorems on loop orders, on
corrections of a coupling in a square-zero ideal or in the last order, and on the universal property of interactions
are in modules which it does not import:
`HTProof.Fields.BracketLoops`, `HTProof.Fields.LoopOrder`, `HTProof.Fields.SquareZeroLifts`, `HTProof.Fields.EtaLastOrder` and
`HTProof.Fields.InteractionMaps`. The regulated sums are written as sums of the usual Feynman integrals in
`HTProof.Fields.FeynmanSums`, which it does not import either. `import HTProof` gives everything. For theories with a defect see [Defects.md](Defects.md), and for matrices of all sizes at once
[Matrices.md](Matrices.md).

```lean
import HTProof.Bulk

open HTProof HTProof.Pairing Operator

example {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
    (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (P : Parameters R) (g : G.SpaceAt P (H + T))
    (hg : G.eta hd hG (Bulk.signed H T P) g = 0) :
    Bulk.Heat G P g ∧ (G.differential hd hG (P := Bulk.signed H T P) g)^2 = 0 := by
  have s := Bulk.solve G hd hG P g hg
  exact ⟨s.heat, s.square⟩
```

Pass the original parameters `P` to `Bulk.solve`. The function `eta` is written without the sign $`\chi`$ of SPEC.md. `Bulk.signed H T P`
restores it: it replaces $`\hbar`$ by $`(-1)^{(H+T)/2}\hbar`$ if $`H+T`$ is even and changes nothing if $`H+T`$ is odd. So the hypothesis is
$`\eta(g)=0`$ for the $`\eta`$ of SPEC.md. The heat action uses the original $`\hbar`$. The sign matters only for $`T=0`$ and $`H\equiv2`$ mod 4
([`eta_loopSign`](../HTProof/Fields/HeatExistence.lean)). [Existence](Existence.md#signs) explains it.

* Before solving the equation, `Bulk.offShell G hd hG P g` gives the absolute convergence of the integrals
  in the regulated action, the small-scale limit, the regulated limits and the Ward identity for every test field.
* For a consistent density, `Bulk.fromDensity h P hr he` constructs a solution for
  any even coefficient in the nilpotent ideal. The [family criterion](../HTProof/Bulk.lean)
  quantifies over all coefficient algebras.
* `s.heat` permits linear tests into any topological complex vector space.
  `s.master L hL` gives the master equation on all fields at $`L>0`$.
  Conversely, [`Bulk.solution_iff_regulated`](../HTProof/Bulk/Heat.lean) needs only the zero limit
  of the regulated master sum after every scalar linear test, on all fields, for one
  presentation, one valid nilpotence bound and one positive scale.
* `s.operations.bracket` and `s.operations.triple` act on interactions.
  `s.unary`, `s.derivation` and `s.jacobi` use the differential `G.differential`, whose kernel
  [`Bulk.bothParities`](../HTProof/Bulk/Heat.lean) detects by the master equation.
  For a change of parameters `f : Quantum.Change P Q`, `s.change f` transports the solution.
  [`differential_change`, `bracket_change` and `triple_change`](../HTProof/Bulk/Operations.lean)
  apply to arbitrary sums of both parities.
* For closed directions `X`, `Y`, [`s.corrected_pair_iff`](../HTProof/Bulk/Corrections.lean) tests whether one mixed
  correction works after every change of parameters. The obstruction is the class of their bracket.

Always write `(P := Bulk.signed H T P)` in a statement about `G.differential` at a solution. Lean does not display this
argument, and without it the statement is about the loop parameter of `P`.

The [downstream client](../scripts/BulkExamples/BulkExamples/Heat.lean) uses only this import.
Build all [nine examples](Examples.md) with `lake -d scripts/BulkExamples build` from the repository root.

## A theory from scratch

This file defines a free theory and a density, proves that the density is consistent, and obtains a solution.

```lean
import HTProof.Bulk

open HTProof HTProof.Pairing Operator
noncomputable section

/-- Free theory at (H,T) = (0,2): an even letter `false` paired with an odd letter `true`. -/
abbrev LG : PairingData Bool 0 2 where
  odd := id
  pair i j := if i ≠ j then 1 else 0
  parity := by intro i j h; cases i <;> cases j <;> simp_all

theorem LG_compatible : LG.fields.Compatible := by
  intro i j; cases i <;> cases j <;> simp [PairingData.fields, exchange]

/-- The density φ³. -/
def W : Alg LG.odd 0 := jet LG.odd false 0 ^ 3

theorem W_parity : Homogeneous LG.odd (0 + 2) W := by
  unfold W Homogeneous; simp [reflect_jet, fieldSign, map_pow]

/-- The classical master equation. For T ≥ 2 it implies η = 0. -/
theorem W_classical : LG.selfBracket W = 0 := by
  have h : euler (id : Bool → Bool) true W = 0 := by
    rw [euler_partial _ _ _ (by intro p hp; simp [W, pow_succ, partialJet_mul, partialJet_jet])]
    simp [W, pow_succ, partialJet_mul, partialJet_jet]
  simp [PairingData.selfBracket, h]

theorem W_consistent : LG.Consistent W :=
  LG.consistent_of_classical le_rfl LG_compatible W_parity W_classical

/-- Coefficients ℂ[r,ħ]/(r,ħ)⁴ and the coupling φ³ ⊗ r. -/
abbrev P := Parameters.truncated 4
abbrev g := LG.coupling P W_parity (Parameters.coupling_mem 4) rfl

theorem s : Bulk.Solution LG (by norm_num) LG_compatible P g :=
  Bulk.fromDensity W_consistent P (Parameters.coupling_mem 4) rfl

example : Bulk.Heat LG P g := s.heat
example (L : ℝ) (hL : 0 < L) : Bulk.Master LG (by norm_num) LG_compatible P g L := s.master L hL
example : s.operations.differential ^ 2 = 0 := s.unary ▸ s.square
```

To prove that a density is consistent, use one of these criteria. All but the last come with `HTProof.Bulk`.

* For $`T\ge2`$ it is the classical master equation: `PairingData.consistent_iff_classical`.
* For $`T\ge1`$ the same holds for densities $`\sum_a b_aQ^a+W`$, where $`b_a`$ is paired with the field $`X^a`$, and $`Q^a`$ and $`W`$ are
  polynomials in the fields $`X`$ and their derivatives: `MomentumData.consistent_iff`.
* For every $`(H,T)`$ and a density of this form, let $`\mathcal QX^a=Q^a`$. If the $`Q^a`$ lower a height of the fields, it is enough that
  $`\mathcal Q^2=0`$ and that $`\mathcal QW`$ is a total derivative, up to a constant: `MomentumData.consistent_lowering`.
* For $`T=0`$ there are one-loop anomalies. They are computed for abelian matter in
  [AbelianExact](../HTProof/Examples/AbelianExact.lean) and for gauge theories in
  [HolomorphicGaugeExact](../HTProof/Examples/HolomorphicGaugeExact.lean).

The library has no formulas for the differential or the bracket of given densities. The differential can be computed from
$`\eta`$ at a perturbed coupling with `eta_oddPerturb` and `eta_dualPerturb`.

## Why formal deformations?

The construction of Budzik–Gaiotto–Kulp–Wu–Yu (arXiv:2207.14321), Budzik–Gaiotto–Kulp–Williams–Wu–Yu (arXiv:2306.01039) and
Gaiotto–Kulp–Wu (arXiv:2403.13049) extracts algebraic operations from convergent collision integrals. The brackets define $`\eta`$ and collision identities give $`\eta^2=0`$. Applications can use $`\eta`$ and its Taylor
operations without repeating the analysis.

Costello (*Renormalization and Effective Field Theory*), and Costello and Gwilliam in
[*Factorization Algebras in Quantum Field Theory*, Vol. 2](https://doi.org/10.1017/9781316678664), Chapters 7–8, give a
reference formulation of perturbative BV theory. There a local functional, the obstruction, measures the failure of the master
equation order by order in $`\hbar`$ (Theorem 7.5.0.1 of the authors' draft). Here $`\eta(g)`$ has this role, by the Ward identity
(D3 in [SPEC.md](../SPEC.md)). As in Costello (arXiv:0706.1533, Proposition 12.0.3) it holds for every $`g`$, not only for solutions of $`\eta(g)=0`$.

```math
\mathfrak D^L(g)=(dW^L)_g\bigl(\eta(g)\bigr).
```

The left side is the graph expression for the master-equation anomaly at scale $`L`$. The right
side differentiates the effective action in coupling space. Here $`(dW)_g(z)`$ is the coefficient of $`\theta`$ in
$`W(g+\theta z)`$ for an odd parameter $`\theta`$, written on the left as in SPEC.md, and $`\eta`$ has the signs of SPEC.md. At a
solution $`g_*`$, differentiation gives $`(d\mathfrak D^L)_{g_*}(h)=(dW^L)_{g_*}((d\eta)_{g_*}h)`$. A closed deformation
therefore preserves the master equation to first order at every positive scale.

It is not proved in Lean that the graph expression equals $`QW+\hbar\Delta W+\tfrac12\{W,W\}`$ for operators $`Q`$, $`\Delta`$ and
$`\{\ ,\ \}`$ on functionals. See [what the theorem does not say](Existence.md#what-the-theorem-does-not-say).

## Detecting solutions with scalar functions

Use the odd flow on couplings before specializing to a solution. For an admissible
parameter algebra $`P`$, let $`g`$ be a small coupling of total parity $`H+T`$. The flow in
[QuantumFlow](../HTProof/Fields/QuantumFlow.lean) is $`g+\theta\,\eta(g)`$ with a fresh odd variable $`\theta`$. With $`\theta`$ written on
the right, as in Lean, its coefficient is $`(-1)^{H+T+1}\eta(g)`$. A stationary point means that the
flow equals extension of scalars along $`P\to P[\theta]`$.

Write $`Q`$ for the [differential on natural scalar functions](../HTProof/Fields/QuantumFamilies.lean).
The odd flow law gives $`Q^2=0`$, and

```math
\eta(g)=0
\quad\Longleftrightarrow\quad
(QF)(g)=0\quad\text{for every natural function }F
\quad\Longleftrightarrow\quad
(Q\ell)(g)=0\quad\text{for every linear coordinate }\ell.
```

A coordinate evaluates an arbitrary linear functional on the interaction factor
and retains the parameter coefficient. These coordinates separate algebraic tensors
even for an infinite-dimensional space of interactions. This is a test on the space of
couplings. [`Bulk.master_iff_linear`](../HTProof/Bulk/Heat.lean) relates it, at the signed parameters, to the master
equation on all test fields at one scale.

For first-order variations, [QuantumJet](../HTProof/Fields/QuantumJet.lean) gives the product rule
at any coupling. At a solution the [first jet of the right derivative](../HTProof/Fields/QuantumJetChain.lean)
vanishes on closed directions. By [first-order evaluation](../HTProof/Fields/QuantumFirstOrder.lean),
a closed natural function pairs to zero with every exact interaction.

## At what order can loops enter?

For $`d=H+T>0`$ a [nonzero contribution](../HTProof/Fields/BracketLoops.lean) with $`b`$ loops has
$`2+(d-1)b`$ inputs. If $`T>0`$, then $`b`$ is even. Thus for $`d>1`$ the arity determines
the entire power of $`\hbar`$, and two inputs only have the one-edge term. The bracket $`[X,Y]_g`$ at a solution also
contains the contributions with more inputs in which $`g`$ is inserted, so it can have loop corrections.

A [presentation](../HTProof/Fields/PresentedCoupling.lean) `G.Presentation P d g` writes a coupling as
a finite sum of jet words with homogeneous coefficients in $`\mathfrak m`$. Each
input contributes one power of the ideal. If $`\hbar\in\mathfrak m^q`$, rescaling $`\hbar`$
changes $`\eta(g)`$ by an element of $`\mathrm{In}\otimes\mathfrak m^N`$ where

```math
N=2+(d-1+q)\begin{cases}1&T=0,\\2&T>0.\end{cases}
```

The [bound](../HTProof/Fields/LoopOrder.lean) applies before imposing the master equation.
Take $`q=0`$ for unrestricted $`\hbar`$. If $`\mathfrak m^N=0`$, the one-scale
[master test](../scripts/BulkExamples/BulkExamples/Corrections.lean)
reduces to the signed sum of single contractions, even with odd coefficients.
The bound for $`T=0`$, $`q=1`$ is sharp. In holomorphic abelian matter an uncancelled
charge sum first appears with $`\hbar r^{H+1}`$. The quotient by $`(r,\hbar)^{H+2}`$ loses
this term and the quotient by $`(r,\hbar)^{H+3}`$ retains it.

For $`H>0`$ and matter fields of parities $`s_i`$ and charges $`q_i`$, write $`S_{H+1}=\sum_i(-1)^{s_i}q_i^{H+1}`$ for the signed charge sum. In
[`abelian_eta_eq`](../HTProof/Examples/AbelianExact.lean) the coefficient of the specified anomaly class at the signed
parameter is $`-\sigma_H\epsilon_H S_{H+1}\hbar r^{H+1}/(H+1)!`$. Here $`\sigma_H`$ is $`(-1)^{H/2}`$ for $`H`$ even and $`1`$ for $`H`$ odd, and
$`\epsilon_H`$ is $`-1`$ if $`4\mid H`$ and $`1`$ otherwise ([LoopValue](../HTProof/Examples/LoopValue.lean)). With $`\hbar=1`$ the one-scale master
equation over $`\mathbb C[r]/(r^M)`$ decides, for all parities and charges, whether the density gives a theory if and only if $`M\ge H+2`$
([`holomorphic_oneParameter_iff`](../scripts/BulkExamples/BulkExamples/Corrections.lean)). For smaller $`M`$ one even matter field of
charge one is a counterexample.

## Interactions and local operators

[Local operators](../HTProof/Fields/OperatorAlgebra.lean) are polynomials in jets, including the identity.
Write their algebra as $`\mathbb C 1\oplus\mathrm{Op}`$ with $`\mathrm{Op}`$ the augmentation ideal.
[Interactions](../HTProof/Fields/Interactions.lean) form the vector space $`\mathrm{In}=\mathrm{Op}/\sum_i\partial_i\mathrm{Op}`$.
The map [`G.localClass`](../HTProof/Fields/PairingData.lean) uses only the field parities. It discards the constant and
takes this quotient. The [universal property](../HTProof/Fields/InteractionMaps.lean) is linear. Every linear map
on densities that kills constants and total derivatives factors uniquely through interactions.
Multiplication by another local operator need not descend.

Linearizing $`\eta`$ at a solution gives a [differential on interactions](../HTProof/Fields/Differential.lean).
Its square vanishes by $`\eta^2=0`$. By the Ward identity and detection by test fields the master equation
characterizes the same closed directions ([`Bulk.firstOrder`, `Bulk.bothParities`](../HTProof/Bulk/Heat.lean)).

The [Taylor operations](../HTProof/Fields/Solutions/BulkSolution.lean) of the vector field $`n\mapsto\eta(g+n)`$ are
`s.operations`. The [bracket](../HTProof/Fields/Solutions/HomologicalIdentities.lean) is graded skew. The differential acts by a
graded derivation and the triple operation gives an explicit homotopy for Jacobi. These are the identities with up
to three inputs. The square of the differential, the Leibniz rule and the Jacobi identity are derivatives of one identity,
`HomologicalField.square_zero`. Operations with four or more inputs are not defined in Lean.

Take homogeneous interactions $`X,Y`$ of shifted degrees $`m,n`$: the total parity of $`X`$, letters and coefficients
together, is $`H+T+1+m`$. In each extension of the parameters, take square-zero $`\xi,\zeta`$ of parities $`m+1,n+1`$ in the
parameter ideal. Put the parameters on the right.
At any fixed $`L>0`$, [`wick_pair_iff`](../HTProof/Fields/Solutions/BulkBracketTest.lean) gives

```math
\mathfrak D^L(g+X\xi+Y\zeta)=0\text{ for all parameter changes and all such }\xi,\zeta
\quad\Longleftrightarrow\quad d_g X=d_g Y=[X,Y]_g=0.
```

Here the test runs over all test fields. The coefficient of $`\xi\zeta`$ in $`\eta(g+X\xi+Y\zeta)`$ is $`(-1)^{(m+1)n}[X,Y]_g`$.
A single choice with $`\xi\zeta=0`$ cannot detect it. For closed $`X,Y`$, allowing $`Z\xi\zeta`$ adds $`d_gZ`$ to the
coefficient. The bracket is closed by the derivation law. [`corrected_pair_iff`](../HTProof/Bulk/Corrections.lean) says that
**one** $`Z`$ of shifted degree $`m+n+1`$ over the original algebra works in every extension exactly when $`[X,Y]_g`$ lies in the
image of $`d_g`$. The [client](../scripts/BulkExamples/BulkExamples/Brackets.lean) gives both tests with the full heat limits and
checks the chiral sign at $`(H,T)=(2,0)`$.

A solution modulo a stable square-zero ideal $`J`$ can have a residual
$`e=\eta(g)`$ in $`J`$. On $`J`$ the [two linear maps](../HTProof/Fields/SquareZeroLifts.lean)
are independent of the chosen lift and form a complex. The odd shift implies
that $`e`$ is closed. Its class in the cokernel of the linear part vanishes
exactly when $`g+x`$ solves the equation for some $`x`$ in $`J`$.
The [signed heat test](../scripts/BulkExamples/BulkExamples/Corrections.lean)
detects this condition at any one positive scale.

If $`\mathfrak m^{k+1}=0`$ and $`k>0`$, every term of $`\eta`$ containing a
correction of order $`k`$ has at least one other factor in $`\mathfrak m`$.
Thus [such a correction](../HTProof/Fields/EtaLastOrder.lean) cannot remove an anomaly
while keeping lower orders fixed. This argument leaves open changes at lower orders.
