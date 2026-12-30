# Using the library for matrices of all sizes

**Write the couplings with cyclic words in place of traces. Then one equation is the condition for all sizes of the matrices at once, and the effective action is
sorted by surfaces.**

"Theory", "existence" and "anomaly" have the weaker sense explained at the beginning of the [README](../README.md): they are about sums over graphs, for given couplings. See also
[what the theorems do not say](#what-the-theorems-do-not-say).

The integral of a Feynman graph does not depend on the size $`N`$ of the matrices. Only the sum over the matrix indices does. This sum turns the graph into a surface made of
strips, as 't Hooft found: every closed index line gives a factor $`N`$, and the other index lines give the traces of the remaining fields. So $`N`$ enters
only as the value of a variable. The precise statements are M1 to M9 in section 8 of [SPEC.md](../SPEC.md), and the overview of the theorems is in [Uniform.lean](../HTProof/Uniform.lean).
That one equation is enough for all $`N`$ was proved before by Costello and Li for holomorphic Chern–Simons theory coupled to BCOV theory.
[Sources](Sources.md#matrices) says what else was known.

## A quiver gauge theory from scratch

The quickest way to a theory for all sizes is a quiver. There are gauge nodes, flavour nodes and arrows, and the sizes at the nodes are independent of each other. Each gauge
node has a gauge field with values in $`\mathfrak{gl}_N`$ and its momentum. Each arrow from $`s`$ to $`t`$ is an even matter field, a matrix with rows for the node $`s`$ and columns for the node $`t`$, also with
its momentum. For even $`H+T`$ there can be a superpotential, a combination of products of traces along closed paths of arrows. This gives a gauge theory of BF type
on $`\mathbb C^H\times\mathbb R^T`$.

* For $`T\ge1`$ every quiver with every superpotential is a theory for all sizes ([`quiver_topological`](../HTProof/Examples/Quivers/Anomaly.lean)).
* For $`T=0`$ it is one if and only if the arrows are balanced (`quiver_iff`, for a coupling with the parameter $`x`$ and $`x^{H+1}\ne0`$). For even $`H`$ this means that there are as many arrows from each gauge node to each node as in the opposite direction. For odd $`H`$
  each gauge node must have exactly one arrow to itself and no other arrow. The superpotential does not matter. If the arrows are not balanced, `quiver_eta` gives the anomaly in words, for every $`H`$.

In this example $`H=2`$ and $`T=0`$. The quiver has a gauge node with an arrow to itself, a flavour node, and an arrow in each direction between the two.

```lean
import HTProof.Bulk
import HTProof.Uniform
import HTProof.Examples.Quivers.Theories

open HTProof HTProof.Strings HTProof.Pairing HTProof.Uniform HTProof.Uniform.Quiver

/-- One gauge node and one flavour node. The arrow `0` goes from the gauge node to itself, the arrow `1` goes from
the gauge node to the flavour node, and the arrow `2` goes back. -/
def quiver : Types (Fin 3) (Unit ⊕ Unit) :=
  ⟨![.inl (), .inl (), .inr ()], ![.inl (), .inr (), .inl ()]⟩

/-- There are as many arrows in each direction. The permutation exchanges the arrows `1` and `2`. -/
theorem balanced : Balanced quiver (2 + 1) :=
  balanced_of_reverse (by decide) (Equiv.swap 1 2) (by decide) (by decide)

/-- The superpotential is the trace along the closed path `0, 1, 2`. -/
theorem closed : quiver.IsClosed [0, 1, 2] :=
  ⟨List.cons_ne_nil _ _, .inl (), rfl, rfl, rfl, rfl⟩

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- One coupling for all sizes. -/
noncomputable def g : Space (types quiver) (free Unit (Fin 3) 2 0) P 2 :=
  coupling quiver P two_pos (path_mem _ even_two closed) hx he

/-- Indices for `N` colours and `F` flavours. -/
def indices (N F : ℕ) : Fin N ⊕ Fin F → Unit ⊕ Unit := Sum.map (fun _ => ()) fun _ => ()

/-- **For all numbers of colours and flavours and every even loop parameter there is a theory.** -/
theorem theory (N F : ℕ) (ħ : R) (hħ : P.parity ħ = ħ) :
    Bulk.Solution ((free Unit (Fin 3) 2 0).matrices (types quiver) (indices N F)) two_pos
      (matrices_compatible _ _ (free_compatible 2 0)) (P.atLoop ħ hħ) ((g hx he).ev (indices N F) ħ hħ) :=
  quiver_solution _ _ hx he balanced _ _ ħ hħ

/-- So the master equation holds at every scale `L > 0`. -/
example (N F : ℕ) (ħ : R) (hħ : P.parity ħ = ħ) (L : ℝ) (hL : 0 < L) := (theory hx he N F ħ hħ).master L hL

/-- With `N` even and `M` odd colours: the types of the indices, and the maps to the nodes and to the parities. -/
def superIndices (N M F : ℕ) : (Fin N ⊕ Fin M) ⊕ Fin F → Bool ⊕ Unit :=
  Sum.map (Sum.elim (fun _ => false) fun _ => true) fun _ => ()
def nodeOf : Bool ⊕ Unit → Unit ⊕ Unit := Sum.map (fun _ => ()) id
def isOdd : Bool ⊕ Unit → Bool := Sum.elim id fun _ => false

/-- **The same with the gauge algebra `𝔤𝔩(N|M)`.** -/
theorem superTheory (N M F : ℕ) (ħ : R) (hħ : P.parity ħ = ħ) :
    Bulk.Solution (((free Unit (Fin 3) 2 0).supermatrices (types quiver) nodeOf isOdd).matrices (superTypes _ nodeOf)
        (superIndices N M F)) two_pos
      (matrices_compatible _ _ (super_compatible isOdd (free_compatible 2 0))) (P.atLoop ħ hħ)
        (((g hx he).super nodeOf isOdd).ev (superIndices N M F) ħ hħ) :=
  solution_super nodeOf isOdd two_pos (free_compatible 2 0) (types_opposite quiver 2 0)
    (quiver_zero two_pos (path_mem _ even_two closed) hx he balanced) _ ħ hħ
```

With `import HTProof.Bulk` the solution `theory hx he N F ħ hħ` has everything that [one solution of a bulk theory](Bulk.md#one-solution) has. `HTProof.Uniform` alone has the theorems on the effective action, but not the
algebraic operations. For $`H=2`$ examples in [Theories.lean](../HTProof/Examples/Quivers/Theories.lean) are the fields and superpotentials of
the holomorphic twists of supersymmetric quantum chromodynamics (`chromodynamics_solution`), of $`N=4`$ supersymmetric gauge theory (`threeLoops_solution`) and of the conifold gauge theory
(`conifold_solution`), as Budzik–Gaiotto–Kulp–Williams–Wu–Yu (arXiv:2306.01039, sections 4.1 and 4.2) describe them. The gauge algebra of each node is $`\mathfrak{gl}_N`$, so the gauge groups are $`U(N)`$. The condition is the one for all sizes. For given sizes it can be weaker.

## General couplings

Let $`\phi_i`$ be the fields of a free theory `G`. Each field becomes a matrix. The indices have types, and `q : Types ι A` says which types the rows and columns of $`\phi_i`$ have.
Fields can be paired only if their types are opposite (`Opposite q G`), which is always true for one type.

| | |
| --- | --- |
| `G.matrices q τ` | the free theory of the matrix entries, for a finite set $`I`$ of indices with the types $`\tau:I\to A`$ |
| `Space q G P d` | the interactions of the parity $`d`$ in words: sums of products of cyclic words with coefficients in the ideal of `P`, times polynomials in $`\hbar^2`$ and variables $`\nu_a`$; the couplings have $`d=H+T`$ |
| $`\nu_a`$ | the empty word of the type $`a`$, that is the trace of the unit matrix |
| `g.ev τ ħ he` | the value of a coupling: a coupling of `G.matrices q τ` for the even loop parameter $`\hbar`$ |
| `eta hd hG hq g` | the vector field in words |

A product of $`b`$ words with the coefficient $`\hbar^{2g}\prod_a\nu_a^{h_a}`$ has the value $`\hbar^{2g+b-1}\prod_a(\hbar N_a)^{h_a}`$ times the product of the $`b`$ traces. This is the weight of a surface of genus $`g`$ with $`b`$
boundaries which carry fields and $`\sum_ah_a`$ boundaries without fields.

```lean
import HTProof.Uniform

open HTProof HTProof.Strings HTProof.Strings.Lines HTProof.Pairing HTProof.Uniform

variable {ι A I R : Type} [Ring R] [Algebra ℂ R] [Fintype I] {H T : ℕ} (hd : 0 < H + T)
  {q : Types ι A} {G : Operator.PairingData ι H T} (hG : G.fields.Compatible) (hq : Opposite q G)
  {P : Parameters R} (g : Space q G P (H + T)) (τ : I → A) (ħ : R) (he : P.parity ħ = ħ)

/-- The value of the vector field is the vector field at the value. -/
example : (eta hd hG hq g).ev τ ħ he = (G.matrices q τ).eta hd (matrices_compatible q τ hG)
    (Bulk.signed H T (P.atLoop ħ he)) (g.ev τ ħ he) := eta_ev hd hG hq g τ ħ he

/-- **One equation for all sizes.** -/
example : eta hd hG hq g = 0 ↔ ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : R) (he : P.parity ħ = ħ),
    Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atLoop ħ he) (g.ev τ ħ he) :=
  solution_iff hd hG hq g

/-- The effective action is the sum over the genus `x.1` and the number `x.2` of traces. -/
example {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField (G.matrices q τ).odd H T σ J)
    {L : ℝ} (hL : 0 < L) :
    (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (ħ ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (g.actionAt φ L (boundarySizes (P.atLoop ħ he) (sizes τ)) x.1 x.2) :=
  action_ev_genus hd hG hq g φ hL ħ he

/-- The values for all sizes and all complex `ħ ≠ 0` determine a coupling. -/
example (g' : Space q G P (H + T)) (h : ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), ħ ≠ 0 →
    g.evNumber τ ħ = g'.evNumber τ ħ) : g = g' := Space.ext_ev h
```

## What the surfaces say

* **The effective action** at a scale $`L>0`$ is $`\sum_{g,b}\hbar^{2g+b-1}W_{g,b}`$, where $`W_{g,b}`$ depends on the sizes only through $`\lambda_a=\hbar N_a`$. Every $`W_{g,b}`$ exists without counterterms (`tendsto_actionAt`), and the master
  equation holds for each genus and number of traces separately (`eta_eq_zero_iff_anomalyAt`).
* **The planar limit.** Let the sizes grow in proportion to $`N`$, let $`\hbar=\lambda/(N+1)`$, and let the external fields be in a fixed block of the matrices. Then the effective action has a finite expansion in $`1/(N+1)`$, and its limit is
  $`W_{0,1}`$ (`tends_action`).
* **Genus by genus.** The condition is a nonlinear equation in genus zero, and a linear equation in every higher genus (`eta_eq_zero_iff_genus`).
* **Spectators.** In a graph of genus $`g`$ which contributes to the vector field, at most $`g+1`$ traces of each vertex have contracted fields (`activeWords_le`). So in genus zero only one trace of each vertex takes part, and the other traces are
  only multiplied. The reason is that no vertex disconnects a Laman graph.
* **Local operators.** The BRST operator of a uniform coupling acts on products of cyclic words. At a solution its square is zero (`localDifferential_square`), and in genus zero it is a derivation (`localDifferential_genus_zero`). For
  couplings with single traces `localDifferential_traces` says which numbers of traces occur for each number of loops. One loop maps a trace to two traces, or to one trace with a factor $`\hbar N`$, or, if no letter is left, to a constant with two such factors (`oneLoop_trace`).
  A factor $`\hbar N`$ occurs only if two neighbouring letters of the trace are contracted (`neighbours_of_closedLine`).

## Supermatrices, singlets and mesons

| Fields | Weight | Theorems |
| --- | --- | --- |
| Supermatrices (M7): the same coupling, written with supertraces | a closed index line gives $`\hbar(N-M)`$ for $`\mathfrak{gl}(N\vert M)`$, and only this number enters | `solution_super`, `superSize_gl`, `actionAt_super_congr` |
| Fields without indices, or singlets (M8), for example the bulk fields, if the matrices live only on a defect | with $`\hbar=\kappa^2`$ a trace has the factor $`\kappa^2`$ and a singlet the factor $`\kappa`$, and there is $`1/\kappa^2`$ in front; a single singlet needs a coefficient with $`\hbar^2`$ or $`\nu_a`$, so no exponent is negative | `singletSolution_iff`, `singletValue_product` |
| Rows and columns, or fundamental and antifundamental fields (M9), with the flavour as a label of the field | all mesons of a term together have the factor $`\hbar`$ of one trace | `mesonSolution_iff`, `mesonValue_product` |

If the number of the flavours is a size which can change, a flavour node of a quiver is the better description, as in the first example. Then every trace has its own factor $`\hbar`$. For $`N`$ colours and $`\vert\varphi\vert`$
flavours on $`\mathbb C`$ the anomaly is in `quarks_uniform`: the loop of the quarks cannot cancel the loop of the ghosts for all $`N`$.

## Defects, surfaces and interfaces

All this is also proved for a theory with one defect of dimension $`h+t>0`$, except for the statements on local operators. The bound for spectators holds for the vertices on the defect, and if at least two topological
directions are normal to the defect, for all vertices (`activeWords_le_defect`, `activeWords_le_of_defectTerm`). There is a second equation in words, for a coupling $`\delta`$ on the defect (`defectSolution_iff`, and with singlets or mesons `singletDefectSolution_iff` and
`mesonDefectSolution_iff`).

* **A stack of branes in a bulk.** Let the fields of the bulk have no indices, and let the fields of the defect be matrices. Then `singletDefectSolution_iff` is one equation for the couplings of the bulk to $`N`$ branes for all $`N`$. The simplest
  coupling is a source, with the value $`\kappa N s`$ for a field $`s`$ of the bulk (`singletSource_ev`). Its coefficient can be a finite number.
* **Chiral matter on a surface** in a quiver gauge theory, if the bulk has a topological direction or balanced arrows and $`x^2\ne0`$, defines a theory for all sizes if and only if between each gauge node and each node there are as many even as odd chiral fields, in both directions together ([`surface_iff`](../HTProof/Examples/Quivers/Levels.lean)).
* **Interfaces.** On $`\mathbb C\times\mathbb R`$ the Chern–Simons levels can jump at a surface. The values define an interface between two theories for all sizes if and only if the jump is the anomaly of the chiral matter on
  the surface ([`interface_theory_iff`](../HTProof/Examples/Quivers/Interface.lean)). By `jumps_quarks` one chiral fermion in the adjoint representation of $`\mathfrak{gl}_N`$ contributes one term with
  $`\lambda=\hbar N`$ and one word, and one term with two words.

## How to prove that the vector field vanishes

By `solution_iff_complex` it is enough to prove for each finite set of indices and each complex $`\hbar\ne0`$ that the value is a theory, with any [criterion for bulk theories](Bulk.md). Then the uniform statement follows, also with $`\hbar`$ as a parameter.
[UniformChernSimons.lean](../HTProof/Examples/UniformChernSimons.lean) is a complete example: Chern–Simons theory of $`\mathfrak{gl}_N`$ for $`T\ge2`$ and odd $`H+T`$, where only the classical bracket of the density has to vanish.

## What the theorems do not say

* The matrices are those of $`\mathfrak{gl}_N`$ and $`\mathfrak{gl}(N\vert M)`$, with independent sizes for several types of indices. The algebras $`\mathfrak{sl}_N`$, $`\mathfrak{so}_N`$ and $`\mathfrak{sp}_N`$ are not treated.
* The equation in words is the condition for all sizes. For given sizes there can be more theories. The sizes can be related, for example if there are equal numbers of quarks and antiquarks at two different flavour nodes, and there are relations between the traces of
  small matrices.
* If for each $`N`$ there is a correction which solves the equation, it is not proved that there is one for all $`N`$ at once. For fields at a point this is a theorem of Ginot, Gwilliam, Hamilton and Zeinalian, see [Sources](Sources.md#matrices).
* The planar limit, the interfaces and the statement on the numbers of loops are proved for matrices without singlets and mesons.
* For singlets and mesons together only the values, the vector fields and the bound for spectators are treated. For theories with a defect the BRST operator on the local operators of the defect is not treated.
* With mesons it is not stated that the BRST operator is a derivation in the lowest order.
* All limitations of the library for one size apply here too, see [Existence](Existence.md#what-the-theorem-does-not-say).
