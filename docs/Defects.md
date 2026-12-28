# Using the library for theories with one defect

**Couple a bulk theory to fields and interactions on a defect, or let a coupling of the bulk jump at an interface. Then prove
perturbative existence from one equation for the bulk and one for the defect.**

The bulk is $`X=\mathbb C^{h+r}\times\mathbb R^{t+s}`$, and the defect is $`Y=\mathbb C^h\times\mathbb R^t`$, at the origin of the other $`r`$ holomorphic
and $`s`$ topological directions, $`r+s\ge1`$. For example, on $`\mathbb C\times\mathbb R`$ there are the topological lines $`(h,t)=(0,1)`$ with $`(r,s)=(1,0)`$,
the holomorphic surfaces $`(1,0)`$ with $`(0,1)`$, and the points $`(0,0)`$ with $`(1,1)`$. The fields of the bulk are defined on all of $`X`$. The defect
can have fields of its own.

## Three cases

The bulk is not changed by a defect: its equation $`\eta(g)=0`$ is the one of [HTProof.Bulk](Bulk.md). A defect adds a coupling $`\delta`$ and an equation for
it, $`\eta_Y(g,\delta)=0`$. Here $`\eta_Y`$ is a sum over graphs with vertices in the bulk and on the defect ([SPEC.md](../SPEC.md), section 7). This structure
is due to Gaiotto, Kulp and Wu (arXiv:2403.13049, sections "Further Structures and Defect Brackets" and "Defect Integrals"). The proofs, the signs and the
equivalence with the master equation are in this library.

| | A defect with $`h+t>0`$ | Any defect without fields of its own | An interface at $`u=0`$, $`(r,s)=(0,1)`$ |
| --- | --- | --- | --- |
| Import | [`Defect/Theory.lean`](../HTProof/Defect/Theory.lean) | [`Defect/Point.lean`](../HTProof/Defect/Point.lean), for example a point | [`Defect/Interface.lean`](../HTProof/Defect/Interface.lean) |
| Coupling of the bulk | $`g`$ | $`g`$ | $`g_0`$ for $`u<0`$ and $`g_1`$ for $`u>0`$ |
| Fields of the defect | any free theory `A` | none | any free theory `A` |
| Coefficients of $`\delta`$ | nilpotent in terms with a field of the defect, arbitrary in the other terms | nilpotent | nilpotent in terms with a field of the interface, arbitrary in the other terms |
| Equations | $`\eta(g)=0`$, $`\eta_Y(g,\delta)=0`$ | $`\eta(g)=0`$, $`\eta_Y(g,\delta)=0`$ | $`\eta(g_0)=\eta(g_1)=0`$, $`\eta_Y(g_0,g_1,\delta)=0`$ |
| Solutions | `Defect.Solution` | `Defect.Point.Solution` | `Defect.Interface.Solution` |

[`import HTProof.Defect`](../HTProof/Defect.lean) gives all three. The [downstream client](../scripts/DefectExamples/DefectExamples.lean) has a theory
with a nonzero interaction on the defect for all $`h`$, $`t`$, $`r`$, $`s`$ with $`h+t>0`$ and $`r+s>0`$ (`DefectExamples.coverage`, a gauge theory of a nilpotent Lie algebra), the
jump of a Chern–Simons level, and matter on a line in Chern–Simons theory. Build it with `lake -d scripts/DefectExamples build` from the root of the repository.

The letters in $`\delta`$ are the fields of the defect and the restrictions of the bulk fields
with all their holomorphic derivatives, also those normal to the defect. $`\delta`$ is taken modulo total derivatives along the defect and constants. At a point
there are no total derivatives, so $`\delta`$ is a local operator up to a constant.

## One solution

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator
open Defect.Intrinsic (FiniteCoupling)

example {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (hd : 0 < h+t) (hc : 0 < r+s)
    (hG : G.fields.Compatible) (hA : A.fields.Compatible) (P : Parameters R)
    (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)
    (h₁ : G.eta (by omega) hG (Bulk.signed (h+r) (t+s) P) g = 0)
    (h₂ : Defect.defectEta G A hd hc P g δ = 0) :
    FiniteCoupling.IsTheory g δ ∧ (∀ L > 0, Defect.Master G A P g δ L) ∧
      ∃ d : HomologicalField (Defect.defectTheory G A) P,
        ∀ X, d.differential (d.differential X) = 0 := by
  have S := Defect.solve G A hd hc hG P g δ h₁ h₂
  exact ⟨S.theory hA, S.master hA, S.operations hA, (S.operations hA).differential_square⟩
```

Write the dimensions of the bulk as the sums `h+r` and `t+s`, for example `PairingData ι (1+0) (0+1)` for a surface in $`\mathbb C\times\mathbb R`$, because Lean finds
`h`, `t`, `r` and `s` from them. Without fields on the defect take `cotangent h t (Empty.elim : Empty → Bool)` for `A`. The hypotheses `hG` and `hA` say that the propagators are graded symmetric. As in the bulk,
`G.eta` is written without the sign $`\chi`$, and `Bulk.signed` restores it. `Defect.defectEta` contains all signs. `Defect.defectEta_eq` is the formula
for it as a sum over graphs.

* Before solving any equation, `Defect.offShell` gives the limits of the regulated sums without counterterms, the limit at small scales, and the Ward
  identity: the left side of the master equation is the derivative of the effective action along the vector field $`(\eta,\eta_Y)`$, which squares to zero.
* `S.theory hA` is the existence theorem and `S.master hA L hL` the master equation on all fields at the scale $`L>0`$. Conversely `Defect.solution_iff` recovers both
  equations from the master equation at one positive scale, and `Defect.solution_iff_theory` from the existence of the theory.
* `S.operations hA` is the vector field on the interactions of the defect at the solution, with the coupling of the bulk fixed. Its differential, bracket and
  triple operation satisfy the [same identities as in the bulk](Bulk.md#interactions-and-local-operators): `differential_square`, `bracket_skew`,
  `differential_bracket` and `bracket_jacobi` in [HomologicalIdentities.lean](../HTProof/Fields/Solutions/HomologicalIdentities.lean).
* `S.perturb_iff hA` says that $`(g,\delta+n)`$ is a solution if and only if this vector field vanishes at $`n`$. `S.pair_iff hA` says that $`\delta+X\xi+Y\zeta`$ is a solution
  for all infinitesimal parameters $`\xi`$, $`\zeta`$, in all changes of the parameter algebra, if and only if $`X`$ and $`Y`$ are closed and their bracket is zero.
* `S.change hA f` is the solution after a change `f` of the parameter algebra, and `S.bulkSolution` is the solution of `HTProof.Bulk` for the bulk alone.
* Every bulk theory has the solution $`\delta=0`$ on every defect (`Defect.trivial`).

For an interface the names are the same in the namespace `Defect.Interface`, with `interfaceEta` in place of `defectEta`. There are no `trivial`, `bulkSolution`, `fromDensity`
and `defectEta_eq`: the equations of the bulk are `S.below` and `S.above`, for $`g_0=g_1`$ the solutions are those of `Defect.Solution` (`solution_same`), and the formula for the
vector field is `HTProof.Pairing.Defect.Intrinsic.Wall.eta_eq`. In `Defect.Point` the vector field is `pointEta`, there is no `hA`, and there are `offShell`, `solve`,
`solution_iff`, `solution_iff_theory`, `S.theory`, `S.master L hL` and `S.bulkSolution`, but no operations.

## An operator at a point, from scratch

The free theory and the density $`\varphi^3`$ are those of the [example for the bulk](Bulk.md#a-theory-from-scratch), written for a bulk
$`\mathbb C^{0+0}\times\mathbb R^{0+2}`$ with a point in it. The operator at the point is $`\varphi^2`$.

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator
open Defect.Oriented (Consistent restrictOp restrictOp_homogeneous consistent_point)
open Defect.Intrinsic (fieldVariation)
noncomputable section

/-- The free theory on ℝ²: an even letter `false` paired with an odd letter `true`. -/
abbrev LG : PairingData Bool (0+0) (0+2) where
  odd := id
  pair i j := if i ≠ j then 1 else 0
  parity := by intro i j h; cases i <;> cases j <;> simp_all

theorem LG_compatible : LG.fields.Compatible := by
  intro i j; cases i <;> cases j <;> simp [PairingData.fields, exchange]

/-- The density φ³ in the bulk, and the operator φ². -/
def W : Alg LG.odd (0+0) := jet LG.odd false 0 ^ 3
def O : Alg LG.odd (0+0) := jet LG.odd false 0 ^ 2

theorem W_parity : Homogeneous LG.odd (0+0+(0+2)) W := by
  unfold W Homogeneous; simp [reflect_jet, fieldSign, map_pow]
theorem O_parity : Homogeneous LG.odd (0+0) O := by
  unfold O Homogeneous; simp [reflect_jet, fieldSign, map_pow]

theorem W_euler : euler (id : Bool → Bool) true W = 0 := by
  rw [euler_partial _ _ _ (by intro p hp; simp [W, pow_succ, partialJet_mul, partialJet_jet])]
  simp [W, pow_succ, partialJet_mul, partialJet_jet]

theorem W_consistent : LG.Consistent W :=
  LG.consistent_of_classical le_rfl LG_compatible W_parity
    (by simp [PairingData.selfBracket, W_euler])

/-- The BRST variation of φ is zero, because W does not contain the letter with which φ is paired. -/
theorem variation : fieldVariation LG W false = 0 := by simp [fieldVariation, W_euler]

/-- So φ² at a point defines a theory. Two topological directions are normal to the point. Hence only
single edges join it to the bulk in the vector field, and the criterion is that φ² is BRST closed. -/
theorem O_consistent : Consistent LG W (restrictOp LG O) :=
  (consistent_point (t := 0) (s := 2) Even.zero (by norm_num) LG_compatible W_parity O_parity
    (.inl le_rfl)).mpr ⟨W_consistent, by
      simp [O, pow_two, PairingData.evolution, derivation_mul, derivation_jet, variation]⟩

/-- Coefficients ℂ[r,ħ]/(r,ħ)⁴, the coupling φ³ ⊗ r in the bulk and φ² ⊗ r at the point. -/
abbrev P := Parameters.truncated 4
abbrev g := LG.coupling P W_parity (Parameters.coupling_mem 4) rfl
abbrev δ := (Defect.labels LG.odd 0 0 0).coupling P (restrictOp_homogeneous LG O_parity)
  (Parameters.coupling_mem 4) rfl

theorem S : Defect.Point.Solution LG (by norm_num) LG_compatible P g δ :=
  Defect.Point.fromDensity O_consistent (by norm_num) LG_compatible W_parity _ P
    (Parameters.coupling_mem 4) rfl (Parameters.coupling_mem 4) rfl

example (L : ℝ) (hL : 0 < L) : Defect.Point.Master LG (by norm_num) LG_compatible P g δ L :=
  S.master L hL
```

## Interfaces and anomaly inflow

Let the coupling of the bulk be $`g_0`$ for $`u<0`$ and $`g_1`$ for $`u>0`$. The step functions of $`u`$ are not differentiated. The boundary terms of Stokes' theorem at
$`u=0`$ give the contribution of the jump. Choose a set of bulk fields which are not paired with each other, for example the fields in contrast to their momenta. Let
the jump $`g_1-g_0`$ and $`\delta`$ contain only bulk fields from this set, and each term of $`g_0`$ at most one other bulk field. Then

```math
\eta_Y(g_0,g_1,\delta)=(-1)^{h+t}(g_1-g_0)|_Y+\eta_Y(g_0,\delta)
```

(`Defect.Interface.eta_inflow`). So **a jump of the coupling of the bulk cancels the anomaly of the fields on the interface** if and only if its restriction is
$`(-1)^{h+t+1}`$ times this anomaly (`Defect.Interface.solution_iff_inflow`).

**The jump of a Chern–Simons level.** On $`\mathbb C\times\mathbb R`$ let there be a gauge theory with matter in any representation, with the coupling $`x`$, and with a
Chern–Simons term $`\tfrac12K_0(c,\partial c)\,k`$ for $`u<0`$ and $`\tfrac12K_1(c,\partial c)\,k`$ for $`u>0`$, with symmetric invariant forms $`K_0`$ and $`K_1`$. On the interface
$`\mathbb C`$ let there be chiral fields, $`\beta\gamma`$ and $`bc`$ systems, which are coupled to the gauge field by matrices $`\rho`$ which do not mix the two kinds. This is a theory
if and only if

```math
x^2=0\ \text{ or }\ \rho\ \text{is a representation, and}\qquad(K_1-K_0)\,k=\mathrm{Str}(\rho\,\rho)\,\hbar x^2,
```

where $`\mathrm{Str}`$ is the trace over the $`\beta\gamma`$ systems minus the trace over the $`bc`$ systems (`gaugeInterface_iff` in
[GaugeInterface.lean](../HTProof/Examples/GaugeInterface.lean)). For $`\mathfrak{gl}_n`$ each $`bc`$ system in $`\mathbb C^n`$ makes the level for $`u>0`$ smaller by one.
The same file has the general statement for terms without momenta which jump, for any bulk theory which is linear in the momenta and any $`\delta`$ without momenta of
the bulk (`GaugeInterface.isTheory_jump_iff`). As an example, take $`\mathfrak{gl}_2`$, one $`bc`$ system, and the levels $`1`$ and $`0`$:

```lean
import HTProof.Defect
import HTProof.Examples.GaugeInterface

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator GaugeInterface
open ChernSimons (matrixForm)
open ChiralDefect (flavors)
open LevelInterface (flavors_even)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- gl₂ gauge theory on ℂ × ℝ with matter in any representation `V`. One chiral fermion in ℂ² on the
interface `u = 0`, and the levels 1 for `u < 0` and 0 for `u > 0`, in units of ħ x². -/
example {α β V : Type} [Fintype α] [Fintype β] [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V]
    (b : Module.Basis α ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (e : Module.Basis β ℂ V)
    {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    Defect.Interface.Solution (bulk α β) (cotangent 1 0 _) one_pos (cotangent_compatible _ _ _) P
      (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (unit_mem hx) (unit_even hx')
        (matrixForm 1 0))
      (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (unit_mem hx) (unit_even hx')
        (matrixForm 0 0))
      (chiralCoupling β b (flavors (Fin 2) 0 1) (flavors_even 0 1) hx hx') := by
  refine (Defect.Interface.solution_iff_theory _ _ _ _ (cotangent_compatible _ _ _) _ _ _ _).mpr ?_
  exact (gaugeInterface_gl_iff b e (zero_mem _) Homogeneous.zero (by simp) 0 1 (fun _ => rfl)).mpr
    (by norm_num) R P x hx hx'
```

## How to prove that the vector field vanishes

Let $`F`$ be a density which defines a theory in the bulk, and $`E`$ a density on the defect. `Defect.fromDensity` and `Defect.Point.fromDensity` turn a criterion for
$`F`$ and $`E`$ into solutions over all parameter algebras. All criteria below, except those for interfaces, need the condition **`TreeCoupled`** (without fields on the
defect: `2 ≤ s ∨ ∃ b, Charged …`): there are two topological directions normal to the defect, $`s\ge2`$, or the bulk fields are of two types which are paired only with each other, no term of $`F`$ has two fields of the first type, and $`E`$ has none.
Then in $`\eta_Y`$ only graphs with a single edge join the bulk to the defect (D9), and $`F`$ acts on the operators on the defect as in the classical theory. Let $`\mathcal Q`$
be the charge with this action, also on the fields of the defect.

* **No fields on the defect.** $`F`$ and $`E`$ define a theory if and only if $`\mathcal QE`$ is a total derivative along the defect, up to a constant:
  `Defect.Oriented.consistent_iff`. At a point the condition is $`\mathcal QE=0`$: `Defect.Oriented.consistent_point`.
* **Arbitrary coefficients.** For $`h+t>0`$ and an operator of the bulk restricted to the defect, small coefficients decide about all coefficients:
  `FiniteCoupling.consistent_iff_small` in [FiniteDefect.lean](../HTProof/Examples/FiniteDefect.lean).
* **Densities linear in the momenta of the defect**, $`E=\pm\sum b_iR^i+U`$ with $`\mathcal QY^i=R^i`$, and $`t\ge1`$: if and only if $`\mathcal QR^i=0`$ for all $`i`$, and
  $`\mathcal QU`$ is a total derivative, up to a constant: `DefectData.consistent_iff`. For $`t=0`$ these conditions are necessary (`DefectData.classical`). They
  are sufficient if the $`R^i`$ lower a height of the $`Y`$, for example if they contain only bulk fields.
* **Chiral fields on a surface.** Let the bulk have a gauge field $`c`$ of a Lie algebra $`L`$, with $`\mathcal Qc=\tfrac12[c,c]`$. For $`h=1`$, $`t=0`$ and $`R=\rho(c)Y`$, with matrices
  $`\rho`$ which preserve the parity, there is one more condition from one loop, $`\mathrm{Str}(\rho(x)\rho(y))=0`$ for all $`x,y\in L`$: `chiralDefect_iff`. For $`\mathbb C^h`$ with
  $`h\ge2`$ there is a sufficient condition: `holomorphicDefect`.
* **Interfaces.** The formula above, `GaugeInterface.isTheory_jump_iff`, and for superpotentials `SuperpotentialWall.isTheory_wall_iff` and
  `SuperpotentialWall.factorization_iff`.

`import HTProof.Defect` contains `fromDensity`, `Oriented.consistent_iff`, `Oriented.consistent_point` and the theorems on `DefectData`. After
`open HTProof HTProof.Pairing Defect.Intrinsic` these names can be used as written. For the others import `FiniteDefect`, `ChiralDefect`, `GaugeInterface` or
`SuperpotentialFactorization` from `HTProof.Examples`. The names for chiral fields and for interfaces need in addition `open Examples`. The [list of the examples](DefectExamples.md) has the theories to which the criteria are applied.

## What the theorems do not say

1. As in the bulk, the theorems are about [sums over graphs](Existence.md#what-the-theorem-does-not-say). The left side of the master equation is defined as a sum over
   graphs. That it is $`QW+\hbar\Delta W+\tfrac12\{W,W\}`$ for the effective action $`W`$ is not proved. For a defect with $`h+t>0`$ the regulated sums are sums of Feynman
   integrals with the usual propagators (`Finite.regulated_sum` and `Finite.anomaly_sum` in [DefectFeynmanSums.lean](../HTProof/Fields/DefectFeynmanSums.lean)). For a point
   this is proved only for each graph, and for an interface between two couplings it is not stated.
2. There is one defect, a flat coordinate plane. The fields of the bulk are smooth across it. So defects at which the bulk fields jump or are singular, and boundary
   conditions, are not covered. An interface with $`g_0=0`$ is an interface with a free theory, not a theory on a half space. An interface
   which is a point, $`h+t=0`$, is not covered.
3. A point has no fields of its own.
4. The couplings of the bulk are formal, also on the two sides of an interface. So a jump of a level is a perturbative effect, and the levels are complex numbers in
   units of $`\hbar x^2`$. Global anomalies and the quantization of levels are not seen.
5. Constants are dropped. An anomaly at a point which is a constant is not seen, and for fields on a line a BRST charge whose square is a nonzero constant is accepted.
6. The integrals for an interface converge absolutely first over the positions and then over the times. Their joint absolute convergence is not stated.
7. Solutions are not classified, and different couplings with equivalent theories are not identified. The operations at a solution perturb only the coupling on the
   defect, and are defined for up to three inputs. Products of operators on the defect, and several defects, are not part of this release.
