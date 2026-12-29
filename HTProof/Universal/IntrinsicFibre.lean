module

public import HTProof.Universal.DefectOrbit
public import HTProof.Universal.GraphCollisionAction
public import HTProof.Universal.GraphPositionCurrent
public import HTProof.Universal.IntrinsicContract

/-!
# The integral over the positions at fixed times, with defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). For a graph with defect edges,
a test form and derivatives in the shifts, `positionFibre` is the integral over the positions at
fixed times. It converges absolutely at positive times for every connected graph
(`positionKernel_integrable`), also if all vertices are on the defect.

Let a set `C` of vertices be contracted. A monomial in the gradients at the vertices and in the
shifts of the edges outside `G[C]` gives such an integral for the contracted graph: the gradients
act on the test form before the contraction, and the other variables are derivatives in the shifts.
The linear functional on polynomials with these values is `fibreDual`. The value does not depend on
the order of the variables in a monomial (`fibre_word`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The integrand of the graph as a function of the configuration `x`, at the times `τ`, with the
normalization of the volume. -/
def positionKernel (τ : Times m) (x : Config D h t r s) :=
  let p := (merge D h t r s x,τ)
  normalization D h r * G.lift.zFactor u p *
    coeff Finset.univ (pullForm D m h t r s (a p.1) * product D G E h t r s 0 p)

/-- The integral of a graph with defect edges over the positions, at fixed times `τ`. -/
def positionFibre (τ : Times m) := ∫ x, positionKernel D G E u a τ x


/-- **The integral over the positions converges absolutely** for a connected graph at positive
times. -/
theorem positionKernel_integrable (hg : G.Connected) (had : E ⊆ G.edgeSet D)
    (ha : IsTestData a) (τ : Times m) (ht : ∀ i, 0 < τ i) :
    Integrable (positionKernel D G E u a τ) := by
  have hh := gauss G E u a hg ha (top D m h t r s)
  have hi := ((hh.restrict_fibre (merge D h t r s) (merge_norm D)).fibreDominated
    (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes ht).integrable
  refine hi.congr (.of_forall fun x => ?_)
  change top D m h t r s (source G E u a (ambient D (x,τ))) = _
  rw [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected D G E u a had (x,τ) ht,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
  rfl

/-- The integrand of the contracted graph for a word `w` in the gradients at the vertices and in the
shifts of the edges outside `G[C]`. -/
def outerKernel (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (w : List (G.InsertionVar C (h+r))) :=
  positionKernel (outerMarks D C) (G.contract C) (outerSpecies G E C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) t'

/-- The integral of the contracted graph over the positions converges absolutely, for every word
`w`. -/
theorem outer_integrable (hg : G.Connected) (had : E ⊆ G.edgeSet D)
    (hn : C.Nonempty) (ha : IsTestData a)
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ i, 0 < t' i) (w : List (G.InsertionVar C (h+r))) :
    Integrable (outerKernel D G E C u a t' w) :=
  positionKernel_integrable _ _ _ _ _ (G.connected_contract C hg hn)
    (outer_allowed had) (ha.partialJet _ _) t' ht

/-- The linear functional on the polynomials in the gradients and the shifts whose value on a
monomial is the integral of the contracted graph over the positions, at the times `t'` of the edges
outside `G[C]`. -/
def fibreDual (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, outerKernel D G E C u a t' (Finsupp.toMultiset d).toList z

/-- The value of `fibreDual` on the monomial of a word `w` is the integral for `w`, whatever the
order of the variables in `w` is. -/
theorem fibre_word (ha : IsTestData a) (t' : Fin (G.edgeSet C)ᶜ.card → ℝ)
    (w : List (G.InsertionVar C (h+r))) :
    fibreDual D G E C u a t' (variablesOf w) = ∫ z, outerKernel D G E C u a t' w z := by
  obtain ⟨d,hd,hp⟩ := variablesOf_monomial w
  let l := (Finsupp.toMultiset d).toList
  have he : partialJet (collapse C) (l.filterMap Sum.getLeft?) a =
      partialJet (collapse C) (w.filterMap Sum.getLeft?) a := by
    funext y
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [positionWord_perm (show BoundedDerivs (Form.coeff I a) from ⟨ha.1 I,ha.2.1 I⟩)
      (hp.filterMap Sum.getLeft?)]
  have hh := (hp.filterMap Sum.getRight?).append_left (G.outerWord C u)
  rw [hd]
  have hu : fibreDual D G E C u a t' (MvPolynomial.monomial d 1) =
      ∫ z, outerKernel D G E C u a t' l z :=
    Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d
  rw [hu]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [outerKernel,he,positionKernel,zFactor_list]
  rw [(hh.map (fun i => -yCoord i.2 ((G.contract C).edgeMap i.1
    (merge (outerMarks D C) h t r s z,t')))).prod_eq]

end HTProof.Graph.Defect.Intrinsic
end
