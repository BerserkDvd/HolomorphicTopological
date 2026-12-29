module

public import HTProof.Universal.DefectRimWedge
public import HTProof.Universal.GraphPositionCurrent

/-!
# Integrals over the positions with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The function `positionKernel` is
the integrand of a graph with vertices on the defect, at fixed Schwinger times, into which the
differential of the time of an edge `e` is inserted. It is minus the component `field` of the
current of the graph (`DefectDivergence.lean`) in the direction of the time of `e` (`position_eq`),
because of the minus sign in the functional `rimTop`. For a connected graph and positive times it is
integrable over the positions (`positionKernel_integrable`).

For the graph in which a set `C` of vertices is contracted these integrals define a functional
`fibreDual` on the polynomials in the derivatives of the test form and the derivatives in the shifts
of the edges outside `C`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (j : Fin (G.edgeSet C)ᶜ.card)

open MeasureTheory
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The integrand of a graph with the marked edge `e` at the times `τ`, as a function of the
positions. It contains the power of `π` in the volume of the positions and the factors of the
derivatives in the shifts. -/
def positionKernel (e : Fin m) (τ : Times m) (x : Config D h t r s) :=
  let p := (merge D h t r s x,τ)
  normalization D h r * G.lift.zFactor u p *
    rimTop D e h t r s (pullForm D m h t r s (a p.1) * product D G h t r s 0 p)

/-- The function `positionKernel` is minus the component `field` of the current in the direction of
the time of `e`. -/
theorem position_eq (e : Fin m) (τ : Times m) (ht : ∀ i, 0 < τ i) (z : Config D h t r s) :
    positionKernel D G u a e τ z = - field D G u a (time e) (z,τ) := by
  rw [field_trace _ _ _ ht]
  simp only [positionKernel,rimTop,clock,traceForm,LinearMap.neg_apply,LinearMap.comp_apply,
    LinearMap.mulRight_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,ambient,mul_neg,mul_assoc]

/-- For a connected graph and positive times the function `positionKernel` is integrable over the
positions. -/
theorem positionKernel_integrable (e : Fin m) (hg : G.Connected)
    (ha : IsTestData a) (τ : Times m) (ht : ∀ i, 0 < τ i) :
    Integrable (positionKernel D G u a e τ) := by
  simp_rw [show positionKernel D G u a e τ = fun z => - field D G u a (time e) (z,τ)
    from funext (position_eq D G u a e τ ht)]
  exact (dominated D u hg ha ht (time e)).integrable.neg

/-- The integrand of the contracted graph with the marked edge `j`, for a word `w` of holomorphic
derivatives of the test form and of derivatives in the shifts of the edges outside `C`. -/
def outerKernel (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (w : List (G.InsertionVar C (h+r))) :=
  positionKernel (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) j t'

/-- At positive times the integrand `outerKernel` is integrable over the positions of the contracted
graph. -/
theorem outer_integrable (hg : G.Connected) (_hd : D.Nonempty) (_hc : 0 < r+s)
    (hn : C.Nonempty) (_hp : C ≠ Finset.univ) (ha : IsTestData a)
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ i, 0 < t' i) (w : List (G.InsertionVar C (h+r))) :
    Integrable (outerKernel D G C j u a t' w) :=
  positionKernel_integrable _ _ _ _ j (G.connected_contract C hg hn)
    (ha.partialJet _ _) t' ht

/-- The linear functional on the polynomials in the derivatives of the test form and the derivatives
in the shifts whose value on a monomial is the integral of `outerKernel` over the positions of the
contracted graph. -/
def fibreDual (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, outerKernel D G C j u a t' (Finsupp.toMultiset d).toList z

/-- The value of `fibreDual` on the monomial of a word is the integral of `outerKernel` for this
word. It does not depend on the order of the word. -/
theorem fibre_word (ha : IsTestData a) (t' : Fin (G.edgeSet C)ᶜ.card → ℝ)
    (w : List (G.InsertionVar C (h+r))) :
    fibreDual D G C j u a t' (variablesOf w) = ∫ z, outerKernel D G C j u a t' w z := by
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
  have hu : fibreDual D G C j u a t' (MvPolynomial.monomial d 1) =
      ∫ z, outerKernel D G C j u a t' l z :=
    Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d
  rw [hu]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [outerKernel,he,positionKernel,zFactor_list]
  rw [(hh.map (fun i => -yCoord i.2 ((G.contract C).edgeMap i.1
    (merge (outerMarks D C) h t r s z,t')))).prod_eq]


end HTProof.Graph.Defect.Rim
end
