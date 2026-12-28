module

public import HTProof.Universal.DefectRimWedge

/-!
# Upper-clock fibre of the contracted graph

Section 7, U7. The signed quotient kernel is the negative of the ordinary
current before the outward orientation is applied.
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

def positionKernel (e : Fin m) (τ : Times m) (x : Config D h t r s) :=
  let p := (merge D h t r s x,τ)
  normalization D h r * G.lift.zFactor u p *
    rimTop D e h t r s (pullForm D m h t r s (a p.1) * product D G h t r s 0 p)

theorem position_eq (e : Fin m) (τ : Times m) (ht : ∀ i, 0 < τ i) (z : Config D h t r s) :
    positionKernel D G u a e τ z = - field D G u a (time e) (z,τ) := by
  rw [field_trace _ _ _ ht]
  simp only [positionKernel,rimTop,clock,traceForm,LinearMap.neg_apply,LinearMap.comp_apply,
    LinearMap.mulRight_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,ambient,mul_neg,mul_assoc]

local instance ambientBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

theorem positionKernel_integrable (e : Fin m) (hg : G.Connected)
    (ha : IsTestData a) (τ : Times m) (ht : ∀ i, 0 < τ i) :
    Integrable (positionKernel D G u a e τ) := by
  simp_rw [show positionKernel D G u a e τ = fun z => - field D G u a (time e) (z,τ)
    from funext (position_eq D G u a e τ ht)]
  exact (dominated D u hg ha ht (time e)).integrable.neg

def outerKernel (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (w : List (G.InsertionVar C (h+r))) :=
  positionKernel (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) j t'

theorem outer_integrable (hg : G.Connected) (_hd : D.Nonempty) (_hc : 0 < r+s)
    (hn : C.Nonempty) (_hp : C ≠ Finset.univ) (ha : IsTestData a)
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ i, 0 < t' i) (w : List (G.InsertionVar C (h+r))) :
    Integrable (outerKernel D G C j u a t' w) :=
  positionKernel_integrable _ _ _ _ j (G.connected_contract C hg hn)
    (ha.partialJet _ _) t' ht

def fibreDual (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, outerKernel D G C j u a t' (Finsupp.toMultiset d).toList z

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
