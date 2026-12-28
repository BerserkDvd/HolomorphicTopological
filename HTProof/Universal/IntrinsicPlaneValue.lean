module

public import HTProof.Universal.IntrinsicExteriorSupport

/-!
# The autonomous defect amplitude as a quotient

Section 7, U8(d) and D3. If every remaining vertex is marked, only
intrinsic propagators and tangential edge derivatives contribute.
The surviving integral is exactly the ordinary positive-scale amplitude
of the defect on the restricted test form.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory BoxTrace MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (L : ℝ)

variable (q : List (Fin m × Fin (h+r)))

def planeValue (b : Probe n h t r s) (L : ℝ) :=
  if he : E = Finset.univ ∧ ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q then
    G.WL (planeTest b) he.2.choose.get L
  else 0

theorem graphValue_plane (b : Probe n h t r s) (hd : D = Finset.univ)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    graphValue D G E q.get b.a L = planeValue G E q b L := by
  unfold planeValue
  split
  next he =>
    have hm := he.2.choose_spec
    generalize he.2.choose = w at *
    rw [← hm,he.1]
    refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
    exact plane_fibre _ b w.get hd (plane_zFactor D G w) τ (fun i => (hτ i (Set.mem_univ _)).1)
  next he =>
    refine graphValue_zero D G E q.get b.a L fun z hz => ?_
    by_cases hy : E = Finset.univ
    · left
      obtain ⟨e,j,hj⟩ := (plane_or_normal q).resolve_left (fun h => he ⟨hy,h⟩)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi,shift_zero D G (had (hy.symm ▸ Finset.mem_univ e)),neg_zero]
    · right
      rw [pure D G (on_ambient D z) hz hc _ hd,ite_eq_right hy]

def planeFunctional (ha : IsTestData a) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let w := (Finsupp.toMultiset d).toList
    planeValue (G.contract C) (outerSpecies G E C)
      (G.outerWord C u ++ w.filterMap Sum.getRight?)
      (⟨_,ha.partialJet (collapse C) (w.filterMap Sum.getLeft?)⟩ : Probe _ h t r s) L

theorem contracted_plane (ha : IsTestData a) (hd : outerMarks D C = Finset.univ)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    contracted D G E C u a L = planeFunctional G E C u a L ha := by
  apply (basisMonomials _ ℂ).ext
  intro p
  rw [contracted,planeFunctional,Module.Basis.constr_basis,Module.Basis.constr_basis]
  let w := (Finsupp.toMultiset p).toList
  exact graphValue_plane (outerMarks D C) (G.contract C) (outerSpecies G E C) L
    (G.outerWord C u ++ w.filterMap Sum.getRight?)
    (⟨_,ha.partialJet (collapse C) (w.filterMap Sum.getLeft?)⟩ : Probe _ h t r s)
    hd (outer_allowed had) hc

end HTProof.Graph.Defect.Intrinsic
end
