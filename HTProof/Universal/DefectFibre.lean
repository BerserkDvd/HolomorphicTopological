module

public import HTProof.Universal.DefectRootMeasure

/-!
# Exterior amplitudes on the standard configuration space

Section 7, U8(d). Use the contracted graph with its own position
measure. Every test jet and exterior shift word is integrable at
positive exterior times, including graphs with repeated edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

def positionKernel (τ : Times m) (x : Config D h t r s) :=
  let p := (merge D h t r s x,τ)
  normalization D h r * G.lift.zFactor u p *
    coeff Finset.univ (pullForm D m h t r s (a p.1) * product D G h t r s 0 p)

def positionFibre (τ : Times m) := ∫ x, positionKernel D G u a τ x

theorem positionKernel_integrable (hm : 0 < m) (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (ha : IsTestData a) (τ : Times m) (ht : ∀ i, 0 < τ i) :
    Integrable (positionKernel D G u a τ) := by
  cases m with
  | zero => omega
  | succ m => exact (test_converges u hg hd hc ha).fibre (u := τ) ht

theorem outer_positive (hg : G.Connected) (hn : C.Nonempty) (hp : C ≠ Finset.univ) :
    0 < (G.edgeSet C)ᶜ.card := by
  by_contra! hz
  have hc := G.connected_contract C hg hn
  have he (i j : Fin (Cᶜ.card+1)) : i = j := by
    have h := hc i j
    induction h with
    | refl => rfl
    | tail _ ha _ =>
      obtain ⟨e,_⟩ := ha
      exact ((Nat.not_lt_of_le (Nat.zero_le _)) (e.isLt.trans_le hz)).elim
  have ho : Cᶜ.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using hp
  let i : Fin Cᶜ.card := ⟨0,Finset.card_pos.mpr ho⟩
  exact Fin.castSucc_ne_last i (he _ _)

def outerKernel (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (w : List (G.InsertionVar C (h+r))) :=
  positionKernel (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) t'

theorem outer_integrable (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a)
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ i, 0 < t' i) (w : List (G.InsertionVar C (h+r))) :
    Integrable (outerKernel D G C u a t' w) :=
  positionKernel_integrable _ _ _ _ (outer_positive G C hg hn hp) (G.connected_contract C hg hn)
    (outer_marked C hd) hc (ha.partialJet _ _) t' ht

def fibreDual (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, outerKernel D G C u a t' (Finsupp.toMultiset d).toList z

theorem fibre_word (ha : IsTestData a) (t' : Fin (G.edgeSet C)ᶜ.card → ℝ)
    (w : List (G.InsertionVar C (h+r))) :
    fibreDual D G C u a t' (variablesOf w) = ∫ z, outerKernel D G C u a t' w z := by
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
  have hu : fibreDual D G C u a t' (MvPolynomial.monomial d 1) =
      ∫ z, outerKernel D G C u a t' l z :=
    Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d
  rw [hu]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [outerKernel,he,positionKernel,zFactor_list]
  rw [(hh.map (fun i => -yCoord i.2 ((G.contract C).edgeMap i.1
    (merge (outerMarks D C) h t r s z,t')))).prod_eq]

end HTProof.Graph.Defect
end
