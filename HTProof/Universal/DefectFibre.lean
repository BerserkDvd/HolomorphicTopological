module

public import HTProof.Universal.DefectContract
public import HTProof.Universal.DefectOrbit
public import HTProof.Universal.GraphCollisionAction
public import HTProof.Universal.GraphPositionCurrent

/-!
# The integral over the positions at fixed times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). For a graph with vertices on
the defect `positionKernel` is the integrand at fixed times, as a function of the positions, and
`positionFibre` is its integral. For a connected graph with an edge and a vertex on the defect this
integral converges absolutely at positive times (`positionKernel_integrable`).

Let `C` be a proper nonempty set of vertices of the graph `Γ`. A word `w` of derivatives, in the
positions of the vertices or in the shifts of the edges outside `Γ[C]`, gives a function of the
positions of the contracted graph `Γ(C)`, `outerKernel`. The derivatives in the positions act on the
test form, before the positions of the vertices in `C` are set equal. The integrals of these
functions define a linear functional on the polynomials in these derivatives (`fibreDual`,
`fibre_word`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The integrand of the graph at the times `τ`, as a function of the positions of the vertices: the
top coefficient of the test form times the product of the propagators, with the factors of the
derivatives in the shifts and the normalization of the volume. -/
def positionKernel (τ : Times m) (x : Config D h t r s) :=
  let p := (merge D h t r s x,τ)
  normalization D h r * G.lift.zFactor u p *
    coeff Finset.univ (pullForm D m h t r s (a p.1) * product D G h t r s 0 p)

/-- The integral of `positionKernel` over the positions. -/
def positionFibre (τ : Times m) := ∫ x, positionKernel D G u a τ x

/-- **The integral over the positions converges absolutely** at positive times. -/
theorem positionKernel_integrable (hm : 0 < m) (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (ha : IsTestData a) (τ : Times m) (ht : ∀ i, 0 < τ i) :
    Integrable (positionKernel D G u a τ) := by
  cases m with
  | zero => omega
  | succ m => exact (test_converges u hg hd hc ha).fibre (u := τ) ht

/-- The contracted graph `Γ(C)` has an edge, if `Γ` is connected and `C` is a proper nonempty set of
vertices. -/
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

/-- The integrand of the contracted graph `Γ(C)` at the times `t'`, for a word `w` of derivatives in
the positions of the vertices of `Γ`, which act on the test form, and in the shifts of the edges
outside `Γ[C]`. -/
def outerKernel (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (w : List (G.InsertionVar C (h+r))) :=
  positionKernel (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) t'

/-- The functions `outerKernel` are integrable over the positions at positive times. -/
theorem outer_integrable (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a)
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ i, 0 < t' i) (w : List (G.InsertionVar C (h+r))) :
    Integrable (outerKernel D G C u a t' w) :=
  positionKernel_integrable _ _ _ _ (outer_positive G C hg hn hp) (G.connected_contract C hg hn)
    (outer_marked C hd) hc (ha.partialJet _ _) t' ht

/-- The linear functional on the polynomials in the derivatives in the positions of the vertices of
`Γ` and in the shifts of the edges outside `Γ[C]`, at fixed times: a monomial is sent to the
integral of the function `outerKernel` over the positions. -/
def fibreDual (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, outerKernel D G C u a t' (Finsupp.toMultiset d).toList z

/-- The value of `fibreDual` at a product of derivatives is the integral of `outerKernel`. -/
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
