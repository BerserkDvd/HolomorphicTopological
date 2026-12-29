module

public import HTProof.Fields.IntrinsicTwoStage

/-!
# The fields of the defect are at vertices on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. `Confined D w a` says that every letter which is
a field of the defect belongs to a vertex in `D`, the set of the vertices on the defect. The words
of the two couplings have this property (`tuple_confined`).

Let `x` be an inner matching for a set `C` of vertices, that is, a matching of letters at the
vertices in `C`. If `C` is contracted, the new vertex is on the defect if `C` meets the defect. The
letters which `x` leaves have the property again (`confined_outer`). So the scalars and the parities
of their pairs can be computed before or after the contraction (`outer_odd`, `outer_pair`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator Koszul
open scoped Classical
variable {n m h t r s l : ℕ} {ι κ : Type}
  (D C : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ)
  (x : Inside w C) (y : Next C x.val)

/-- Every letter which is a field of the defect belongs to a vertex on the defect. `w` gives the
vertices of the letters and `a` their labels. -/
def Confined (D : Finset (Fin n)) (w : Fin l → Fin n) (a : Fin l → ι ⊕ κ) :=
  ∀ i, (a i).isRight → w i ∈ D

/-- In this case a pair is a defect edge if and only if both letters are fields of the defect. -/
theorem intrinsic_iff (ha : Confined D w a) (e : Edge l) :
    intrinsicEdge D w a e ↔ (a (ofLex e).1).isRight ∧ (a (ofLex e).2).isRight :=
  ⟨And.right,fun h => ⟨⟨ha _ h.1,ha _ h.2⟩,h⟩⟩

/-- The property holds for the letters which the inner matching `x` leaves, after the contraction of
`C`. -/
theorem confined_outer (ha : Confined D w a) :
    Confined (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val) (a ∘ freeLabel x.val) :=
  fun i hi => Finset.mem_image_of_mem _ (ha (freeLabel x.val i) hi)

/-- The odd letters among those which the inner matching `x` leaves are the odd letters of the
shorter list `a ∘ freeLabel x.val` of labels. -/
theorem outer_odd (o : ι ⊕ κ → Bool) :
    freeOdd x.val (oddPlaces o a) = oddPlaces o (a ∘ freeLabel x.val) := by
  ext i
  simp [freeOdd,oddPlaces]

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- The scalars of the pairs of the letters which `x` leaves do not change if `C` is contracted. -/
theorem outer_pair (ha : Confined D w a) :
    freePair (pair G A D w a) x.val =
      pair G A (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val) (a ∘ freeLabel x.val) := by
  funext e
  let f := freeLabel x.val
  let i := (ofLex e).1
  let j := (ofLex e).2
  have hs : (ofLex (embedEdge f e)).1 = f i := rfl
  have ht : (ofLex (embedEdge f e)).2 = f j := rfl
  rw [freePair,Function.comp_apply,pair,hs,ht,pair]
  simp only [f.injective.eq_iff,Function.comp_apply]
  cases hi : a (f i) <;> cases hj : a (f j)
  all_goals try rfl
  have hm : internal w D (embedEdge f e) :=
    ⟨ha _ (by rw [hs,hi]; rfl),ha _ (by rw [ht,hj]; rfl)⟩
  have ho : internal (Graph.collapse C ∘ freeOwner x.val) (Graph.Defect.outerMarks D C) e :=
    ⟨Finset.mem_image_of_mem _ hm.1,Finset.mem_image_of_mem _ hm.2⟩
  dsimp only
  rw [ite_eq_left hm,ite_eq_left ho]

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- **In the words of the two couplings the fields of the defect are at vertices on the defect**,
since the words of the bulk contain only fields of the bulk. -/
theorem tuple_confined (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Confined (marked e) (JetWord.owner (words B Y e)) (JetWord.labels (words B Y e)) := by
  have hh (i) (j : Fin (words B Y e i).len) :
      ((words B Y e i).label j).isRight → i ∈ marked e := by
    revert j
    simp only [Function.comp_apply,marked,Finset.mem_filter,Finset.mem_univ,true_and]
    cases e i <;> simp [bulkWord]
  intro i
  exact hh _ _

end HTProof.Pairing.Defect.Intrinsic
end
