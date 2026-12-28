module

public import HTProof.Fields.IntrinsicConfinement

/-!
# The two coloured graphs of a joined matching

Section 7, F1 and D3. The species of each internal edge can be read
from the first matching alone. Each external species can be read on
the quotient using the surviving letters and their new owners.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator Koszul
open scoped Classical
variable {n m h t r s l : ℕ} {ι κ : Type}
  (D C : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ)
  (x : Inside w C) (y : Next C x.val)

theorem first_color (i) :
    firstIndex C x y i ∈ innerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C ↔
      i ∈ colors D w a x.val := by
  simp only [innerSpecies,colors,Finset.mem_filter,Finset.mem_univ,true_and,first_label]

theorem next_color (ha : Confined D w a) (i) :
    nextIndex C x y i ∈ outerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C ↔
      i ∈ colors (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val)
        (a ∘ freeLabel x.val) y := by
  simp only [outerSpecies,colors,Finset.mem_filter,Finset.mem_univ,true_and,next_label,
    intrinsic_iff D a ha,intrinsic_iff _ _ (confined_outer D C a x ha)]
  rfl

private theorem transport {b k : ℕ} {W : Sort*}
    (F : ∀ d, Graph k d → Finset (Fin d) → W) (K : Graph k m) (E : Finset (Fin m))
    (K' : Graph k b) (E' : Finset (Fin b)) (hm : b = m)
    (hs : ∀ i, K.src (Fin.castOrderIso hm i) = K'.src i)
    (ht : ∀ i, K.tgt (Fin.castOrderIso hm i) = K'.tgt i)
    (hc : ∀ i, Fin.castOrderIso hm i ∈ E ↔ i ∈ E') : F m K E = F b K' E' := by
  subst m
  have hv : E = E' := Finset.ext hc
  have ha : K.src = K'.src := funext hs
  have hb : K.tgt = K'.tgt := funext ht
  have he : K = K' := by cases K; cases K'; congr
  rw [he,hv]

theorem first_colored {W : Sort*} (F : ∀ d, Graph C.card d → Finset (Fin d) → W) :
    F _ ((graph (joined C x y)).induced C)
        (innerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C) =
      F _ (insideGraph C x) (colors D w a x.val) :=
  transport F _ _ _ _ (inner_count C x y) (first_src C x y) (first_tgt C x y)
    (first_color D C a x y)

theorem next_colored (ha : Confined D w a) {W : Sort*}
    (F : ∀ d, Graph (Cᶜ.card+1) d → Finset (Fin d) → W) :
    F _ ((graph (joined C x y)).contract C)
        (outerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C) =
      F _ (graph y) (colors (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val)
        (a ∘ freeLabel x.val) y) :=
  transport F _ _ _ _ (Pairing.outer_count C x y) (next_src C x y) (next_tgt C x y)
    (next_color D C a x y ha)

theorem first_tightness :
    Graph.Defect.Intrinsic.tau D (graph (joined C x y)) (colors D w a (joined C x y)) C h t r s =
      Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C)
        (insideGraph C x) (colors D w a x.val) Finset.univ h t r s := by
  refine Eq.trans ?_ (first_colored D C a x y fun _ K E =>
    Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C) K E Finset.univ h t r s)
  rw [tau_inner,Graph.Defect.liftSet_top]

end HTProof.Pairing.Defect.Intrinsic
end
