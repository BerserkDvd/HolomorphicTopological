module

public import HTProof.Fields.IntrinsicConfinement

/-!
# The defect edges of the inner and of the outer matching

Layer F, for statement D8 of `SPEC.md`, section 7. Let a matching be composed of an inner matching
`x` of letters at the vertices in a set `C` and an outer matching `y` of the letters which `x`
leaves. The graph on `C` and the contracted graph inherit the defect edges of the whole graph
(`innerSpecies`, `outerSpecies`).

* `first_color`, `first_colored`: the graph on `C` with its defect edges is that of `x`.
* `next_color`, `next_colored`: the contracted graph with its defect edges is that of `y`. The
  defect edges of `y` are computed from the letters which `x` leaves and their new vertices. Here
  the fields of the defect have to be at vertices on the defect (`Confined`).
* `first_tightness`: so the condition `τ = 0` for `C` depends only on the inner matching.

The edges of the two graphs are numbered by different types. So the statements about graphs are made
for arbitrary functions `F` of a graph and its defect edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator Koszul
open scoped Classical
variable {n m h t r s l : ℕ} {ι κ : Type}
  (D C : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ)
  (x : Inside w C) (y : Next C x.val)

/-- An edge of the graph on `C` is a defect edge of the whole matching if and only if it is a defect
edge of the inner matching `x`. -/
theorem first_color (i) :
    firstIndex C x y i ∈ innerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C ↔
      i ∈ colors D w a x.val := by
  simp only [innerSpecies,colors,Finset.mem_filter,Finset.mem_univ,true_and,first_label]

/-- An edge of the contracted graph is a defect edge of the whole matching if and only if it is a
defect edge of the outer matching `y`, if the fields of the defect are at vertices on the defect. -/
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

/-- **The graph on `C` and its defect edges are those of the inner matching `x`**, for every
function `F` of them. -/
theorem first_colored {W : Sort*} (F : ∀ d, Graph C.card d → Finset (Fin d) → W) :
    F _ ((graph (joined C x y)).induced C)
        (innerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C) =
      F _ (insideGraph C x) (colors D w a x.val) :=
  transport F _ _ _ _ (inner_count C x y) (first_src C x y) (first_tgt C x y)
    (first_color D C a x y)

/-- **The contracted graph and its defect edges are those of the outer matching `y`**, for every
function `F` of them, if the fields of the defect are at vertices on the defect. -/
theorem next_colored (ha : Confined D w a) {W : Sort*}
    (F : ∀ d, Graph (Cᶜ.card+1) d → Finset (Fin d) → W) :
    F _ ((graph (joined C x y)).contract C)
        (outerSpecies (graph (joined C x y)) (colors D w a (joined C x y)) C) =
      F _ (graph y) (colors (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val)
        (a ∘ freeLabel x.val) y) :=
  transport F _ _ _ _ (Pairing.outer_count C x y) (next_src C x y) (next_tgt C x y)
    (next_color D C a x y ha)

/-- The number `τ` of the set `C` in the whole graph is the number `τ` of the graph of the inner
matching. -/
theorem first_tightness :
    Graph.Defect.Intrinsic.tau D (graph (joined C x y)) (colors D w a (joined C x y)) C h t r s =
      Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C)
        (insideGraph C x) (colors D w a x.val) Finset.univ h t r s := by
  refine Eq.trans ?_ (first_colored D C a x y fun _ K E =>
    Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C) K E Finset.univ h t r s)
  rw [tau_inner,Graph.Defect.liftSet_top]

end HTProof.Pairing.Defect.Intrinsic
end
