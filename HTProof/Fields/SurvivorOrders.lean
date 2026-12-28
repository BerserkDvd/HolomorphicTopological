module

public import HTProof.Fields.SurvivorMatching

/-!
# The inherited order at each stage of a contraction

Layer F, statement F1. Identify the edge labels of both successive
pairings with their subsequences in the full pairing. The last
unpaired letters form the same subsequence in either calculation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n l : ℕ} {w : Fin l → Fin (n+1)}
  (B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)

def joined := glue B ⟨x,expand B x.val y⟩

theorem joined_cut : cut B (joined B x y) = ⟨x,expand B x.val y⟩ :=
  cut_glue _ _

theorem inner_count :
    x.val.val.card = ((graph (joined B x y)).edgeSet B).card := by
  have h := cut_inner_card B (joined B x y)
  rw [joined_cut] at h
  exact h

theorem outer_count :
    y.val.card = ((graph (joined B x y)).edgeSet B)ᶜ.card := by
  have h := cut_outer_card B (joined B x y)
  rw [joined_cut] at h
  exact (expand_card B _ y).symm.trans h

theorem final_count : (unused y).card = (unused (joined B x y)).card := by
  rw [joined, unused_expand, Finset.card_map]

def firstIndex := Fin.castOrderIso (inner_count B x y)
def nextIndex := Fin.castOrderIso (outer_count B x y)
def finalIndex := Fin.castOrderIso (final_count B x y)

theorem first_label (i) :
    label (joined B x y) ((graph (joined B x y)).innerEdge B (firstIndex B x y i)) =
      label x.val i := by
  let p := joined B x y
  let u := fun j => label p ((graph p).innerEdge B (firstIndex B x y j))
  have hf (j) : u j ∈ x.val.val := by
    have h := (cut_inner_mem B (joined B x y) _).mpr
      (((graph (joined B x y)).innerEdge B (firstIndex B x y j)).prop)
    rw [joined_cut] at h
    exact h
  have hm : StrictMono u := (label p).strictMono.comp
    (((graph p).innerEdge B).strictMono.comp (firstIndex B x y).strictMono)
  exact congrFun (Finset.orderEmbOfFin_unique rfl hf hm) i

theorem next_label (i) :
    label (joined B x y) ((graph (joined B x y)).outerEdge B (nextIndex B x y i)) =
      embedEdge (freeLabel x.val) (label y i) := by
  let p := joined B x y
  let u := fun j => label p ((graph p).outerEdge B (nextIndex B x y j))
  have hf (j) : u j ∈ (expand B x.val y).val.val := by
    have h := (cut_outer_mem B (joined B x y) _).mpr
      (((graph (joined B x y)).outerEdge B (nextIndex B x y j)).prop)
    rw [joined_cut] at h
    exact h
  have hm : StrictMono u := (label p).strictMono.comp
    (((graph p).outerEdge B).strictMono.comp (nextIndex B x y).strictMono)
  let v := fun j => embedEdge (freeLabel x.val) (label y j)
  have hv (j) : v j ∈ (expand B x.val y).val.val :=
    Finset.mem_map.mpr ⟨_,label_mem y j,rfl⟩
  exact congrFun ((Finset.orderEmbOfFin_unique (expand_card B _ y) hf hm).trans
    (Finset.orderEmbOfFin_unique (expand_card B _ y) hv
      ((embedEdge (freeLabel x.val)).strictMono.comp (label y).strictMono)).symm) i

theorem final_label (i) :
    freeLabel (joined B x y) (finalIndex B x y i) = freeLabel x.val (freeLabel y i) := by
  let p := joined B x y
  let u := fun j => freeLabel p (finalIndex B x y j)
  let v := fun j => freeLabel x.val (freeLabel y j)
  have hv (j) : v j ∈ unused p := by
    rw [show unused p = _ from unused_expand B x y]
    exact Finset.mem_map.mpr ⟨_,freeLabel_mem y j,rfl⟩
  exact congrFun ((Finset.orderEmbOfFin_unique (final_count B x y).symm (f := u)
    (fun _ => freeLabel_mem p _) ((freeLabel p).strictMono.comp (finalIndex B x y).strictMono)).trans
    (Finset.orderEmbOfFin_unique (final_count B x y).symm hv
      ((freeLabel x.val).strictMono.comp (freeLabel y).strictMono)).symm) i

theorem first_src (i) :
    ((graph (joined B x y)).induced B).src (firstIndex B x y i) = (insideGraph B x).src i := by
  simp only [induced, insideGraph, graph]
  apply congrArg (innerVertex B).symm
  exact Subtype.ext (congrArg (fun e : Edge l => w (ofLex e).1) (first_label B x y i))

theorem first_tgt (i) :
    ((graph (joined B x y)).induced B).tgt (firstIndex B x y i) = (insideGraph B x).tgt i := by
  simp only [induced, insideGraph, graph]
  apply congrArg (innerVertex B).symm
  exact Subtype.ext (congrArg (fun e : Edge l => w (ofLex e).2) (first_label B x y i))

theorem next_src (i) :
    ((graph (joined B x y)).contract B).src (nextIndex B x y i) = (graph y).src i :=
  congrArg (fun e : Edge l => collapse B (w (ofLex e).1)) (next_label B x y i)

theorem next_tgt (i) :
    ((graph (joined B x y)).contract B).tgt (nextIndex B x y i) = (graph y).tgt i :=
  congrArg (fun e : Edge l => collapse B (w (ofLex e).2)) (next_label B x y i)

theorem final_owner (i) : collapse B (freeOwner (joined B x y) (finalIndex B x y i)) =
    freeOwner y i := congrArg (fun j => collapse B (w j)) (final_label B x y i)

end HTProof.Pairing
end
