module

public import HTProof.Universal.GraphCollisionDirections

/-!
# Separating the edge vectors in a marked collision

Layer U, statement U8(d). The saturated inner directions annihilate the
difference between the exterior factors and the actual factors of the
quotient graph. The inner vectors still contain the moving root.
-/

@[expose] public section

namespace HTProof.Graph.Split

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) m}
  (S : G.Split s r a b) (D : Finset (Slot m H T))

noncomputable def innerFactor (i : Slot a H T) : GraphDir (n + 1) m H T → ℂ :=
  if i ∈ S.inR D then timeVec (S.ein i.1) else G.lift.posE (S.ein i.1) i.2

noncomputable def outerFactor (i : Slot b H T) : GraphDir (r + 1) b H T → ℂ :=
  if i ∈ S.outR D then timeVec i.1 else S.outer.lift.posE i.1 i.2

noncomputable def splitFactor (i : Slot m H T) : GraphDir (n + 1) m H T → ℂ :=
  Sum.elim (fun e => S.innerFactor D (e,i.2))
    (fun e => Grassmann.extLin S.quotDir (S.outerFactor D (e,i.2))) (S.edge i.1)

theorem splitFactor_ein (i : Slot a H T) :
    S.splitFactor D (S.ein i.1, i.2) = S.innerFactor D i := by
  simp [splitFactor, edge_ein]

theorem splitFactor_eout (i : Slot b H T) :
    S.splitFactor D (S.eout i.1, i.2) = Grassmann.extLin S.quotDir (S.outerFactor D i) := by
  simp [splitFactor, edge_eout]

noncomputable def innerSlotForm : Grassmann (GraphDir (n + 1) m H T) :=
  ((slotList a H T).map fun i => ExteriorAlgebra.ι ℂ (S.innerFactor D i)).prod

theorem innerFactor_rel (i : Slot a H T) (j : GraphDir s a H T) :
    S.innerFactor D i (S.relDir j) =
      (if i ∈ S.inR D then timeVec i.1 else S.inner.posE i.1 i.2) j := by
  rw [innerFactor]
  split
  · exact S.timeVec_inner_rel _ _
  · exact S.lift_inner_rel _ _ _

theorem slotForm_of_saturated (hsat : (H + T) * s ≤ (S.inR D)ᶜ.card) :
    G.lift.slotForm D = ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ
      (S.splitFactor D i)).prod := by
  let A := S.splitFactor D
  let V := fun i : Slot m H T => if i ∈ D then (timeVec i.1 : GraphDir (n + 1) m H T → ℂ)
    else G.lift.posE i.1 i.2
  let B := fun i => V i - A i
  have hin (i : Slot a H T) : B (S.ein i.1,i.2) = 0 := by
    simp only [B, V, A, splitFactor_ein, innerFactor, inR, Finset.mem_filter, Finset.mem_univ,
      true_and, sub_self]
  have hinj : Function.Injective fun i : Slot a H T => (S.ein i.1,i.2) :=
    S.ein_injective.prodMap Function.injective_id
  let Q := (S.inR D)ᶜ.map ⟨_,hinj⟩
  have heq (i) : V i = A i + B i := by unfold B; abel
  change ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (V i)).prod = _
  simp only [heq]
  refine Grassmann.prod_map_ι_add_of_mem _ slotList_nodup A B (S.differenceSpan H T) Q
    (fun i _ => mem_slotList i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    change S.splitFactor D (S.ein j.1, j.2) ∈ _
    rw [S.splitFactor_ein, innerFactor, ite_eq_right (Finset.mem_compl.mp hj)]
    exact S.lift_inner_mem _ _
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hin j
  · rintro ⟨e,c⟩
    obtain ⟨l,rfl⟩ := S.edge.symm.surjective e
    rcases l with i|j
    · rw [show B (S.edge.symm (.inl i),c) = 0 from hin (i,c)]
      exact Submodule.zero_mem _
    · change V (S.eout j,c) - S.splitFactor D (S.eout j,c) ∈ _
      rw [S.splitFactor_eout D (j,c)]
      simp only [V, outerFactor, outR, Finset.mem_filter, Finset.mem_univ, true_and]
      split
      · have he : Grassmann.extLin S.quotDir (timeVec j : GraphDir (r + 1) b H T → ℂ) =
            timeVec (S.eout j) := Grassmann.extLin_single S.quotDir_injective _ 1
        rw [he, sub_self]
        exact Submodule.zero_mem _
      · exact S.lift_outer_sub_mem j c
  · unfold Q
    rw [Finset.card_map]
    exact S.finrank_differenceSpan.trans hsat

theorem slotForm_split (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (hsat : (H + T) * s ≤ (S.inR D)ᶜ.card) :
    G.lift.slotForm D = (-1 : ℂ) ^ S.slotInv H T •
      (S.innerSlotForm D * Grassmann.ext S.quotDir (S.outer.lift.slotForm (S.outR D))) := by
  rw [S.slotForm_of_saturated D hsat, Grassmann.prod_map_ι_shuffle
    (fun i : Slot m H T => (S.edge i.1).isLeft = true), S.filter_slotList_inner hi,
    S.filter_slotList_outer ho, Graph.slotForm, Grassmann.ext_prod_map_ι]
  simp only [List.map_map, Function.comp_def, splitFactor_ein, splitFactor_eout]
  rfl

end HTProof.Graph.Split
