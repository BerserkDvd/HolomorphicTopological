module

public import HTProof.Universal.DefectInduced

/-!
# Contracting a set of vertices of a graph with vertices on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). In the graph `Γ(C)` the
vertices of a set `C` are contracted to one vertex, which is the last one. This vertex lies on the
defect if and only if `C` contains a vertex on the defect (`root_marked`). The vertices of `Γ(C)` on
the defect are `outerMarks D C`.

The numbers `τ` are additive: if `U` is a set of vertices of `Γ(C)` which contains the contracted
vertex, and `U'` is its preimage in `Γ`, then `τ(Γ(C)[U]) = τ(Γ[U']) - τ(Γ[C]) - 1`
(`contract_tau`). If `U` does not contain the contracted vertex, the two numbers are equal
(`contract_tau_out`).

Let `τ(Γ[C]) = 0`, and let `τ ≥ 0` for all induced graphs of `Γ` with an edge. Then `Γ(C)` has the
second property too, if the set of the edges of `Γ[C]` is maximal among the sets of the edges of
`Γ[A]` with `τ(Γ[A]) = 0` (`quotient_sparse`). The converse holds if `Γ[C]` has an edge and every
vertex of `C` is an end of an edge of `Γ[C]` (`maximal_of_sparse`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m h t r s : ℕ} {D C : Finset (Fin n)} {G : Graph n m}
  {U : Finset (Fin (Cᶜ.card+1))}

/-- The vertices of the contracted graph `Γ(C)` which lie on the defect: the images of the vertices
in `D`. -/
def outerMarks (D C : Finset (Fin n)) := D.image (collapse C)

/-- The contracted graph has a vertex on the defect if the graph has one. -/
theorem outer_marked (C : Finset (Fin n)) (hd : D.Nonempty) :
    (outerMarks D C).Nonempty := hd.image _

/-- The contracted vertex lies on the defect if and only if `C` contains a vertex on the defect. -/
theorem root_marked : Fin.last _ ∈ outerMarks D C ↔ (C ∩ D).Nonempty := by
  rw [outerMarks,Finset.mem_image]
  simp only [collapse_last]
  exact ⟨fun ⟨v,hd,hc⟩ => ⟨v,Finset.mem_inter.mpr ⟨hc,hd⟩⟩,fun ⟨v,hv⟩ =>
    ⟨v,(Finset.mem_inter.mp hv).2,(Finset.mem_inter.mp hv).1⟩⟩

/-- The contracted vertex can be moved only along the defect if `C` contains a vertex on the defect,
and in all directions if not. -/
theorem width_root : width (outerMarks D C) h t r s (Fin.last _) =
    h+t + if (C ∩ D).Nonempty then 0 else r+s := by
  simp only [width,root_marked]

/-- A vertex outside `C` can be moved in the same directions as before the contraction. -/
theorem width_out (j : Fin Cᶜ.card) :
    width (outerMarks D C) h t r s j.castSucc = width D h t r s (outerVertex C j) := by
  have hh : j.castSucc ∈ outerMarks D C ↔ (outerVertex C j).val ∈ D := by
    rw [outerMarks,Finset.mem_image]
    refine ⟨?_,fun h => ⟨_,h,collapse_outer C j⟩⟩
    rintro ⟨i,hi,he⟩
    rw [← collapse_outer C j,collapse_eq] at he
    rcases he with rfl|h
    · exact hi
    · exact (Finset.mem_compl.mp (outerVertex C j).prop h.2).elim
  simp only [width,hh]

/-- The vertices on the defect in a set `U` of vertices of `Γ(C)`, without the contracted vertex,
are as many as those in the preimage of `U` outside `C`. -/
theorem mark_count :
    ((U ∩ outerMarks D C).erase (Fin.last _)).card =
      ((Graph.expand C U ∩ D) \ C).card := by
  symm
  refine Finset.card_bij (fun v _ => collapse C v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hc⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hu,hd⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_erase.mpr ⟨mt (collapse_last C v).mp hc,
      Finset.mem_inter.mpr ⟨(mem_expand C U v).mp hu,Finset.mem_image_of_mem _ hd⟩⟩
  · intro v hv w _ h
    exact ((collapse_eq C).mp h).resolve_right (fun hx => (Finset.mem_sdiff.mp hv).2 hx.1)
  · intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hu,hd⟩ := Finset.mem_inter.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(mem_expand C U v).mpr hu,hv⟩,
      mt (collapse_last C v).mpr hne⟩,rfl⟩

/-- The number `loss`, by which `τ` differs from its value in the bulk, is additive under the
contraction of `C`. -/
theorem outer_loss :
    loss D (Graph.expand C U) r s = loss (outerMarks D C) U r s +
      if Fin.last _ ∈ U then loss D C r s else 0 := by
  have hm := mark_count (D := D) (C := C) (U := U)
  have ha := Finset.card_sdiff_add_card_inter (Graph.expand C U ∩ D) C
  by_cases hl : Fin.last _ ∈ U
  · have he : Graph.expand C U ∩ D ∩ C = C ∩ D := by
      ext v
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨subset_expand C hl h.1,h.2⟩,h.1⟩⟩
    rw [he,← hm] at ha
    rw [ite_eq_left hl,loss,loss,loss,← add_mul]
    congr 1
    by_cases hd : (C ∩ D).Nonempty
    · have hp := Finset.card_pos.mpr hd
      have hu := Finset.card_erase_add_one (Finset.mem_inter.mpr
        ⟨hl,root_marked.mpr hd⟩ : Fin.last _ ∈ U ∩ outerMarks D C)
      omega
    · have hu : Fin.last _ ∉ U ∩ outerMarks D C := fun h =>
        hd (root_marked.mp (Finset.mem_inter.mp h).2)
      rw [Finset.erase_eq_of_notMem hu,Finset.not_nonempty_iff_eq_empty.mp hd,
        Finset.card_empty] at ha
      rw [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.card_empty]
      omega
  · have he : Disjoint (Graph.expand C U ∩ D) C := by
      refine Finset.disjoint_left.mpr fun v hv h => hl ?_
      have hu := (mem_expand C U v).mp (Finset.mem_inter.mp hv).1
      rwa [(collapse_last C v).mpr h] at hu
    rw [Finset.sdiff_eq_self_of_disjoint he,Finset.erase_eq_of_notMem
      (fun h => hl (Finset.mem_inter.mp h).1)] at hm
    rw [ite_eq_right hl,add_zero,loss,loss,hm]

/-- **The number `τ` after the contraction.** For a set `U` of vertices of `Γ(C)` which contains the
contracted vertex it is `τ(Γ[U']) - τ(Γ[C]) - 1`, where `U'` is the preimage of `U` in `Γ`. -/
theorem contract_tau (hl : Fin.last _ ∈ U) :
    tau (outerMarks D C) (G.contract C) U h t r s =
      tau D G (Graph.expand C U) h t r s - tau D G C h t r s - 1 := by
  rw [tau,tau,tau,tau_contract_of_mem _ _ hl,outer_loss,ite_eq_left hl]
  push_cast
  ring

/-- For a set of vertices of `Γ(C)` which does not contain the contracted vertex, the number `τ` is
that of its preimage in `Γ`. -/
theorem contract_tau_out (hl : Fin.last _ ∉ U) :
    tau (outerMarks D C) (G.contract C) U h t r s = tau D G (Graph.expand C U) h t r s := by
  rw [tau,tau,tau_contract_of_notMem _ _ hl,outer_loss,ite_eq_right hl,add_zero]

/-- **The contracted graph satisfies `τ ≥ 0`** for all induced graphs with an edge, if `Γ` does,
`τ(Γ[C]) = 0`, and the set of edges of `Γ[C]` is maximal. -/
theorem quotient_sparse (hs : Sparse D G h t r s) (ht : tau D G C h t r s = 0)
    (hm : ∀ A, tau D G A h t r s = 0 → G.edgeSet C ⊆ G.edgeSet A →
      G.edgeSet A ⊆ G.edgeSet C) :
    Sparse (outerMarks D C) (G.contract C) h t r s := by
  intro U hu
  rw [← edgeSet_card,contract_edge_card] at hu
  obtain ⟨e,he⟩ := Finset.card_pos.mp hu
  obtain ⟨he,hout⟩ := Finset.mem_sdiff.mp he
  have hpos := hs (Graph.expand C U) (List.length_pos_of_mem (List.mem_toFinset.mp he))
  by_cases hl : Fin.last _ ∈ U
  · rw [contract_tau hl,ht]
    have hn : tau D G (Graph.expand C U) h t r s ≠ 0 := fun hh =>
      hout (hm _ hh (G.edgeSet_mono (subset_expand C hl)) he)
    omega
  · rw [contract_tau_out hl]
    exact hpos

/-- Let `τ(Γ[C]) = 0`, let `Γ[C]` have an edge, and let every vertex of `C` be an end of an edge of
`Γ[C]`. If the contracted graph satisfies `τ ≥ 0` for all induced graphs with an edge, then the set
of the edges of `Γ[C]` is maximal. -/
theorem maximal_of_sparse (he : ends G (G.edgeSet C) = C)
    (hne : (G.edgeSet C).Nonempty) (ht : tau D G C h t r s = 0)
    (hs : Sparse (outerMarks D C) (G.contract C) h t r s)
    (A : Finset (Fin n)) (ha : tau D G A h t r s = 0) (hsub : G.edgeSet C ⊆ G.edgeSet A) :
    G.edgeSet A ⊆ G.edgeSet C := by
  have hca : C ⊆ A := by simpa only [he] using ends_le.mpr hsub
  let U := A.image (collapse C)
  obtain ⟨i,hi⟩ := hne
  have hv := ((G.mem_edgeSet C i).mp hi).1
  have hl : Fin.last _ ∈ U := Finset.mem_image.mpr ⟨_,hca hv,(collapse_last C _).mpr hv⟩
  have hex : Graph.expand C U = A := expand_image C hca
  intro e he
  by_contra hout
  have hu : 0 < ((G.contract C).edgeList U).length := by
    rw [← edgeSet_card,contract_edge_card,hex]
    exact Finset.card_pos.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hout⟩⟩
  have h := hs U hu
  rw [contract_tau hl,hex,ha,ht] at h
  norm_num at h

end HTProof.Graph.Defect
end
