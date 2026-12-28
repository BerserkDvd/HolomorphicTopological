module

public import HTProof.Universal.DefectCornerSlice

/-!
# Pairing a cut with all exterior marks

Section 7, U7. The edge enumeration of the quotient identifies its clock
cube with the exterior cube. The unused interval cancels on both sides.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} {L : ℝ}

theorem index_cube {p : ℕ} {I : Type} [Fintype I] (σ : Fin p ≃ I)
    (L : ℝ) (g : (Fin p → ℝ) → ℂ) :
    IntegrableOn g (cube p L) →
      IntegrableOn (fun u => g (u ∘ σ)) (BoxTrace.cube I L) ∧
      (∫ u in BoxTrace.cube I L, g (u ∘ σ)) = ∫ t' in cube p L, g t' := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  have hφ (u : I → ℝ) : φ u = u ∘ σ := by
    funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin p => ℝ) σ.symm u (σ j)
    rw [σ.symm_apply_apply] at h
    exact h
  let B := region (fun _ : Fin p => (0 : ℝ)) (fun _ => L)
  have he : φ ⁻¹' B = region (fun _ => (0 : ℝ)) (fun _ => L) := by
    ext u
    simp only [Set.mem_preimage,hφ,B,region,Set.mem_pi,Set.mem_univ,true_implies,Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => u i ∈ Set.Ioc 0 L)).symm
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  have h := hm.setIntegral_preimage_emb φ.measurableEmbedding g B
  rw [he] at h
  intro hi
  have hj := (hm.integrableOn_comp_preimage φ.measurableEmbedding (s := B) (f := g)).mpr hi
  rw [he] at hj
  exact ⟨by simpa only [Function.comp_def,hφ,B] using! hj,
    by simpa only [Function.comp_def,hφ,B] using! h⟩


namespace Corner
variable (d : Corner h t r s) (hc : 0 < r+s) {C : Finset (Fin d.n)}

theorem clock (ha : C ∈ d.active) (j : Fin (d.G.edgeSet C)ᶜ.card)
    (he : (d.G.outerEdge C j).val = d.ω) :
    IntegrableOn (d.density hc C) (BoxTrace.cube _ d.L) ∧
    (∫ τ in BoxTrace.cube _ d.L, d.density hc C τ) =
      ∫ τ in cube (d.G.edgeSet C)ᶜ.card d.L,
        Rim.side d.D d.G C d.q d.a d.L (cutOperator d.D d.G C d.q t hc) j τ := by
  obtain ⟨_,ho,hne,_⟩ := d.mem_active.mp ha
  have hn : C.Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩
  have hh : (d.G.outerEdge C).symm ⟨d.ω,Finset.mem_compl.mpr ho⟩ = j :=
    (d.G.outerEdge C).symm_apply_eq.mpr (Subtype.ext he.symm)
  rw [density,dite_eq_left (Finset.mem_compl.mpr ho),hh]
  exact index_cube (d.G.outerEdge C).toEquiv d.L _
    ((Rim.side_integral d.D d.G C d.q d.a d.connected d.marked hc hn d.test d.pos _).1 j)

theorem boundary_density :
    d.boundary = ∑ C ∈ d.active, ∫ τ in BoxTrace.cube _ d.L, d.density hc C τ := by
  refine d.boundary_eq hc (d.density hc) ?_ (d.slices hc)
  intro C ha
  let i : ↥(d.G.edgeSet C)ᶜ := ⟨d.ω,Finset.mem_compl.mpr (d.mem_active.mp ha).2.1⟩
  exact (d.clock hc ha ((d.G.outerEdge C).symm i)
    (congrArg Subtype.val ((d.G.outerEdge C).apply_symm_apply i))).1

end Corner

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s)

def innerCuts := d.cuts.filter fun C =>
  (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0

def paired (hc : 0 < r+s) (C : Finset (Fin d.n)) (L : ℝ) :=
  (-1 : ℂ)^Rim.degree d.D C h t r s * Rim.contracted d.D d.G C d.q d.a L
    (cutOperator d.D d.G C d.q t hc)

theorem pair_sum (hL : 0 < L) (C : Finset (Fin d.n)) (ha : C ∈ d.innerCuts) :
    (∑ i ∈ (d.G.edgeSet C)ᶜ,
       ∫ τ in BoxTrace.cube _ L, (d.markTime hL i).density hc C τ) =
      -(L : ℂ) * d.paired hc C L := by
  obtain ⟨hb,he,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨e,he'⟩ := he
  have hn : C.Nonempty := ⟨_,((d.G.mem_edgeSet C e).mp he').1⟩
  refine Eq.trans ?_ (Rim.side_integral d.D d.G C d.q d.a d.connected d.marked hc hn
    d.test hL (cutOperator d.D d.G C d.q t hc)).2
  symm
  refine Finset.sum_bij (fun j _ => (d.G.outerEdge C j).val)
    (fun j _ => (d.G.outerEdge C j).prop) (fun _ _ _ _ h =>
      (d.G.outerEdge C).injective (Subtype.ext h)) ?_ ?_
  · intro i hi
    obtain ⟨j,hj⟩ := (d.G.outerEdge C).surjective ⟨i,hi⟩
    exact ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩
  · intro j _
    let k := d.markTime hL (d.G.outerEdge C j).val
    have hk : C ∈ k.active := k.mem_active.mpr
      ⟨hb,Finset.mem_compl.mp (d.G.outerEdge C j).prop,⟨e,he'⟩,ht⟩
    exact (k.clock hc hk j rfl).2.symm

end Diagram

end HTProof.Graph.Defect
end
