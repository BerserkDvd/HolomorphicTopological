module

public import HTProof.Universal.DefectCornerSum
public import HTProof.Universal.DefectRimContract
public import HTProof.Universal.DefectRimOperator

/-!
# The contribution of a subgraph on an upper face

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `C` be a proper set of
vertices of the graph of a `Corner`, such that `Γ[C]` is connected, has an edge but not the edge
`ω`, and satisfies `τ(Γ[C]) = 0`. On the face `{t_ω = L}` let the times of the edges of `Γ[C]` tend
to zero, at fixed times of the other edges. Then the sum of the integrals over the lower faces has a
limit (`slices`). This limit is `density`: the polynomial `cutOperator` of `Γ[C]` acts on the
integrand of the contracted graph `Γ(C)` on its face `{t_ω = L}`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) {S : Finset (Fin (d.m+1))}
  (hc : 0 < r+s) (C : Finset (Fin d.n))

/-- The integral over the lower faces at fixed times of the other edges is the corresponding
integral `Rim.fixed` with the time of `ω` replaced by `L`. -/
theorem fixed_eq (i : ↥(Sᶜ)) (hi : i.val = d.ω)
    (τ : ↥(Sᶜ) → ℝ) {a : ℝ} (ha : 0 < a) :
    slicedInner d.faces S a τ = Rim.fixed d.toDiagram d.ω S (update τ i d.L) a := by
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold slicedFace
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro u _
  have he : d.freeze (collisionTimes e a τ u) = collisionTimes e a (update τ i d.L) u := by
    funext j
    by_cases hj : j = d.ω
    · have hn : j ∉ S := by rw [hj,← hi]; exact Finset.mem_compl.mp i.prop
      rw [freeze,hj,update_self,collisionTimes,dite_eq_right (hj ▸ hn)]
      exact (show update τ i d.L ⟨d.ω,Finset.mem_compl.mpr (hj ▸ hn)⟩ = d.L by
        rw [show (⟨d.ω,Finset.mem_compl.mpr (hj ▸ hn)⟩ : ↥(Sᶜ)) = i from Subtype.ext hi.symm,update_self]).symm
    rw [freeze,update_of_ne hj,collisionTimes,collisionTimes]
    split
    · rfl
    · exact (update_of_ne (fun h => hj ((congrArg Subtype.val h).trans hi)) _ _).symm
  dsimp only
  rw [BoxTrace.ray,inner_jacobian e ha,Complex.real_smul,Complex.ofReal_pow,
    faces,comp_apply,collisionTimes_eq,frozen,comp_apply,he]
  rfl

/-- The polynomial `cutOperator` of `Γ[C]` acting on the integrand of the contracted graph on its
face `{t_ω = L}`, integrated over the positions, as a function of the times of the edges outside
`Γ[C]`. It is zero if `ω` is an edge of `Γ[C]`. -/
def density (hc : 0 < r+s) (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) :=
  if hi : d.ω ∈ (d.G.edgeSet C)ᶜ then
    fun τ => Rim.side d.D d.G C d.q d.a d.L (cutOperator d.D d.G C d.q t hc)
      ((d.G.outerEdge C).symm ⟨d.ω,hi⟩) (outerTimes d.G C τ)
  else 0

/-- **The limit at fixed times of the other edges** is `density`. -/
theorem slices (ha : C ∈ d.active) : d.SliceLimit (d.G.edgeSet C) (d.density hc C) := by
  obtain ⟨hb,ho,hne,ht⟩ := d.mem_active.mp ha
  have hn : C.Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩
  intro τ hτ
  let i : ↥(d.G.edgeSet C)ᶜ := ⟨d.ω,Finset.mem_compl.mpr ho⟩
  let j := (d.G.outerEdge C).symm i
  have he : d.G.outerEdge C j = i := (d.G.outerEdge C).apply_symm_apply i
  let v := update τ i d.L
  have hp (l) : 0 < v l := by
    by_cases h : l = i
    · simpa [v,h] using d.pos
    · simpa [v,h] using hτ l
  have hu : outerTimes d.G C v = update (outerTimes d.G C τ) j d.L := by
    funext l
    by_cases h : l = j
    · simp [h,outerTimes,v,he]
    have hh : d.G.outerEdge C l ≠ i := fun he' => h ((d.G.outerEdge C).injective (he'.trans he.symm))
    simp [outerTimes,v,h,hh]
  have hh := Rim.insertion_limit d.toDiagram (d.G.outerEdge C j).val C hc ht hn
    (d.mem_cuts.mp hb).2 v hp
  rw [Rim.positive_insertion d.toDiagram C j ⟨ht,hn⟩ hc hb v hp,he,hu] at hh
  rw [density,dite_eq_left (Finset.mem_compl.mpr ho)]
  exact hh.congr' (eventually_nhdsWithin_of_forall fun _ h => (d.fixed_eq i rfl τ h).symm)

end HTProof.Graph.Defect.Corner
end
