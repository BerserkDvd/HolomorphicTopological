module

public import HTProof.Fields.IntrinsicValidInputs
public import HTProof.Fields.IntrinsicCutOutput

/-!
# The contraction of a graph preserves the permitted derivatives

Layer F, for statement D8 of `SPEC.md`, section 7. Let the fields of the defect have only
derivatives along the defect (`valid`), and let them be at vertices on the defect (`Confined`). If
the graph of a matching is contracted to one vertex, the matching gives a polynomial `output` in the
derivatives of the letters which are not paired. In this polynomial the fields of the defect again
have only derivatives along the defect (`output_mem`). The reason is that for a vertex on the defect
the polynomial of the graph contains only the momenta along the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
open scoped Classical
set_option maxHeartbeats 135000
open MvPolynomial Graph Graph.Defect Operator JetWord TensorProduct Koszul VariableSubset
variable {ι κ : Type} {h t r s l k m n : ℕ}
open Transfer
variable (D : Finset (Fin (n+1))) (F : Graph (n+1) m) (E : Finset (Fin m))
  (ρ : Fin k → Fin (n+1)) (a : Fin k → ι ⊕ κ) (hc : 0 < r+s)
  (hd : D.Nonempty) (ha : Confined D ρ a)
include hd ha in
/-- The polynomial of a graph contains only permitted derivatives, after the momentum of each vertex
is replaced by the sum of the derivatives of its letters. -/
theorem symbol_mem (q : List (Fin m × Fin (h+r))) :
    aeval (fun i => jetAt ρ ((Function.Embedding.refl _) i.1) i.2)
      (symbol D F E t hc q) ∈ permitted (valid h r a) := by
  have hs : symbol D F E t hc q ∈ allowedSpan D h r := by
    rw [symbol]
    split
    · split
      · exact Submodule.smul_mem _ _ (Graph.Defect.Intrinsic.marked_allowed _ _ _ _ _ _ _ _)
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  refine map_mem (Allowed D h r) _ _ ?_ hs
  intro i hi
  rw [aeval_X,jetAt]
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · rename_i hj
    refine var_mem _ _ (fun h' => hi ?_)
    change ρ j = i.1 at hj
    exact hj ▸ ha j h'
  · exact Submodule.zero_mem _

include hd ha in
/-- The insertion of the polynomial of a graph for the derivatives in the shifts of its edges
preserves the permitted derivatives. -/
theorem reduce_mem {P : EdgeJets m (Fin k) (h+r)}
    (hp : P ∈ permitted (validEdge m h r a)) :
    reduce D F E (fun i => jetAt ρ ((Function.Embedding.refl _) i.1) i.2) t hc P ∈
      permitted (valid h r a) := by
  unfold permitted at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    rw [reduce_list]
    refine mul_mem _ (Submodule.subset_span ⟨_,?_,rfl⟩) (symbol_mem D F E ρ a hc hd ha _)
    intro i hi
    obtain ⟨⟨e|j,b⟩,hj,he⟩ := List.mem_filterMap.mp hi
    · simp [Marked.freePart] at he
    · simp [Marked.freePart] at he
      subst i
      exact hv _ hj j rfl
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

include hd in
/-- **The result `output` of a matching** contains only permitted derivatives if this holds for the
polynomial `P` in the derivatives of all letters. -/
theorem output_mem (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    {w : Fin l → Fin (n+1)} (p : Matching w) (z : Fin l → ι ⊕ κ)
    (hz : Confined D w z) {P : Jets (Fin l) (h+r)} (hp : P ∈ permitted (valid h r z)) :
    output G A D hc z p P ∈ permitted (valid h r (z ∘ freeLabel p)) := by
  rw [output]
  split
  · refine Submodule.smul_mem _ _ ?_
    exact reduce_mem D (graph p) _ (freeOwner p) _ hc hd (fun i hi => hz _ hi)
      (arrange_mem p z hp)
  · exact Submodule.zero_mem _

end HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
end
