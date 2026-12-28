module

public import HTProof.Fields.IntrinsicValidInputs
public import HTProof.Fields.IntrinsicCutOutput

/-!
# Contraction preserves the permitted derivatives on intrinsic fields
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
open scoped Classical
set_option maxHeartbeats 135000
open MvPolynomial Graph Graph.Defect Operator JetWord TensorProduct Koszul
variable {ι κ : Type} {h t r s l k m n : ℕ}
open Transfer
variable (D : Finset (Fin (n+1))) (F : Graph (n+1) m) (E : Finset (Fin m))
  (ρ : Fin k → Fin (n+1)) (a : Fin k → ι ⊕ κ) (hc : 0 < r+s)
  (hd : D.Nonempty) (ha : Confined D ρ a)
include hd ha in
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
