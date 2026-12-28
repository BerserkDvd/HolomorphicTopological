module

public import HTProof.Fields.EtaField

/-!
# Naturality in the parameter algebra

Layer D, statement D1. Map both coupling spaces by scalar extension
and compare the vector fields. The nilpotence bounds can differ.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open TensorProduct
open scoped Classical

variable {ι R S β : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {H T d : ℕ} (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)
  (P : Parameters R) (Q : Parameters S) (φ : R →ₐ[ℂ] S)
  (hi : ∀ x ∈ P.ideal, φ x ∈ Q.ideal)
  (ht : ∀ x, Q.parity (φ x) = φ (P.parity x))

theorem present_map [Fintype β] (X : β → JetWord ι H) (c : β → R) :
    φ.toLinearMap.lTensor _ (G.present X c) = G.present X (φ ∘ c) := by
  simp only [present,map_sum,LinearMap.lTensor_tmul]
  rfl

def mapCoupling (hi : ∀ x ∈ P.ideal, φ x ∈ Q.ideal)
    (ht : ∀ x, Q.parity (φ x) = φ (P.parity x)) (g : G.SpaceAt P d) : G.SpaceAt Q d :=
  ⟨φ.toLinearMap.lTensor _ g.val,by
    obtain ⟨β,_,X,v,c,hp,hc,hv,he⟩ :=
      G.coupling_presentation P.parity P.ideal d P.invol P.stable g.prop
    rw [← he,present_map]
    refine G.presented_mem Q.parity Q.ideal d ⟨β,inferInstance,X,v,φ ∘ c,hp,
      fun i => hi _ (hc i),?_,rfl⟩
    intro i
    rw [Function.comp_apply,ht,hv,map_smul]⟩

theorem eta_natural (hh : φ P.hbar = Q.hbar) (g : G.SpaceAt P (H+T)) :
    G.mapCoupling P Q φ hi ht (G.eta hd hG P g) =
      G.eta hd hG Q (G.mapCoupling P Q φ hi ht g) := by
  obtain ⟨β,_,X,v,c,hp,hc,hv,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  apply Subtype.ext
  change φ.toLinearMap.lTensor _ (G.eta hd hG P g).val = _
  rw [G.eta_eq hd hG P g X v c P.nil hp hc hv he,
    G.finiteEta_natural hd P.hbar X v c φ P.nil Q.nil hc hi,hh]
  symm
  apply G.eta_eq hd hG Q _ X v (φ ∘ c) Q.nil hp (fun i => hi _ (hc i))
  · intro i
    rw [Function.comp_apply,ht,hv,map_smul]
  · rw [← G.present_map,he]
    rfl

end HTProof.Pairing.Operator.PairingData
end
