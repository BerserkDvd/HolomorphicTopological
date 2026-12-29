module

public import HTProof.Fields.PresentedCoupling

/-!
# The vector field and changes of the parameters

Layer D, for statement D1 of `SPEC.md`, section 5. Let `φ` be a homomorphism from an algebra of
parameters `P` to another one `Q`, which is compatible with the ideals, the parities and the loop
parameters. It maps couplings over `P` to couplings over `Q` (`mapCoupling` in
`PresentedCoupling.lean`), and `η(φ g) = φ η(g)` (`eta_natural`). The two ideals can have different
powers which are zero.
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

/-- **The vector field commutes with changes of the parameters.** -/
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
