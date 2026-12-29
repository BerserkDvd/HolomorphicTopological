module

public import HTProof.Fields.IntrinsicMixedOutput
public import HTProof.Fields.IntrinsicPlaneNormals
public import HTProof.Fields.IntrinsicPurePhase
public import HTProof.Universal.IntrinsicInteriorSupport

/-!
# The result of a matching with all vertices on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. If the graph of a matching is contracted to one
vertex, the matching gives a polynomial in the derivatives of the letters which are not paired
(`Volume.output`). Let all vertices be on the defect. Then this polynomial is that of the same
matching in the theory on the defect (`outputPolynomial`), times the normal derivatives of the
remaining letters (`plane_output`). In particular both are zero if the graph is not Laman for the
dimension of the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 175000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
open Graph.Defect.Intrinsic (extendIndex planePoly purePoly)
variable {n m k l h t r s : ℕ} {ι κ : Type}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  {w : Fin l → Fin (n+1)} (a : Fin l → Label ι κ r) (p : Matching w)

/-- **The result of a matching with all vertices on the defect** is that of the theory on the
defect, times the normal derivatives of the remaining letters. -/
theorem plane_output (hc : 0 < r+s) (ht : 0 < h+t) (P : Jets (Fin l) h) :
    Volume.output G A Finset.univ hc (Prod.fst ∘ asJet ∘ a) p (liftJets h (asJet ∘ a) P) =
      liftJets h (asJet ∘ (a ∘ freeLabel p)) ((theory G.odd A r).outputPolynomial a p P) := by
  rw [Volume.output,PairingData.outputPolynomial]
  by_cases hw : wickFactor (oddPlaces (theory G.odd A r).odd a)
      ((theory G.odd A r).fields.coeff a) p = 0
  · by_cases he : colors Finset.univ w (Prod.fst ∘ asJet ∘ a) p = Finset.univ
    · simp [plane_wick G A a p he,hw]
    · simp [unsupported_insert _ _ _ hc he,hw]
  rw [plane_wick G A a p (plane_colors G A a p hw),plane_colors G A a p hw]
  by_cases hs : p.val.Nonempty ∧ (unused p).Nonempty
  · by_cases hl : (graph p).Laman h t
    · have hg := hl.connected ht (Finset.card_pos.mpr hs.1)
      have he : Graph.Defect.Intrinsic.tau Finset.univ (graph p) Finset.univ Finset.univ h t r s = 0 := by
        rw [Graph.Defect.Intrinsic.intrinsic_tau _ _ (by simp)]
        exact hl.1
      rw [ite_eq_left ⟨hs.1,hg,hs.2⟩,ite_eq_left ⟨hs.1,hl,hs.2⟩]
      dsimp only
      rw [faceScalar,ite_eq_left he,intrinsic_sign (by decide),one_mul,
        arrange_lift G A a p hw,insert_free,plane_insert _ _ hc _ hg hl (Finset.card_pos.mpr hs.1),
        mul_smul_comm,smul_comm _ (Pairing.diagonal _ _),smul_smul,map_smul,
        liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_comm (tensorJets _)]
      rfl
    · simp only [hl,false_and,and_false,↓reduceIte,map_zero]
      split
      · rename_i hh
        rw [arrange_lift G A a p hw,insert_free,plane_insert_zero _ _ hc _ hh.2.1 hl,
          mul_zero,smul_zero]
      · rfl
  · rw [ite_eq_right (fun h => hs ⟨h.1,h.2.2⟩),ite_eq_right (fun h => hs ⟨h.1,h.2.2⟩),map_zero]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
