module

public import HTProof.Fields.IntrinsicValidInputs
public import HTProof.Fields.IntrinsicLastMap

/-!
# The value of a sum over matchings at an interaction on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The sum over the matchings at a positive scale is
a function `last` of a polynomial in the derivatives of the letters at the last vertex. It defines
the linear function `defectMap` on the interactions on the defect. If the fields of the defect have
only derivatives along the defect in a polynomial `P`, the value of `last` at `P` is the value of
`defectMap` at the interaction of `P` (`defectMap_valid`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 120000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial
variable (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)
open JetsAllowed VariableSubset
include ht hc hL hn hd

/-- **The value at the interaction of a polynomial** in which the fields of the defect have only
derivatives along the defect. -/
theorem defectMap_valid (hl : 0 < l) {P : Jets (Fin l) (h+r)}
    (hp : P ∈ permitted (valid h r a)) :
    defectMap G A φ ℏ L D x b ht hc hL hn hd (defectClass G A a hl P) =
      last G A φ ℏ L D x b a P := by
  unfold permitted at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    obtain ⟨d,he,hs⟩ := variablesOf_monomial v
    rw [he]
    apply defectMap_monomial
    intro i
    change asJet (project (a i,normalIndex d i)) = (a i,normalIndex d i)
    cases hi : a i with
    | inl => rfl
    | inr j =>
      have hz : normalIndex d i = 0 := by
        funext u
        change d (i,Fin.natAdd h u) = 0
        by_contra hm
        have hv' : (i,Fin.natAdd h u) ∈ v := hs.mem_iff.mp
          (Multiset.mem_toList.mpr ((Finsupp.mem_toMultiset _ _).mpr (Finsupp.mem_support_iff.mpr hm)))
        have hh := hv _ hv' (by simp [hi])
        simp at hh
      rw [hz]
      rfl
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | smul c _ _ h => rw [map_smul,map_smul,map_smul,h]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
