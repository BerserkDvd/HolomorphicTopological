module

public import HTProof.Fields.JetProducts
public import HTProof.Fields.TensorMonomials

/-!
# Jet words span the space of interactions

Layer F, statement F2. Work in the space `In` of the local operators
modulo total derivatives and constants. Every interaction is a finite
complex linear combination of classes of words of positive length with
one jet monomial per letter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open JetWord
open scoped Classical

variable {ι : Type} {H T : ℕ} (odd : ι → Bool)

theorem jetProduct_get (L : List (Jet ι H)) :
    jetProduct odd L =
      orderedProduct (fun i => jet odd (L.get i).1 (L.get i).2) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change jet odd a.1 a.2 * jetProduct odd L = _
    rw [ih,orderedProduct]
    rfl

namespace PairingData

variable (G : PairingData ι H T)

def wordClass (x : JetWord ι H) : In G.odd H :=
  G.realizeClass x.label (jetClass _ _ (tensorJets x.jet))

def fromList (L : List (Jet ι H)) (h : 0 < L.length) : JetWord ι H where
  len := L.length
  pos := h
  label := fun i => (L.get i).1
  jet := separate (Finsupp.equivFunOnFinite.symm (fun ia => (L.get ia.1).2 ia.2))

theorem fromList_class (L : List (Jet ι H)) (h : 0 < L.length) :
    G.wordClass (fromList L h) =
      (totalsOp G.odd H).mkQ (remove G.odd H (jetProduct G.odd L)) := by
  rw [wordClass,realizeClass_apply,jetProduct_get]
  dsimp only [fromList]
  erw [tensor_separate,Letters.realize_monomial,one_smul,Letters.word]
  rfl

theorem wordClass_induction (P : In G.odd H → Prop) (hz : P 0)
    (hw : ∀ y, P (G.wordClass y)) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x)) (x : In G.odd H) : P x := by
  obtain ⟨y,rfl⟩ := (totalsOp G.odd H).mkQ_surjective x
  let F := (totalsOp G.odd H).mkQ.comp (remove G.odd H)
  have hx : P (F y.val) := by
    refine jetProduct_induction G.odd (fun z => P (F z)) ?_ ?_ ?_ y.val
    · intro L
      by_cases hl : 0 < L.length
      · exact (G.fromList_class L hl) ▸ hw (fromList L hl)
      · have he : L = [] := List.length_eq_zero_iff.mp (by omega)
        subst L
        have h : jetProduct G.odd ([] : List (Jet ι H)) = algebraMap ℂ _ 1 :=
          (map_one _).symm
        rw [h,LinearMap.comp_apply,remove_scalar,map_zero]
        exact hz
    · intro a b h₁ h₂
      rw [map_add]
      exact ha _ _ h₁ h₂
    · intro c a h₁
      rw [map_smul]
      exact hs _ _ h₁
  rwa [show F y.val = (totalsOp G.odd H).mkQ y by rw [LinearMap.comp_apply,remove_positive]] at hx

/-- Linear maps on the space of interactions agree if they agree on the classes of the words. -/
theorem wordClass_ext {M : Type} [AddCommGroup M] [Module ℂ M] {f g : In G.odd H →ₗ[ℂ] M}
    (h : ∀ w, f (G.wordClass w) = g (G.wordClass w)) : f = g :=
  LinearMap.ext (G.wordClass_induction (fun x => f x = g x) (by rw [map_zero,map_zero]) h
    (fun x y hx hy => by rw [map_add,map_add,hx,hy]) fun c x hx => by rw [map_smul,map_smul,hx])

end PairingData
end HTProof.Pairing.Operator
end
