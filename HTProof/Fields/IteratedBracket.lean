module

public import HTProof.Fields.BracketOutput

/-!
# The polarized identity by iterating the bracket on words

Layers F and D, statements F1 and D1. Choose the inputs of the
first bracket, compute its output words in their own variables,
and insert each output at the last vertex of the second bracket.
The only sign outside these operations is from the odd parameter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul MvPolynomial
open scoped Classical

variable {n l k H T : ℕ} {ι : Type} (w : Fin l → Fin (n+1))
  (B : Finset (Fin (n+1))) (u : Fin l → MvPolynomial (Fin H) ℂ)

/-- A separate polynomial in the derivatives of each letter. -/
def tensorJets : Jets (Fin l) H :=
  ∏ i, rename (fun j => (i,j)) (u i)

theorem rename_section :
    rename (Prod.map (sectionLabel w B) id) (tensorJets (u ∘ sectionLabel w B)) =
      ∏ i ∈ sectionSet w B, rename (fun j => (i,j)) (u i) := by
  rw [tensorJets,map_prod,← Finset.prod_coe_sort (sectionSet w B)]
  apply Fintype.prod_equiv ((sectionSet w B).orderIsoOfFin rfl).toEquiv
  intro i
  rw [rename_rename]
  rfl

theorem together_tensorJets :
    together w B (tensorJets (u ∘ sectionLabel w B)) (tensorJets (u ∘ sectionLabel w Bᶜ)) =
      tensorJets u := by
  have hc : sectionSet w Bᶜ = (sectionSet w B)ᶜ := by ext; simp [sectionSet]
  rw [together,rename_section,rename_section,hc,mul_comm,Finset.prod_mul_prod_compl,tensorJets]

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (c : ℂ) (hd : 0 < H+T)

variable {B} (hB : B.card = k+1) (P : Jets (Fin (sectionSet w B).card) H)
  (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

/-- Use the output classes from `bracket_output` on the selected
inputs. The complementary inputs have jet polynomial `Q`. -/
def iterateBlock : In G.odd H :=
  ∑ q : Matching (sectionOwner w hB),
    thetaSign (oddPlaces G.odd a) w B •
      G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)
        (Tuple.monotone_sort (nextOwner q)) hd
        (slot q G.odd a Q (G.output (a ∘ sectionLabel w B) c q P))

theorem iterateBlock_eq (hm : Monotone w) :
    G.iterateBlock w a c hd hB P Q = G.blockValue w a (together w B P Q) c B hd := by
  rw [iterateBlock,blockValue,← Equiv.sum_comp (sectionEquiv w hB)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [slot_output G a c q P Q hm]
  dsimp only
  simp only [show sectionEquiv w hB q = includeMatching q from rfl]
  split
  · erw [map_smul,map_smul,smul_comm (thetaSign _ _ _) (c ^ _),mul_smul (thetaSign _ _ _)]
    rfl
  · erw [map_zero,smul_zero]

/-- Sum of the two brackets with an odd parameter at the marked
slot, on labelled input words. Each choice of inputs occurs once. -/
def iteratedSquare : In G.odd H :=
  ∑ C : Finset (Fin (n+1)),
    if h : C.Nonempty then
      G.iterateBlock w a c hd (Nat.sub_add_cancel (Finset.card_pos.mpr h)).symm
        (tensorJets (u ∘ sectionLabel w C)) (tensorJets (u ∘ sectionLabel w Cᶜ))
    else 0

theorem iteratedSquare_eq (hm : Monotone w) :
    G.iteratedSquare w u a c hd = G.insertionSum w a (tensorJets u) c hd := by
  rw [iteratedSquare,insertionSum]
  refine Finset.sum_congr rfl fun C _ => ?_
  split
  · rw [iterateBlock_eq _ _ _ _ _ _ _ _ hm,together_tensorJets]
  · rename_i h
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    exact ite_eq_right (fun hx => by
      obtain ⟨i,_,hi⟩ := hx.2
      exact h ⟨w i,hi⟩)

theorem iteratedSquare_class (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    G.iteratedSquare w u a c hd =
      (totalsOp G.odd H).mkQ (remove G.odd H (polarizedSquare w (oddPlaces G.odd a)
        (G.fields.coeff a) (G.fields.letters a) (tensorJets u) T (algebraMap ℂ _ c))) := by
  rw [iteratedSquare_eq _ _ _ _ _ _ hm, insertionSum_eq _ _ _ _ hG hm]
  exact G.positiveSquare_class w a (tensorJets u) c hd hw

theorem iteratedSquare_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    G.iteratedSquare w u a c hd = 0 := by
  rw [iteratedSquare_eq _ _ _ _ _ _ hm]
  exact G.insertionSum_zero _ _ _ hG hm hd hw

end Operator.PairingData
end HTProof.Pairing
end
