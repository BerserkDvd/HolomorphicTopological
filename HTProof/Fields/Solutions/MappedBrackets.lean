module

public import HTProof.Fields.ListedMatching
public import HTProof.Fields.MatchingPlaces
public import HTProof.Fields.Solutions.LetterMap

/-!
# Naturality of the eta function under maps of the letters

Layer F, for statement D21 of `SPEC.md`. Let a map of the letters replace the letters `φ^i`
of a theory by multiples of letters of another theory, such that the pairings are preserved
(`LetterMap.Preserves`). Then the eta function of the images of the couplings is the image of the
eta function: for families of words with any coefficients (`LetterMap.finiteEta_family`) and for
small couplings (`LetterMap.eta_space`). The labels of the letters need not be a finite set.

In a sum over matchings the factors of two paired letters give the pairing of the old letters, and
the factors of the remaining letters give the map of the interactions (`matchingTerm_family`). For
this one uses that a product over all letters is the product over the pairs and over the remaining
letters (`prod_letters`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord TensorProduct Koszul Operator.PairingData
open scoped Classical

namespace LetterMap

variable {ν μ R : Type} [Ring R] [Algebra ℂ R] {H T n l : ℕ} {F : PairingData ν H T}
  {F' : PairingData μ H T} {L : LetterMap F.odd F'.odd} (hL : L.Preserves F F')

theorem oddPlaces_label (L : LetterMap F.odd F'.odd) (a : Fin l → ν) :
    oddPlaces F'.odd (L.label ∘ a) = oddPlaces F.odd a :=
  Finset.filter_congr fun i _ => by rw [Function.comp_apply, L.odd_eq]

include hL

/-- **The contribution of a matching** for the new letters, with the factors of all letters in the
coefficient, is the image of the contribution for the old letters. -/
theorem matchingTerm_family {w : Fin l → Fin (n+1)} (a : Fin l → ν)
    (z : Fin l → MvPolynomial (Fin H) ℂ) (h b : R) (p : Matching w) :
    F'.matchingTerm (L.label ∘ a) z h ((∏ i, L.scale (a i)) • b) p =
      (L.onIn (F := F) (F' := F')).rTensor R (F.matchingTerm a z h b p) := by
  rw [F'.matchingTerm_eq, F.matchingTerm_eq, map_smul, LinearMap.rTensor_tmul,
    show a ∘ freeLabel p = fun j => a (freeLabel p j) from rfl, L.onIn_realize, L.oddPlaces_label]
  have h1 : ∏ e ∈ p.val, F.pair (a (ofLex e).1) (a (ofLex e).2) =
      (∏ e ∈ p.val, L.scale (a (ofLex e).1) * L.scale (a (ofLex e).2)) *
        ∏ e ∈ p.val, F'.pair ((L.label ∘ a) (ofLex e).1) ((L.label ∘ a) (ofLex e).2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => (hL _ _).symm
  rw [h1, prod_letters p fun i => L.scale (a i), ← smul_tmul', mul_smul_comm, smul_comm _ _
    (h ^ _ * b), tmul_smul, smul_smul, smul_smul]
  exact congrArg₂ (· • ·) (by ring) rfl

/-- **The bracket of the images of a tuple of words** is the image of the bracket. -/
theorem wordBracket_family (hd : 0 < H+T) (x : Fin (n+1) → JetWord ν H) (t : Fin (n+1) → ℕ)
    (r : Fin (n+1) → R) (h : R) :
    F'.wordBracket hd (L.word ∘ x) t (fun i => L.weight (x i) • r i) h =
      (L.onIn (F := F) (F' := F')).rTensor R (F.wordBracket hd x t r h) := by
  have h1 : JetWord.degree F'.odd ∘ L.word ∘ x = JetWord.degree F.odd ∘ x :=
    funext fun i => L.word_degree (x i)
  have h2 : ∏ i, L.weight (x i) = ∏ j, L.scale (labels x j) :=
    (Wave.prod_places x fun i _ => L.scale i).symm
  rw [Wave.wordBracket_sum, Wave.wordBracket_sum, map_sum, h1, collect_smul, h2]
  exact Finset.sum_congr rfl fun p _ =>
    matchingTerm_family hL (labels x) (jets x) h (collect (degree F.odd ∘ x) t r Finset.univ) p

/-- **The eta function of the images of the words of a family** is the image of the eta function,
for any coefficients. -/
theorem finiteEta_family (hd : 0 < H+T) (h : R) (y : Family ν H R) (N : ℕ) :
    F'.finiteEta hd h (L.family y).word (L.family y).parity (L.family y).coeff N =
      (L.onIn (F := F) (F' := F')).rTensor R (F.finiteEta hd h y.word y.parity y.coeff N) := by
  simp only [PairingData.finiteEta, PairingData.etaOrder, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ =>
    wordBracket_family hL hd (y.word ∘ e) (y.parity ∘ e) (y.coeff ∘ e) h)

/-- **The vector field on the small couplings commutes with maps of the letters** which preserve the
pairings. The loop parameter is `z ħ`. -/
theorem eta_space (hd : 0 < H+T) (hF : F.fields.Compatible) (hF' : F'.fields.Compatible)
    {P : Parameters R} (z : ℂ) (g : F.SpaceAt P (H+T)) :
    (F'.eta hd hF' (P.withLoop z) (L.space g)).val =
      (L.onIn (F := F) (F' := F')).rTensor R (F.eta hd hF (P.withLoop z) g).val := by
  obtain ⟨B⟩ := Defect.presentation_exists F P _ g
  let y := Family.ofPresentation B
  have h1 := L.family_homogeneous (Family.homogeneous_presentation B)
  have h2 := L.family_small (Family.small_presentation B)
  refine (F'.eta_eq hd hF' (P.withLoop z) (L.space g) _ _ _ P.nil (fun k => (h1 k).1) h2
    (fun k => (h1 k).2) ((L.family_value y).trans (congrArg _ B.presents))).trans
      ((finiteEta_family hL hd _ y P.bound).trans (congrArg _ ?_))
  exact (F.eta_eq hd hF (P.withLoop z) g B.word B.parity B.coeff P.nil B.degree_eq B.mem
    B.homogeneous B.presents).symm

end LetterMap

end HTProof.Pairing
end
