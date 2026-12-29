module

public import HTProof.Fields.AdjacentSign
public import HTProof.Fields.AppendJets
public import HTProof.Fields.EtaTarget
public import HTProof.Fields.MarkInput
public import HTProof.Fields.SymbolRule

/-!
# The last input of the bracket

Layer F, statement F2. The other vertices stay fixed. Extend the
last input from a jet word with coefficient to a linear map on
interactions with coefficients, with no prescribed word length.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T n l : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h : R)
  (x : Fin n → JetWord ι H) (t : Fin n → ℕ) (r : Fin n → R)

def lastSymbol (a : Fin l → ι) :
    Jets (Fin l) H →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  let w := appendOwner (JetWord.owner x) l
  (G.gradedBracket (finalWord (degree G.odd ∘ x) (oddPlaces G.odd a).card)
    (finalWord t 0) (finalWord r 1) h (append_mono _ (monotone_owner x) l) hd).comp
    (((inputRelations G.odd w H).mkQ.comp (Finsupp.lsingle (Fin.append (labels x) a))).comp
      (appendPolynomial (tensorJets (jets x)) l))

theorem lastSymbol_apply (a : Fin l → ι) (v : Fin l → MvPolynomial (Fin H) ℂ) :
    G.lastSymbol hd h x t r a (tensorJets v) =
      G.gradedBracket (finalWord (degree G.odd ∘ x) (oddPlaces G.odd a).card)
        (finalWord t 0) (finalWord r 1) h (append_mono _ (monotone_owner x) l) hd
        (inputWord G.odd (appendOwner (JetWord.owner x) l) (Fin.append (labels x) a)
          (tensorJets (Fin.append (jets x) v))) := by
  simp only [lastSymbol,LinearMap.comp_apply,append_tensor]
  rfl

def lastRule : SymbolRule G.odd H (In G.odd H ⊗[ℂ] R) where
  act := G.lastSymbol hd h x t r
  swap := by
    intro k a u i j hij
    have hc : (oddPlaces G.odd (a ∘ Equiv.swap i j)).card = (oddPlaces G.odd a).card := by
      simpa only [Equiv.symm_swap,Finset.card_map] using
        congrArg Finset.card (oddPlaces_move G.odd a (Equiv.swap i j))
    have hs := input_adjacent G.odd (appendOwner (JetWord.owner x) k)
      (Fin.append (labels x) a) (Fin.append (jets x) u) (Fin.natAdd (size x) i)
      (Fin.natAdd (size x) j) (by simp [hij,Nat.add_assoc]) (by simp [appendOwner])
    rw [Fin.append_right,Fin.append_right] at hs
    rw [lastSymbol_apply,lastSymbol_apply,hc,append_swap,append_swap,hs,map_smul]
  total_zero := by
    intro k a p P
    simp only [lastSymbol,LinearMap.comp_apply,append_total (JetWord.owner x)]
    rw [show (inputRelations G.odd (appendOwner (JetWord.owner x) k) H).mkQ
      ((Finsupp.lsingle (Fin.append (labels x) a))
        (atInput (appendOwner (JetWord.owner x) k) (Fin.last n) p *
          appendPolynomial (tensorJets (jets x)) k P)) = 0 from
        inputWord_total _ _ (Submodule.subset_span ⟨_,_,_,rfl⟩),map_zero]

def lastBracket : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  LoopPolynomial.carry (descend (G := G) (G.lastRule hd h x t r))

theorem lastBracket_word (y : JetWord ι H) (b : ℕ) (s : R) :
    G.lastBracket hd h x t r (G.wordClass y ⊗ₜ[ℂ] s) =
      G.wordBracket hd (finalWord x y) (finalWord t b) (finalWord r s) h := by
  rw [lastBracket,LoopPolynomial.carry_tmul,descend_word]
  change times s (G.lastSymbol hd h x t r y.label (tensorJets y.jet)) = _
  have he := reads_unique _ _ _ _ (append_mono _ (monotone_owner x) y.len)
    (append_reads x y) (fun {_} w a u hw =>
      G.gradedBracket (degree G.odd ∘ finalWord x y) (finalWord t b) (finalWord r s) h hw hd
        (inputWord G.odd w a (tensorJets u)))
  rw [lastSymbol_apply,wordBracket,← he,final_comp,gradedBracket,gradedBracket,
    LinearMap.comp_apply,LinearMap.comp_apply,collect_final_any,collect_final_any,
    times_product,mul_one,smul_mul_assoc]
  rfl

theorem lastBracket_present {β : Type} [Fintype β]
    (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) :
    G.lastBracket hd h x t r (G.present X c) =
      ∑ i, G.wordBracket hd (finalWord x (X i)) (finalWord t (v i)) (finalWord r (c i)) h := by
  rw [present,map_sum]
  exact Finset.sum_congr rfl fun i _ => G.lastBracket_word hd h x t r _ _ _

end HTProof.Pairing.Operator.PairingData
end
