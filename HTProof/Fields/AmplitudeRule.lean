module

public import HTProof.Fields.InteractionClass
public import HTProof.Fields.LastDescent

/-!
# A connected amplitude as a linear function of one coupling

Layer D, D2. Keep all inputs except the last fixed. Because of the
rules for adjacent exchanges and total derivatives the amplitude is
a linear function of the interaction which is the last input.
The new coefficient multiplies on the right after its field word
has crossed the earlier parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul Operator JetWord MvPolynomial TensorProduct LoopPolynomial
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {n k l H T : ℕ}

theorem withinSign_mono {w : Fin l → Fin n} (hw : Monotone w)
    {π : Equiv.Perm (Fin l)} (hv : ∀ i, w (π i) = w i) (s : Finset (Fin l)) :
    withinSign s w π = letterSign s π := by
  rw [withinSign_eq,letterSign_eq]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have he (h : i < j ∧ π j < π i) : w i = w j := by
    have h' := hw h.2.le
    rw [hv,hv] at h'
    exact le_antisymm (hw h.1.le) h'
  simp only [and_iff_right_of_imp he]

namespace Operator.PairingData

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R) (L : ℝ)
  (hG : G.fields.Compatible) (hd : 0 < H+T) (hL : 0 < L)

include hG hd in
theorem letterAmplitude_adjacent (b : R) (w : Fin l → Fin (n+1)) (hw : Monotone w)
    (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ)
    (i j : Fin l) (hij : i.val+1 = j.val) (he : w i = w j) :
    G.letterAmplitude φ h L b w (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange G.odd (a i) (a j) • G.letterAmplitude φ h L b w a (tensorJets u) := by
  have hv (p) : w (Equiv.swap i j p) = w p := by
    by_cases hi : p = i
    · simp [hi,he]
    by_cases hj : p = j
    · simp [hj,he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have e : Reindex w w (Equiv.swap i j) := ⟨hv⟩
  rw [← rename_tensorJets,Equiv.symm_swap,letterAmplitude,letterAmplitude,LinearMap.sum_apply,
    LinearMap.sum_apply,← Equiv.sum_comp e.equiv,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hm := G.matchingAmplitude_move φ h a L b hG hd e p (tensorJets u)
  rw [Equiv.symm_swap,withinSign_mono hw hv,adjacentSign _ _ _ _ hij] at hm
  exact hm

theorem times_connectedAmplitude (x : Fin (k+2) → JetWord ι H) (b s : R) :
    times s (G.connectedAmplitude φ h x L b) = G.connectedAmplitude φ h x L (b*s) := by
  rw [connectedAmplitude,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [graphAmplitude]
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,TensorProduct.mk_apply,
      LinearMap.mulLeft_apply,map_smul,times_tmul,mul_assoc]
  · simp

variable (x : Fin (k+1) → JetWord ι H) (t : Fin (k+1) → ℕ) (r : Fin (k+1) → R)

def amplitudeRule (hG : G.fields.Compatible) (hd : 0 < H+T) (hL : 0 < L) :
    SymbolRule G.odd H (Response σ R) where
  act := fun a => G.lastAmplitude φ h L x
    (interchange (∑ i, t i) (oddPlaces G.odd a).card • collect (degree G.odd ∘ x) t r Finset.univ) a
  swap := by
    intro m a u i j hij
    have hc : (oddPlaces G.odd (a ∘ Equiv.swap i j)).card = (oddPlaces G.odd a).card := by
      simpa only [Equiv.symm_swap,Finset.card_map] using
        congrArg Finset.card (oddPlaces_move G.odd a (Equiv.swap i j))
    simp only [lastAmplitude,LinearMap.comp_apply,append_tensor,hc,append_swap]
    have he := G.letterAmplitude_adjacent φ h L hG hd
      (interchange (∑ i, t i) (oddPlaces G.odd a).card • collect (degree G.odd ∘ x) t r Finset.univ)
      _ (append_mono _ (monotone_owner x) m)
      (Fin.append (labels x) a) (Fin.append (jets x) u) (Fin.natAdd (size x) i)
      (Fin.natAdd (size x) j) (by simp [hij,Nat.add_assoc]) (by simp [appendOwner])
    rw [Fin.append_right,Fin.append_right] at he
    exact he
  total_zero := by
    intro m a p P
    rw [lastAmplitude,LinearMap.comp_apply,append_total (JetWord.owner x),
      G.letterAmplitude_total _ _ _ _ _ hd hL]

def amplitudeLast (hG : G.fields.Compatible) (hd : 0 < H+T) (hL : 0 < L) :
    In G.odd H ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  LoopPolynomial.carry (descend (G := G) (G.amplitudeRule φ h L x t r hG hd hL))

def tupleValue (y : Fin (k+2) → JetWord ι H) (v : Fin (k+2) → ℕ) (c : Fin (k+2) → R) :=
  G.connectedAmplitude φ h y L (collect (degree G.odd ∘ y) v c Finset.univ)

include hG hd hL in
theorem amplitudeLast_word (y : JetWord ι H) (v : ℕ) (c : R) :
    G.amplitudeLast φ h L x t r hG hd hL (G.wordClass y ⊗ₜ[ℂ] c) =
      G.tupleValue φ h L (finalWord x y) (finalWord t v) (finalWord r c) := by
  rw [amplitudeLast,LoopPolynomial.carry_tmul,descend_word,tupleValue,final_comp,collect_final_any]
  change times c (G.lastAmplitude φ h L x
    (interchange (∑ i, t i) (degree G.odd y) • collect (degree G.odd ∘ x) t r Finset.univ)
    y.label (tensorJets y.jet)) = _
  rw [G.lastAmplitude_word φ h L _ hG hd,times_connectedAmplitude,smul_mul_assoc]

end Operator.PairingData
end HTProof.Pairing
end
