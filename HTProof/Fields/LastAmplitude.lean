module

public import HTProof.Fields.ConnectedPermutation
public import HTProof.Fields.MarkedFamily
public import HTProof.Fields.AppendJets

/-!
# A single exterior amplitude per active inner matching

Layer D, for D3. Use permutation symmetry to evaluate the marked
word in the last slot. Its coefficient has exactly the crossing
of the exterior parameters past the inner output. Sum the support
of that output back into its jet polynomial before evaluation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T k j l : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R) (L : ℝ)
  (x : Fin (k+1) → JetWord ι H) (t : Fin (k+1) → ℕ) (a : Fin (k+1) → R)

def lastAmplitude (b : R) (d : Fin l → ι) : Jets (Fin l) H →ₗ[ℂ] Response σ R :=
  (G.letterAmplitude φ h L b (appendOwner (JetWord.owner x) l)
    (Fin.append (labels x) d)).comp (appendPolynomial (tensorJets (jets x)) l)

variable (hG : G.fields.Compatible) (hd : 0 < H+T)

include hG hd in
theorem lastAmplitude_word (b : R) (y : JetWord ι H) :
    G.lastAmplitude φ h L x b y.label (tensorJets y.jet) =
      G.connectedAmplitude φ h (finalWord x y) L b := by
  rw [lastAmplitude,LinearMap.comp_apply,append_tensor]
  exact G.letterAmplitude_words φ h L b _ hG hd _ _ _ (append_reads x y)

variable (y : Fin (j+1) → JetWord ι H) (u : Fin (j+1) → ℕ) (r : Fin (j+1) → R)

def markedMatching (p : G.activeMatches y) : Response σ R :=
  interchange (∑ i, t i) (H+T+1 + ∑ i, u i) •
    G.lastAmplitude φ h L x (collect (degree G.odd ∘ x) t a Finset.univ *
      G.matchWeight y u r h p.val) (labels y ∘ freeLabel p.val) (G.activePolynomial y p)

include hG hd in
theorem lastAmplitude_single (b : R) (d : Fin l → ι) (hl : 0 < l) (m : Fin l × Fin H →₀ ℕ) :
    G.connectedAmplitude φ h (finalWord x ⟨l,hl,d,separate m⟩) L b =
      G.lastAmplitude φ h L x b d (tensorJets (separate m)) :=
  (G.lastAmplitude_word φ h L x hG hd b ⟨l,hl,d,separate m⟩).symm

include hG hd in
theorem lastAmplitude_match (b : R) (p : G.activeMatches y) (m : (G.activePolynomial y p).support) :
    G.connectedAmplitude φ h (finalWord x (G.matchWord y ⟨p,m⟩)) L b =
      G.lastAmplitude φ h L x b (labels y ∘ freeLabel p.val) (tensorJets (separate m.val)) := by
  exact G.lastAmplitude_single φ h L x hG hd b (labels y ∘ freeLabel p.val) (G.active_pos y p)
    m.val

include hG hd in
theorem markedMatching_sum (hp : TotalParity (degree G.odd ∘ y) u (H+T)) (p : G.activeMatches y) :
    ∑ m : (G.activePolynomial y p).support,
      G.slotAverage φ h L x (G.matchWord y ⟨p,m⟩)
        (G.lastCoeff x t a (G.matchWord y ⟨p,m⟩) (G.matchCoeff y u r h ⟨p,m⟩)) =
      G.markedMatching φ h L x t a y u r p := by
  rw [markedMatching,← separate_linear,Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : (-1 : ℂ)^degree G.odd (G.matchWord y ⟨p,m⟩) = (-1 : ℂ)^(H+T+1 + ∑ i, u i) := by
    rw [pow_add,← G.match_parity y u hd hp ⟨p,m⟩,pow_add,mul_assoc,negOne_sq,mul_one]
  have hi := parity_mul (x := ∑ i, t i) rfl he
  rw [G.slotAverage_eq φ h L _ hG hd,lastCoeff,
    show interchange (∑ i, t i) (degree G.odd (G.matchWord y ⟨p,m⟩)) =
      interchange (∑ i, t i) (H+T+1 + ∑ i, u i) from hi,
    matchCoeff,mul_smul_comm,map_smul,map_smul,
    G.lastAmplitude_match φ h L x hG hd y _ p m]

include hG hd in
theorem markedFamily_matchings (P : Parameters R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (e : Fin (k+1) → β) (g : Fin (j+2) → β) :
    G.markedFamily φ P X v c L (k+1) (j+2) e g =
      ∑ p, G.markedMatching φ P.hbar L (X ∘ e) (v ∘ e) (c ∘ e) (X ∘ g) (v ∘ g) (c ∘ g) p := by
  rw [markedFamily,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun p _ =>
    G.markedMatching_sum φ P.hbar L _ _ _ hG hd _ _ _ (fun i => hp (g i)) p

end HTProof.Pairing.Operator.PairingData
end
