module

public import HTProof.Fields.ActiveBlock
public import HTProof.Fields.LastDescent
public import HTProof.Fields.SurvivingEvaluation

/-!
# The Ward identity at positive scale

Layer D, D3, for finite homogeneous presentations and for the sums
without the signs `χ` and `χ'` of `SPEC.md`, section 4.3. Match the terms
of each labelled proper block, then use the diagonal identity. The
normalization of the odd coefficient is displayed separately for
extraction on the right. With the signs see `wickDefect_variation`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul Graph OddExtension Filter Topology
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {n k j H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (h : R) (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  (L : ℝ) (B : Finset (Fin (n+1))) (hG : G.fields.Compatible) (hd : 0 < H+T) (hL : 0 < L)

def fullLast {l : ℕ} (y : Fin (k+1) → JetWord ι H) (c : ℕ → R)
    (w : Fin l → Fin (j+1)) (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    Response σ R :=
  ∑ p : Matching w, G.lastAmplitude φ h L y (c p.val.card)
    (a ∘ freeLabel p) (G.outputPolynomial a p (tensorJets u))

def blockCoeff (m : ℕ) :=
  collect (degree G.odd ∘ x) t r Bᶜ * (h ^ loops B.card m * collect (degree G.odd ∘ x) t r B)

include hG hd in
theorem survivingBlock_full (ho : Bᶜ.card = k+1) (hi : B.card = j+1) :
    G.survivingBlock φ h x t r L B = exteriorCrossing B t (H+T) •
      G.fullLast φ h L (x ∘ Bᶜ.orderEmbOfFin ho) (G.blockCoeff h x t r B)
        (sectionOwner (JetWord.owner x) hi) (labels x ∘ sectionLabel (JetWord.owner x) B)
        (jets x ∘ sectionLabel (JetWord.owner x) B) := by
  rw [survivingBlock,← Equiv.sum_comp (sectionEquiv _ hi),fullLast,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [show sectionEquiv _ hi q = includeMatching q from rfl,blockCoeff]
  have he := G.survivingTerm_include φ h L (labels x) t r q x (jets x) hG hd ho
    (monotone_owner x) (reads_owner x)
  rw [count_owner,← Function.comp_assoc (labels x) (sectionLabel _ B) (freeLabel q)] at he
  exact he

include hd hL in
theorem activeBlock_full (ho : Bᶜ.card = k+1) (hi : B.card = j+1) :
    G.activeBlock φ h x t r L B ho hi = exteriorCrossing B t (H+T) •
      G.fullLast φ h L (x ∘ Bᶜ.orderEmbOfFin ho) (G.blockCoeff h x t r B)
        (JetWord.owner (x ∘ B.orderEmbOfFin hi)) (labels (x ∘ B.orderEmbOfFin hi))
        (jets (x ∘ B.orderEmbOfFin hi)) := by
  have he := G.sum_lastAmplitude φ h L (x ∘ Bᶜ.orderEmbOfFin ho) hd hL
    (x ∘ B.orderEmbOfFin hi) (G.blockCoeff h x t r B)
  simp only [blockCoeff] at he
  simp only [activeBlock,fullLast,blockCoeff,he]

include hG hd hL

theorem survivingBlock_eq (ho : Bᶜ.card = k+1) (hi : B.card = j+1) :
    G.survivingBlock φ h x t r L B = G.activeBlock φ h x t r L B ho hi := by
  rw [G.survivingBlock_full φ h x t r L B hG hd ho hi,
    G.activeBlock_full φ h x t r L B hd hL ho hi]
  exact congrArg (exteriorCrossing B t (H+T) • ·)
    (reads_unique (sectionOwner (JetWord.owner x) hi) _ _ (x ∘ B.orderEmbOfFin hi)
      (section_mono _ hi (monotone_owner x)) (fun i => reads_section hi i (reads_owner x _))
      (fun {_} w a u _ => G.fullLast φ h L (x ∘ Bᶜ.orderEmbOfFin ho)
        (G.blockCoeff h x t r B) w a u))

variable [Fintype β] (P : Parameters R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)

include hp hc ht

theorem ward :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L := by
  refine G.ward_of_matchings φ L P X v c hG hd hp hc ht hL ?_
  intro d _ e C u z ho hi
  exact G.survivingBlock_eq φ P.hbar _ _ _ L C hG hd hL ho hi

theorem ward_right :
    (coeff P.parity).lTensor _ (G.effectiveW φ P.extend.hbar
      (Sum.elim X (G.etaWord X P.bound)) (shiftedDegree v (G.etaDegree X v P.bound))
      (G.extendCoeff P c (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound))
      P.extend.bound L) =
    (-1 : ℂ)^(H+T+1) • G.effectiveDefect φ P.hbar X v c P.bound L := by
  rw [G.ward φ L hG hd hL P X v c hp hc ht,etaVariation,smul_smul,← pow_add,
    ← two_mul,(even_two_mul _).neg_one_pow,one_smul]
  rfl

theorem tendsto_regulatedDefect_eta {N : Type} [AddCommGroup N] [Module ℂ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
    (p : Response σ R →ₗ[ℂ] N) :
    Tendsto (fun ε => p (G.regulatedDefect φ P.hbar X v c P.bound ε L)) (𝓝[>] 0)
      (𝓝 (p (G.etaVariation φ P X v c L))) := by
  rw [← G.ward φ L hG hd hL P X v c hp hc ht]
  exact G.tendsto_regulatedDefect φ P.hbar X v c P.bound p hd hL

end HTProof.Pairing.Operator.PairingData
end
