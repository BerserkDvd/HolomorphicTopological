module

public import HTProof.Fields.EffectiveVariation
public import HTProof.Fields.QuadraticDefect

/-!
# Ward variation along eta

Layer D, statement D3 on finite presentations. In all orders the
defect and the variation have the same small-scale limit. If
the cube of the ideal is zero they agree at every positive scale.
The right coefficient has the sign (-1)^(H+T+1) from moving θ
through the direction of the shift, as in thetaOutput_eq.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord TensorProduct OddExtension Filter Topology
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)

def etaVariation (L : ℝ) : Response σ R :=
  (-1 : ℂ)^(H+T+1) • G.effectiveVariation φ P X v c (G.etaWord X P.bound)
    (G.etaDegree X v P.bound) (G.etaCoeff P.hbar X v c P.bound) L

variable (hd : 0 < H+T)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)

include hp hc ht in
theorem present_eta_extension (hG : G.fields.Compatible) (g : G.SpaceAt P (H+T))
    (hg : G.present X c = g.val) :
    G.present (Sum.elim X (G.etaWord X P.bound))
      (G.extendCoeff P c (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound)) =
    (G.shiftCoupling P g (G.eta hd hG P g)).val := by
  rw [present_extend,G.present_eta hd,← G.eta_eq hd hG P g X v c P.nil hp hc ht hg,hg]
  rfl

include hd hp ht

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

theorem tendsto_etaVariation :
    Tendsto (fun L => p (G.etaVariation φ P X v c L)) (𝓝[>] 0)
      (𝓝 (p (G.interaction φ (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound)))) := by
  let A : Response σ (Ext P.parity) →ₗ[ℂ] Response σ R :=
    (-1 : ℂ)^(H+T+1) • (coeff P.parity).lTensor _
  have h := G.tendsto_effectiveW φ P.extend.hbar (Sum.elim X (G.etaWord X P.bound))
    (shiftedDegree v (G.etaDegree X v P.bound))
    (G.extendCoeff P c (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound))
    P.extend.bound (p.comp A) hd
  simp only [LinearMap.comp_apply,A,LinearMap.smul_apply] at h
  rw [G.interaction_shift φ P X c _ (G.etaDegree X v P.bound) _
    (G.etaWord_parity X v P.bound hd hp)
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht),
    smul_smul,← pow_add, ← two_mul,(even_two_mul _).neg_one_pow,one_smul] at h
  exact h

theorem tendsto_ward_difference :
    Tendsto (fun L => p (G.effectiveDefect φ P.hbar X v c P.bound L -
      G.etaVariation φ P X v c L)) (𝓝[>] 0) (𝓝 0) := by
  simp only [map_sub]
  simpa only [sub_self] using
    (G.tendsto_defect_eta φ P.hbar X v c P.bound hd p).sub
      (G.tendsto_etaVariation φ P X v c hd hp ht p)

include hc

theorem ward_cube_right (h3 : P.ideal^3 = ⊥) (L : ℝ) :
    (coeff P.parity).lTensor _ (G.effectiveW φ P.extend.hbar
      (Sum.elim X (G.etaWord X P.bound)) (shiftedDegree v (G.etaDegree X v P.bound))
      (G.extendCoeff P c (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound))
      P.extend.bound L) =
    (-1 : ℂ)^(H+T+1) • G.effectiveDefect φ P.hbar X v c P.bound L := by
  rw [G.effectiveDefect_cube φ P.hbar X v c L hd P.nil hc h3]
  exact G.effectiveVariation_cube φ P X v c _ (G.etaDegree X v P.bound) _
    (G.etaWord_parity X v P.bound hd hp)
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht) hc
    (G.etaCoeff_mem P.hbar X v c P.bound hc) h3 L

theorem ward_cube (h3 : P.ideal^3 = ⊥) (L : ℝ) :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L := by
  rw [etaVariation,effectiveVariation,G.ward_cube_right φ P X v c hd hp hc ht h3 L,
    smul_smul,← pow_add, ← two_mul,(even_two_mul _).neg_one_pow,one_smul]

theorem tendsto_regulatedDefect_cube (h3 : P.ideal^3 = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (G.regulatedDefect φ P.hbar X v c P.bound ε L)) (𝓝[>] 0)
      (𝓝 (p (G.etaVariation φ P X v c L))) := by
  rw [← G.ward_cube φ P X v c hd hp hc ht h3 L]
  exact G.tendsto_regulatedDefect φ P.hbar X v c P.bound p hd hL

end HTProof.Pairing.Operator.PairingData
end
