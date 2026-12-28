module

public import HTProof.Fields.EffectiveAction
public import HTProof.Fields.WardIdentity

/-!
# The Ward identity on coupling classes

Layer D, D3. The defect is the common cutoff limit of the
regulated defects. Extracting the odd parameter on the right
introduces the sign of the shifted direction.
The sums here are without the signs `χ` and `χ'` of `SPEC.md`, section
4.3, and eta is taken at the loop parameter `ħ`. With the signs the
statement is `wickDefect_variation`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord OddExtension Filter Topology
open scoped Classical

variable {ι J σ R β γ : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (P : Parameters R) (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible) (hd : 0 < H+T)
  (z : G.SpaceAt P (H+T+1)) (L : ℝ) (hL : 0 < L)

def actionVariation : Response σ R :=
  (-1 : ℂ)^(H+T+1) • (coeff P.parity).lTensor _
    (G.effectiveAction φ P.extend (G.shiftCoupling P g z) hG hd L)

variable [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
  (hx : G.present X c = g.val) {m : ℕ} (hm : P.ideal^m = ⊥)

section

include hL hp hc ht hx

theorem actionVariation_eq [Fintype γ] (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
    (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
    (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j) (hy : G.present Y r = z.val) :
    G.actionVariation φ P g hG hd z L =
      (-1 : ℂ)^(H+T+1) • G.effectiveVariation φ P X v c Y u r L := by
  have he : G.present (Sum.elim X Y) (G.extendCoeff P c Y r) =
      (G.shiftCoupling P g z).val := by
    rw [present_extend,hx,hy]
    rfl
  rw [actionVariation,G.effectiveAction_eq φ P.extend _ hG hd _ (shiftedDegree v u) _
    P.extend.nil (G.shift_parity X v Y u hp hq) (G.extendCoeff_mem P c Y r hc)
    (G.extendCoeff_eigen P v c Y u r ht hs) he hL]
  rfl

include hm in
theorem effectiveDefect_variation :
    G.effectiveDefect φ P.hbar X v c m L =
      G.actionVariation φ P g hG hd (G.eta hd hG P g) L := by
  have he : G.present (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound) =
      (G.eta hd hG P g).val :=
    (G.present_eta hd P.hbar X v c P.bound).trans (G.eta_eq hd hG P g X v c P.nil hp hc ht hx).symm
  rw [G.actionVariation_eq φ P g hG hd _ L hL X v c hp hc ht hx _ (G.etaDegree X v P.bound) _
    (G.etaWord_parity X v P.bound hd hp)
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht) he]
  refine Eq.trans ?_ (G.ward φ L hG hd hL P X v c hp hc ht)
  rw [effectiveDefect,effectiveDefect,G.expansion_independent φ P.hbar X v c hm P.nil hc]

end

include hG hd in
theorem defect_exists :
    ∃ D : ℝ → Response σ R,
      ∀ {β : Type} [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ},
        P.ideal^m = ⊥ →
        (∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T)) →
        (∀ i, c i ∈ P.ideal) → (∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) →
        G.present X c = g.val → ∀ L : ℝ, 0 < L → D L = G.effectiveDefect φ P.hbar X v c m L := by
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  refine ⟨G.effectiveDefect φ P.hbar Y u r P.bound,?_⟩
  intro β _ X v c m hm hp hc ht hx L hL
  rw [G.effectiveDefect_variation φ P g hG hd L hL Y u r hq hr hs he P.nil,
    G.effectiveDefect_variation φ P g hG hd L hL X v c hp hc ht hx hm]

/-- The left side of the master equation at the scales `L > 0`, without the signs `χ'` of Wick's
theorem. The one of `SPEC.md` is `wickDefect`. For `L ≤ 0` the value is not specified. -/
def quantumDefect (hG : G.fields.Compatible) (hd : 0 < H+T) : ℝ → Response σ R :=
  (G.defect_exists φ P g hG hd).choose

include hL

include hp hc ht hx hm in
theorem quantumDefect_eq :
    G.quantumDefect φ P g hG hd L = G.effectiveDefect φ P.hbar X v c m L :=
  (G.defect_exists φ P g hG hd).choose_spec X v c hm hp hc ht hx L hL

theorem ward_class :
    G.quantumDefect φ P g hG hd L = G.actionVariation φ P g hG hd (G.eta hd hG P g) L := by
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  rw [G.quantumDefect_eq φ P g hG hd L hL Y u r hq hr hs he P.nil,
    G.effectiveDefect_variation φ P g hG hd L hL Y u r hq hr hs he P.nil]

include hp hc ht hx hm in
theorem tendsto_quantumDefect {N : Type} [AddCommGroup N] [Module ℂ N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
    (p : Response σ R →ₗ[ℂ] N) :
    Tendsto (fun ε => p (G.regulatedDefect φ P.hbar X v c m ε L)) (𝓝[>] 0)
      (𝓝 (p (G.quantumDefect φ P g hG hd L))) := by
  rw [G.quantumDefect_eq φ P g hG hd L hL X v c hp hc ht hx hm]
  exact G.tendsto_regulatedDefect φ P.hbar X v c m p hd hL

end HTProof.Pairing.Operator.PairingData
end
