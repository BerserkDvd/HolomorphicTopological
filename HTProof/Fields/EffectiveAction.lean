module

public import HTProof.Fields.EffectiveDescent

/-!
# The effective action on coupling classes

Layer D, D2. Compute the positive-scale functional from any
homogeneous presentation and any valid nilpotence bound. Its
small-scale value is the integral of the coupling.
The sums are without the sign `χ` of `SPEC.md`, section 4.3.
With this sign the action is `wickAction`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Filter Topology
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible) (hd : 0 < H+T)

include hG hd in
theorem action_exists :
    ∃ W : ℝ → Response σ R,
      ∀ {β : Type} [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ},
        P.ideal^m = ⊥ →
        (∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T)) →
        (∀ i, c i ∈ P.ideal) → (∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) →
        G.present X c = g.val → ∀ L : ℝ, 0 < L → W L = G.effectiveW φ P.hbar X v c m L := by
  obtain ⟨γ,_,Y,u,r,hq,_,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  refine ⟨G.effectiveW φ P.hbar Y u r P.bound,?_⟩
  intro β _ X v c m hm hp hc ht hx L hL
  rw [G.effectiveW_congr φ P.hbar L hG hd hL P Y u r X v c hq hp hs ht
    (he.trans hx.symm),effectiveW,effectiveW,G.expansion_independent φ P.hbar X v c P.nil hm hc]

/-- The effective action at the scales `L > 0`, without the signs `χ` of Wick's theorem. The action
of `SPEC.md` is `wickAction`. For `L ≤ 0` the value is not specified. -/
def effectiveAction (hG : G.fields.Compatible) (hd : 0 < H+T) : ℝ → Response σ R :=
  (G.action_exists φ P g hG hd).choose

variable [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ} (hm : P.ideal^m = ⊥)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
  (hx : G.present X c = g.val) {L : ℝ} (hL : 0 < L)

include hm hp hc ht hx hL in
theorem effectiveAction_eq :
    G.effectiveAction φ P g hG hd L = G.effectiveW φ P.hbar X v c m L :=
  (G.action_exists φ P g hG hd).choose_spec X v c hm hp hc ht hx L hL

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

include hm hp hc ht hx hL in
theorem tendsto_action :
    Tendsto (fun ε => p (G.regulatedW φ P.hbar X v c m ε L)) (𝓝[>] 0)
      (𝓝 (p (G.effectiveAction φ P g hG hd L))) := by
  rw [G.effectiveAction_eq φ P g hG hd X v c hm hp hc ht hx hL]
  exact G.tendsto_regulatedW φ P.hbar X v c m p hd hL

theorem action_small :
    Tendsto (fun L => p (G.effectiveAction φ P g hG hd L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) := by
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  have h := G.tendsto_effectiveW φ P.hbar Y u r P.bound p hd
  rw [← G.interaction_present φ Y r,he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [G.effectiveAction_eq φ P g hG hd Y u r P.nil hq hr hs he hL]

theorem action_bound (f : Response σ R →ₗ[ℂ] ℂ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ →
      ‖f (G.effectiveAction φ P g hG hd L) - f ((G.integratedClass φ).rTensor R g.val)‖ ≤
        C * Real.sqrt L := by
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  obtain ⟨C,hC,h⟩ := G.effectiveW_bound φ P.hbar Y u r P.bound hd f hΛ
  rw [← G.interaction_present φ Y r,he] at h
  refine ⟨C,hC,fun L hL hΛ' => ?_⟩
  rw [G.effectiveAction_eq φ P g hG hd Y u r P.nil hq hr hs he hL]
  exact h L hL hΛ'

end HTProof.Pairing.Operator.PairingData
end
