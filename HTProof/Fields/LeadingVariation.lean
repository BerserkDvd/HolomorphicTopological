module

public import HTProof.Fields.CouplingWard

/-!
# The first nonzero order of a variation

Layer D, D4. A connected correction has at least one ordinary
vertex in addition to the marked one. If the direction is in the
m-th power of the parameter ideal, only its integral over space can
contribute modulo the next power, at any fixed positive scale.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord OddExtension Koszul TensorProduct
open scoped Classical

variable {ι J σ R β γ : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T k m : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (P : Parameters R) (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible) (hd : 0 < H+T)
  (z : G.SpaceAt P (H+T+1)) (L : ℝ) (hL : 0 < L)

theorem connectedAmplitude_mod (x : Fin (k+2) → JetWord ι H) (b : R) {I : Ideal R}
    (hb : b ∈ I) (p : R →ₗ[ℂ] ℂ) (hp : ∀ y ∈ I, p y = 0) :
    p.lTensor _ (G.connectedAmplitude φ P.hbar x L b) = 0 := by
  rw [connectedAmplitude,LinearMap.sum_apply,map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [graphAmplitude]
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,TensorProduct.mk_apply,
      LinearMap.mulLeft_apply,map_smul,LinearMap.lTensor_tmul,
      hp _ (Ideal.mul_mem_left I _ hb),tmul_zero,smul_zero]
  · rw [LinearMap.zero_apply,map_zero]

theorem lastCoeff_mem (x : Fin (k+1) → JetWord ι H) (t : Fin (k+1) → ℕ) (c : Fin (k+1) → R)
    (y : JetWord ι H) (r : R) (hm : 0 < m) (hc : ∀ i, c i ∈ P.ideal) (hr : r ∈ P.ideal^m) :
    G.lastCoeff x t c y r ∈ P.ideal^(m+1) := by
  have hi : collect (degree G.odd ∘ x) t c Finset.univ ∈ P.ideal :=
    Ideal.pow_le_self (Nat.succ_ne_zero k) (collect_mem _ _ _ hc)
  have hv := Ideal.mul_mem_mul hi hr
  rw [show P.ideal * P.ideal^m = P.ideal^(m+1) by
    rw [Nat.add_comm m,Submodule.pow_add _ hm.ne',Submodule.pow_one]] at hv
  exact ((P.ideal^(m+1)).restrictScalars ℂ).smul_mem _ hv

section

variable [Fintype β] [Fintype γ] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
  (hx : G.present X c = g.val)
  (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
  (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j) (hy : G.present Y r = z.val)

include hp hc ht hx hq hs hy hL in
theorem actionVariation_sum :
    G.actionVariation φ P g hG hd z L = (G.integratedClass φ).rTensor R z.val +
      ∑ k ∈ Finset.range (P.extend.bound-2), (Nat.factorial (k+1) : ℂ)⁻¹ •
        ∑ e : Fin (k+1) → β, ∑ s : γ, G.slotAverage φ P.hbar L (X ∘ e) (Y s)
          (G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y s) (r s)) := by
  rw [G.actionVariation_eq φ P g hG hd z L hL X v c hp hc ht hx Y u r hq hs hy,
    G.effectiveVariation_eq φ P X v c Y u r hq hs L,smul_add,smul_smul,← pow_add,
    ← two_mul,(even_two_mul _).neg_one_pow,one_smul,← G.interaction_present φ Y r,hy,
    Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ =>
    G.markedOrder_slots φ L P X v c Y u r hp ht hq hs k)

end

include hL

theorem actionVariation_zero : G.actionVariation φ P g hG hd 0 L = 0 := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,hx⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  rw [G.actionVariation_sum φ P g hG hd 0 L hL X v c (γ := Empty)
    Empty.elim Empty.elim Empty.elim hp hc ht hx (fun i => i.elim) (fun i => i.elim)
    (by simp [present])]
  simp

theorem quantumDefect_of_eta_zero (hz : G.eta hd hG P g = 0) :
    G.quantumDefect φ P g hG hd L = 0 := by
  rw [G.ward_class φ P g hG hd L hL,hz,G.actionVariation_zero φ P g hG hd L hL]

theorem actionVariation_mod (hm : 0 < m)
    (hz : z.val ∈ couplings P.parity G.odd H (P.ideal^m) (H+T+1))
    (p : R →ₗ[ℂ] ℂ) (hf : ∀ y ∈ P.ideal^(m+1), p y = 0) :
    p.lTensor _ (G.actionVariation φ P g hG hd z L) =
      p.lTensor _ ((G.integratedClass φ).rTensor R z.val) := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,hx⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,hy⟩ :=
    G.coupling_presentation P.parity (P.ideal^m) _ P.invol (map_ideal_power _ P.stable m) hz
  rw [G.actionVariation_sum φ P g hG hd z L hL X v c Y u r hp hc ht hx hq hs hy,
    map_add,map_sum,Finset.sum_eq_zero,add_zero]
  intro k _
  rw [map_smul,map_sum,Finset.sum_eq_zero,smul_zero]
  intro e _
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [G.slotAverage_eq φ P.hbar L _ hG hd]
  exact G.connectedAmplitude_mod φ P L _ _
    (G.lastCoeff_mem P _ _ _ _ _ hm (fun i => hc (e i)) (hr s)) p hf

end HTProof.Pairing.Operator.PairingData
end
