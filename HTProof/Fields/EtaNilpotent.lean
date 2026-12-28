module

public import HTProof.Fields.OddShift
public import HTProof.Fields.EtaSquare

/-!
# Eta squares to zero on the coupling space

Layer D, statement D1 of `SPEC.md`. For every coupling `g` over `R` the coefficient of `θ` in
`η(g + θ η(g))` is zero (`eta_square`). Here `θ` is a new odd parameter with `θ² = 0`, and this
value of eta is taken over `R[θ]`. The proof writes `g` as a finite sum of words and uses the
quadratic identities U7.

That eta is an odd vector field with square zero is stated by Gaiotto–Kulp–Wu, arXiv:2403.13049,
section "Brackets and QFTs", and by Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, appendix
"Maurer–Cartan Equations and Quantum Field Theories".
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul TensorProduct JetWord OddExtension
open scoped Classical

variable {R ι β γ : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)
  (P : Parameters R) (g : G.SpaceAt P (H+T)) (z : G.SpaceAt P (H+T+1))

/-- The right coefficient of θ in eta evaluated at g + θz. -/
def variation : In G.odd H ⊗[ℂ] R :=
  (coeff P.parity).lTensor _ (G.eta hd hG P.extend (G.shiftCoupling P g z)).val

theorem variation_eq [Fintype β] [Fintype γ] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
    (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
    (hc : ∀ i, c i ∈ P.ideal)
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
    (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j)
    (hg : G.present X c = g.val) (hz : G.present Y r = z.val) :
    G.variation hd hG P g z =
      (rightCoeff R).lTensor _ (G.finiteEta hd (includeBase P.parity P.hbar)
        (Sum.elim X Y) (shiftedDegree v u) (G.shiftedCoeff P.parity X c Y r) (P.bound+1)) := by
  have he : G.present (Sum.elim X Y) (G.extendCoeff P c Y r) =
      (G.shiftCoupling P g z).val := by
    rw [present_extend,hg,hz]
    rfl
  rw [variation,G.eta_eq hd hG P.extend _ _ (shiftedDegree v u) _ P.extend.nil
    (G.shift_parity X v Y u hp hq) (G.extendCoeff_mem P c Y r hc)
    (G.extendCoeff_eigen P v c Y u r ht hs) he,coeff,LinearMap.lTensor_comp,
    LinearMap.comp_apply,finiteEta_map,extendCoeff_val G P X]
  rfl

/-- D1 on classes, with no choice of presentation or truncation in the statement. -/
theorem eta_square : G.variation hd hG P g (G.eta hd hG P g) = 0 := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,hg⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  have hz : G.present (G.etaWord X P.bound) (G.etaCoeff P.hbar X v c P.bound) =
      (G.eta hd hG P g).val :=
    (G.present_eta hd P.hbar X v c P.bound).trans
      (G.eta_eq hd hG P g X v c P.nil hp hc ht hg).symm
  rw [G.variation_eq hd hG P g _ X v c _ (G.etaDegree X v P.bound) _ hp
    (G.etaWord_parity X v P.bound hd hp) hc ht
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht) hg hz]
  exact G.etaSquare_zero hd P.hbar P.parity X v c hG P.central P.even hp ht
    (fun i j => P.graded (p := v i) (q := v j) (ht i) (ht j)) P.nil hc

end HTProof.Pairing.Operator.PairingData
end
