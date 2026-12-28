module

public import HTProof.Fields.MarkedProduct

/-!
# The marked tensor in any inner order

Layers F and D, statements F1 and D1. A polynomial representative
of the output in the chosen order is used only through its class.
The parameter θ multiplies the output on the left.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n k l H T : ℕ}
  (G : PairingData ι H T) {w : Fin l → Fin (n+1)} (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h z : R)

def outputPolynomial (p : Matching w) (U : Jets (Fin l) H) : Jets (Fin (unused p).card) H :=
  if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
    (diagonal (H+T) (n+1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) • wickJet p T U
  else 0

theorem outputPolynomial_class (p : Matching w) (U : Jets (Fin l) H) :
    jetClass _ _ (G.outputPolynomial a p U) = G.output a 1 p U := by
  unfold outputPolynomial output
  split <;> simp

variable {B : Finset (Fin (n+1))} {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (P : Jets (Fin (sectionSet w B).card) H) (π : Equiv.Perm (Fin (k+1)))

def orderedPolynomial : Jets (Fin (unused q).card) H :=
  G.outputPolynomial (a ∘ sectionLabel w B) (relabel π _ q) P

def orderedCoefficient : R :=
  let f := count (oddPlaces G.odd a) w
  let e := innerOrder B hB π
  markedProduct z (h ^ loops (k+1) q.val.card) (f ∘ e) (t ∘ e) (r ∘ e)

theorem orderedOutput_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) :
    G.thetaOutput a t r h z q P =
      (-1 : ℂ)^remainingDegree q G.odd a •
        (jetClass _ _ (G.orderedPolynomial a q P π) ⊗ₜ[ℂ] G.orderedCoefficient a t r h z q π) := by
  let i := B.orderEmbOfFin hB
  let b := a ∘ sectionLabel w B
  have ht : TotalParity (count (oddPlaces G.odd b) (sectionOwner w hB)) (t ∘ i) (H+T) := by
    rw [show b = a ∘ sectionLabel w B from rfl,section_count]
    exact fun v => hp (i v)
  have hs : SuperCommutes (t ∘ i) (r ∘ i) := fun v u => hr (i v) (i u)
  have he := G.gradedOutput_permute π q P b (t ∘ i) (r ∘ i) h ht hs
  unfold b at he
  rw [section_count] at he
  have hx : G.selectedOutput a t r h q P =
      G.gradedOutput ((count (oddPlaces G.odd a) w ∘ i) ∘ π.symm)
        ((t ∘ i) ∘ π.symm) ((r ∘ i) ∘ π.symm) b h (relabel π _ q) P := he.symm
  have hj : jetClass _ _ (G.orderedPolynomial a q P π) = G.output b 1 (relabel π _ q) P :=
    G.outputPolynomial_class b (relabel π _ q) P
  let e := innerOrder B hB π
  have hu : G.selectedOutput a t r h q P =
      jetClass _ _ (G.orderedPolynomial a q P π) ⊗ₜ[ℂ]
        (h ^ loops (k+1) q.val.card *
          collect (count (oddPlaces G.odd a) w ∘ e) (t ∘ e) (r ∘ e) Finset.univ) := by
    rw [hx,gradedOutput,loopOutput,times_tmul,hj]
    rfl
  rw [thetaOutput,hu,LinearMap.lTensor_tmul,LinearMap.mulLeft_apply]
  rfl

end HTProof.Pairing.Operator.PairingData
end
