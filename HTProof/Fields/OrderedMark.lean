module

public import HTProof.Fields.OrderedOutput

/-!
# Moving the marked input to any position

Layers F and D, statements F1 and D1. Use the field degrees and
the full coefficient of the marked word, including θ, when
permuting the outer vertices. A term for which the inner output
is zero is omitted.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n k l H T : ℕ} (G : PairingData ι H T)
  {w : Fin l → Fin (n+1)} (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h z : R) (hd : 0 < H+T)
  {B : Finset (Fin (n+1))} {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (P : Jets (Fin (sectionSet w B).card) H) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)
  (π : Equiv.Perm (Fin (k+1))) (σ : Equiv.Perm (Fin (Bᶜ.card+1)))

def outerDegrees (t : Fin (n+1) → ℕ) (B : Finset (Fin (n+1))) :=
  finalWord (t ∘ Bᶜ.orderEmbOfFin rfl) ((∑ i ∈ B, t i)+1)

include hd in
theorem outer_collect (v : R)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hn : G.output (a ∘ sectionLabel w B) 1 q P ≠ 0) :
    let j := Bᶜ.orderEmbOfFin rfl
    collect (count (oddPlaces G.odd (nextLabels q a)) (nextOwner q))
        (outerDegrees t B) (finalWord (r ∘ j) v) Finset.univ =
      collect (finalWord (count (oddPlaces G.odd a) w ∘ j) (H+T+1 + ∑ i ∈ B, t i))
        (finalWord (t ∘ j) 0) (finalWord (r ∘ j) 1) Finset.univ * v := by
  have he : (-1 : ℂ)^remainingDegree q G.odd a =
      (-1 : ℂ)^(H+T+1 + ∑ i ∈ B, t i) := by
    rw [pow_add,← G.selected_parity a t q P hd hp hn,pow_add,mul_assoc,negOne_sq,mul_one]
    rfl
  dsimp only
  rw [next_count,outerDegrees,collect_final_any,collect_final,mul_one,smul_mul_assoc]
  unfold interchange
  rw [parity_mul rfl he]

def orderedMark : In G.odd H ⊗[ℂ] R :=
  let b := nextLabels q a
  let e := nextOwner q
  let f := count (oddPlaces G.odd b) e
  let v := G.orderedCoefficient a t r h z q π
  let c := finalWord (r ∘ Bᶜ.orderEmbOfFin rfl) v
  let U := substituteOutput q (G.orderedPolynomial a q P π) Q
  if G.output (a ∘ sectionLabel w B) 1 q P ≠ 0 then
    (-1 : ℂ)^remainingDegree q G.odd a •
      G.gradedBracket (f ∘ σ.symm) (outerDegrees t B ∘ σ.symm) (c ∘ σ.symm)
        h (Tuple.monotone_sort (σ ∘ e)) hd (G.groupedInput b (σ ∘ e) U)
  else 0

theorem orderedMark_eq (hG : G.fields.Compatible)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x)
    (hz : OddAgainst t r z) (hs : z*z = 0) :
    G.orderedMark a t r h z hd q P Q π σ =
      let f := count (oddPlaces G.odd a) w
      let j := Bᶜ.orderEmbOfFin rfl
      LoopPolynomial.carry
        (G.gradedBracket (finalWord (f ∘ j) (H+T+1 + ∑ v ∈ B, t v))
          (finalWord (t ∘ j) 0) (finalWord (r ∘ j) 1)
          h (Tuple.monotone_sort (nextOwner q)) hd)
        ((slot q G.odd a Q).rTensor R (G.thetaOutput a t r h z q P)) := by
  dsimp only [orderedMark]
  split
  · rename_i hn
    have hc : SuperCommutes (outerDegrees t B)
        (finalWord (r ∘ Bᶜ.orderEmbOfFin rfl) (G.orderedCoefficient a t r h z q π)) :=
      marked_commutes B hB π _ _ (fun _ => (hh _).pow_left _) hr hz hs
    have ht := next_total q a G t P hd hp hn
    rw [G.gradedBracket_permute (w := nextOwner q) σ (nextLabels q a)
        (substituteOutput q (G.orderedPolynomial a q P π) Q) h hd (outerDegrees t B)
        (finalWord (r ∘ Bᶜ.orderEmbOfFin rfl) (G.orderedCoefficient a t r h z q π)) hG ht hc,
      orderedOutput_eq _ _ _ _ _ _ _ _ π hp hr,map_smul,LinearMap.rTensor_tmul,
      map_smul,LoopPolynomial.carry_tmul,slot_apply]
    rw [gradedBracket,LinearMap.comp_apply,outer_collect _ _ _ _ hd q P _ hp hn,
      gradedBracket,LinearMap.comp_apply,times_product]
    rfl
  · rename_i hn
    have he := not_not.mp hn
    simp [thetaOutput,selectedOutput,gradedOutput,loopOutput,he]

end HTProof.Pairing.Operator.PairingData
end
