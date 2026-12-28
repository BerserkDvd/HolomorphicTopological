module

public import HTProof.Fields.IntrinsicVolumePhase
public import HTProof.Fields.DefectJoined

/-!
# Factorization with compatible graph orientations

Section 7, F1 and D3. At each tight cut the internal collision
carries the face orientation and the quotient graph carries the
volume orientation. Only the coefficient Koszul signs remain.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator Graph.Defect.Intrinsic
open scoped Classical
variable {ι κ : Type} {n m h t r s l : ℕ}
  (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (F : Finset (Fin m))

variable {w : Fin l → Fin (n+1)} (x : Inside w C) (y : Next C x.val)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (a : Fin l → ι ⊕ κ)
  (u : Fin (n+1) → ℕ) {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

theorem oriented_factor (hw : Monotone w)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (profile D h t r s))
    (hr : SuperCommutes u c) (hd : 0 < h+t)
    (ht : Graph.Defect.Intrinsic.tau D (graph (joined C x y))
      (colors D w a (joined C x y)) C h t r s = 0) :
    let p := joined C x y
    let K := graph p
    let E := colors D w a p
    let σ := oddPlaces (Sum.elim G.odd A.odd) a
    let η := pair G A D w a
    (sign D E 1 h t r s * insertionOrientation D K E C h t r s * wickFactor σ η p) •
        collect (count σ w) u c Finset.univ =
      (sign (Graph.Defect.innerMarks D C) (innerSpecies K E C) 1 h t r s *
        sign (Graph.Defect.outerMarks D C) (outerSpecies K E C) 0 h t r s *
          (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
            exteriorCrossing C u (rootDegree D C h t r s))) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  dsimp only
  rw [oriented_geometric _ _ _ _ ht,mul_assoc _ (geometricSign _ _ _ _ _ _ _ _),mul_smul,
    factor D C x y _ _ u c _ hw hp hr (rank_degree G A D a _ hd) ht,smul_smul]

theorem oriented_loops (ℏ : R) (hw : Monotone w)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (profile D h t r s))
    (hr : SuperCommutes u c) (hd : 0 < h+t)
    (ht : Graph.Defect.Intrinsic.tau D (graph (joined C x y))
      (colors D w a (joined C x y)) C h t r s = 0)
    (hh : ∀ z, Commute ℏ z) (hx : firstActive C x) (hy : (graph y).Connected) :
    let p := joined C x y
    let K := graph p
    let E := colors D w a p
    let σ := oddPlaces (Sum.elim G.odd A.odd) a
    let η := pair G A D w a
    (sign D E 1 h t r s * insertionOrientation D K E C h t r s * wickFactor σ η p) •
        (ℏ ^ loops (n+1) p.val.card * collect (count σ w) u c Finset.univ) =
      (sign (Graph.Defect.innerMarks D C) (innerSpecies K E C) 1 h t r s *
        sign (Graph.Defect.outerMarks D C) (outerSpecies K E C) 0 h t r s *
          (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
            exteriorCrossing C u (rootDegree D C h t r s))) •
        (ℏ ^ loops (Cᶜ.card+1) y.val.card *
          (collect (count σ w) u c Cᶜ * (ℏ ^ loops C.card x.val.val.card * collect (count σ w) u c C))) := by
  dsimp only
  rw [← mul_smul_comm,oriented_factor D C x y G A a u c hw hp hr hd ht,
    active_loops C x y hx hy,pow_add]
  have hc := (hh (ℏ ^ loops (Cᶜ.card+1) y.val.card)).pow_left (loops C.card x.val.val.card)
  have hu := (hh (collect (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u c Cᶜ)).pow_left
    (loops C.card x.val.val.card)
  rw [mul_smul_comm,hc.eq]
  congr 1
  rw [mul_assoc,← mul_assoc (ℏ ^ loops C.card x.val.val.card),hu.eq,mul_assoc]

end HTProof.Pairing.Defect.Intrinsic
end
