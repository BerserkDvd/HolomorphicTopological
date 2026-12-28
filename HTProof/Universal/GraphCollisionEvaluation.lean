module

public import HTProof.Universal.GraphCollisionMoments

/-!
# Evaluation of the inner symbol by the quotient graph

Layer U, statement U8(d). With an inner slot set fixed, the sum over
the remaining slots and odd test coefficients is a linear functional
on the polynomial in position and exterior shift variables. Evaluate
it on words and then use the monomial basis.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory MvPolynomial

variable {n m s a b H T k : ℕ}

theorem restore_left (π : Equiv.Perm (Fin (n + 1))) (l : List (Split.Letters n b H)) :
    (l.map (Split.restore π)).filterMap Sum.getLeft? =
      restorePositions π (l.filterMap Sum.getLeft?) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold restorePositions at *
    cases i <;> simp only [List.map_cons, List.filterMap_cons, Sum.getLeft?,
      Split.restore, Sum.map_inl, Sum.map_inr, id] at * <;> rw [ih]
    rfl

theorem restore_right (π : Equiv.Perm (Fin (n + 1))) (l : List (Split.Letters n b H)) :
    (l.map (Split.restore π)).filterMap Sum.getRight? = l.filterMap Sum.getRight? := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp only [List.map_cons, List.filterMap_cons, Sum.getRight?,
      Split.restore, Sum.map_inl, Sum.map_inr, id] at * <;> rw [ih]

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

noncomputable def exteriorJet
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (w : List (Fin (G.edgeSet C)ᶜ.card × Fin H)) (e : Fin (a + 1))
    (A : Finset (Slot (a + 1) H T)) (t : Fin (G.edgeSet C)ᶜ.card → ℝ) :
    Module.Dual ℂ (MvPolynomial (Split.Letters n (G.edgeSet C)ᶜ.card H) ℂ) :=
  let S := G.collisionSplit C hc he
  let g := permForm (vertexOrder C hc) f
  ∑ E : Finset (Slot (G.edgeSet C)ᶜ.card H T), slotWeight E t •
    ∑ I, let D := (S.slotPair H T).symm (A,E)
         G.markedSlot C hc he e D I •
          ((S.mixedJet (realPart D) t (Form.coeff I g)).comp
            (LinearMap.mulLeft ℂ (Split.negShifts n (slotWord E w.get))))

theorem exteriorJet_apply
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (w : List (Fin (G.edgeSet C)ᶜ.card × Fin H)) (e : Fin (a + 1))
    (A : Finset (Slot (a + 1) H T)) (t : Fin (G.edgeSet C)ᶜ.card → ℝ)
    (P : MvPolynomial (Split.Letters n (G.edgeSet C)ᶜ.card H) ℂ) :
    let S := G.collisionSplit C hc he
    let g := permForm (vertexOrder C hc) f
    G.exteriorJet C hc he f w e A t P =
      ∑ E : Finset (Slot (G.edgeSet C)ᶜ.card H T), slotWeight E t *
        ∑ I, let D := (S.slotPair H T).symm (A,E)
             G.markedSlot C hc he e D I *
              S.mixedJet (realPart D) t (Form.coeff I g)
                (Split.negShifts n (slotWord E w.get) * P) := by
  simp only [exteriorJet, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]

theorem exteriorJet_word (hg : G.Connected) (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hf : IsTestData f) (hr : rootTest C (C.max' hC) f = f)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (A : Finset (Slot (a + 1) H T))
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) (hτ : ∀ i, 0 < τ i)
    (l : List (Split.Letters n (G.edgeSet C)ᶜ.card H)) :
    let S := G.collisionSplit C hc he
    let w := G.outerWord C q
    (-1 : ℂ) ^ w.length *
      G.exteriorJet C hc he f w e A (fun i => τ (G.outerEdge C i)) (variablesOf l) =
      G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val * S.inner.planeSlot e A *
        G.quotientDual C f q τ (rename (Split.restore (vertexOrder C hc)) (variablesOf l)) := by
  intro S w
  let π := vertexOrder C hc
  let t := fun i => τ (G.outerEdge C i)
  have ht (i) : 0 < t i := hτ _
  obtain ⟨v,hv⟩ := (hf.permForm π).exists_enveloped
  rw [rename_variablesOf, G.quotientDual_variablesOf C hf, quotientWord, restore_left,
    restore_right, testMoment_slots _ (G.connected_contract C hg hC) ht (hf.partialJet _ _),
    exteriorJet_apply]
  simp only [List.length_append, pow_add]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  let D := (S.slotPair H T).symm (A,E)
  have hin : S.inR D = A := S.inR_pair A E
  have hout : S.outR D = E := S.outR_pair A E
  have hR : S.outR (realPart D) = realPart E := by rw [S.outR_realPart, hout]
  have hm := G.markedSlot_moment C hc he hg hl hd hC hf hr e D (l.filterMap Sum.getLeft?)
    (slotWord E (w ++ l.filterMap Sum.getRight?).get) ht
  dsimp only at hm
  rw [hin, hout] at hm
  let z := (-1 : ℂ) ^ (l.filterMap Sum.getRight?).length
  have heval :
      (∑ I, G.markedSlot C hc he e D I * S.mixedJet (realPart D) t
        (Form.coeff I (permForm π f)) (Split.negShifts n (slotWord E w.get) * variablesOf l)) =
      z * (∑ I, G.markedSlot C hc he e D I * S.outer.testMoment
        (S.restrictTest (wirtWord (l.filterMap Sum.getLeft?) (Form.coeff I (permForm π f))))
        (slotWord E (w ++ l.filterMap Sum.getRight?).get) (realPart E) t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [S.mixedJet_exterior _ t (hv I) E hR w l, mul_left_comm]
  rw [hm] at heval
  rw [heval]
  dsimp only [w, z, π, S, t]
  ring

theorem exteriorJet_eval (hg : G.Connected) (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hf : IsTestData f) (hr : rootTest C (C.max' hC) f = f)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (A : Finset (Slot (a + 1) H T))
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) (hτ : ∀ i, 0 < τ i)
    (P : MvPolynomial (Split.Letters n (G.edgeSet C)ᶜ.card H) ℂ) :
    let S := G.collisionSplit C hc he
    let w := G.outerWord C q
    (-1 : ℂ) ^ w.length * G.exteriorJet C hc he f w e A (fun i => τ (G.outerEdge C i)) P =
      G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val * S.inner.planeSlot e A *
        G.quotientDual C f q τ (rename (Split.restore (vertexOrder C hc)) P) := by
  intro S w
  let L := (-1 : ℂ) ^ w.length • G.exteriorJet C hc he f w e A (fun i => τ (G.outerEdge C i))
  let R := (G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val * S.inner.planeSlot e A) •
    ((G.quotientDual C f q τ).comp (rename (Split.restore (b := (G.edgeSet C)ᶜ.card)
      (H := H) (vertexOrder C hc))).toLinearMap)
  suffices L = R from DFunLike.congr_fun this P
  refine (basisMonomials _ ℂ).ext fun d => ?_
  change L (monomial d 1) = R (monomial d 1)
  rw [← variablesOf_list]
  exact G.exteriorJet_word C hc he hg hl hd hC hf hr q e A τ hτ _

end HTProof.Graph
