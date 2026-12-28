module

public import HTProof.Universal.GraphCollisionDual
public import HTProof.Universal.GraphSplitScale

/-!
# Words of the exterior graph on a collision face

Layer U, statement U8(d). Split the product of symbols before evaluating
the mixed jet. Each exterior letter contributes minus a shift variable,
including those coming from holomorphic slots. The two signs cancel on
these letters. The signs of the additional shift derivatives remain.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory MvPolynomial

variable {n m s r a b H T k : ℕ}

namespace Split

variable {F : Graph (n + 1) m} (S : F.Split s r a b)

open scoped Classical in
noncomputable def slotPair (H T : ℕ) :
    Finset (Slot m H T) ≃ Finset (Slot a H T) × Finset (Slot b H T) where
  toFun D := (S.inR D, S.outR D)
  invFun p := Finset.univ.filter fun i => Sum.elim
    (fun j => (j,i.2) ∈ p.1) (fun j => (j,i.2) ∈ p.2) (S.edge i.1)
  left_inv D := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply S.forall_slot (i := i)
    · intro x
      simp only [edge_ein, Sum.elim_inl, mem_inR_iff]
    · intro x
      simp only [edge_eout, Sum.elim_inr, mem_outR_iff]
  right_inv p := by
    apply Prod.ext <;> ext i <;>
      simp only [mem_inR_iff, mem_outR_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        edge_ein, edge_eout, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta]

theorem inR_pair (D : Finset (Slot a H T)) (E : Finset (Slot b H T)) :
    S.inR ((S.slotPair H T).symm (D,E)) = D :=
  congrArg Prod.fst ((S.slotPair H T).apply_symm_apply (D,E))

theorem outR_pair (D : Finset (Slot a H T)) (E : Finset (Slot b H T)) :
    S.outR ((S.slotPair H T).symm (D,E)) = E :=
  congrArg Prod.snd ((S.slotPair H T).apply_symm_apply (D,E))

theorem inR_realPart (D : Finset (Slot m H T)) :
    S.inR (realPart D) = realPart (S.inR D) := by
  ext i
  simp [realPart, mem_inR_iff]

theorem outR_realPart (D : Finset (Slot m H T)) :
    S.outR (realPart D) = realPart (S.outR D) := by
  ext i
  simp [realPart, mem_outR_iff]

noncomputable def negShifts (n : ℕ) (q : Fin k → Fin b × Fin H) :
    MvPolynomial (Letters n b H) ℂ :=
  ∏ i, -X (Sum.inr (q i))

noncomputable def innerSymbols (B : Fin a → Fin s → ℂ) (D : Finset (Slot a H T))
    (q : Fin k → Fin a × Fin H) : MvPolynomial (Letters n b H) ℂ :=
  ∏ i, S.letterSymbol B (S.ein (slotWord D q i).1, (slotWord D q i).2)

theorem split_symbols (B : Fin a → Fin s → ℂ) (D : Finset (Slot m H T))
    (q : Fin k → Fin m × Fin H) (l : List (Fin a × Fin H)) (w : List (Fin b × Fin H))
    (hq : ∀ x : Fin m × Fin H → MvPolynomial (Letters n b H) ℂ,
      (l.map (fun i => x (S.ein i.1, i.2))).prod *
      (w.map (fun i => x (S.eout i.1, i.2))).prod = ∏ j, x (q j)) :
    (∏ i, S.letterSymbol B (slotWord D q i)) =
      negShifts n (slotWord (S.outR D) w.get) * S.innerSymbols B (S.inR D) l.get := by
  have hin : S.inR (holPart D) = holPart (S.inR D) := by
    ext i
    simp [holPart, mem_inR_iff]
  have hout : S.outR (holPart D) = holPart (S.outR D) := by
    ext i
    simp [holPart, mem_outR_iff]
  have ho (i : Fin b × Fin H) : S.letterSymbol B (S.eout i.1, i.2) =
      (-X (Sum.inr i) : MvPolynomial (Letters n b H) ℂ) := by
    simp [letterSymbol, edge_eout]
  have hp {A : Type} (v : List A) (x : A → MvPolynomial (Letters n b H) ℂ) :
      (v.map x).prod = ∏ j, x (v.get j) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [prod_slotWord, S.prod_split, hin, hout, ← hq, hp, hp, negShifts, innerSymbols,
    prod_slotWord _ _ (fun i => (-X (Sum.inr i) : MvPolynomial (Letters n b H) ℂ)),
    prod_slotWord _ _ (fun i => S.letterSymbol B (S.ein i.1,i.2))]
  simp only [ho]
  ac_rfl

end Split

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)

theorem split_collision_symbols (B : Fin (a + 1) → Fin s → ℂ)
    (D : Finset (Slot (m + 1) H T)) (q : Fin k → Fin (m + 1) × Fin H) :
    let S := G.collisionSplit C hc he
    (∏ i, S.letterSymbol B (slotWord D q i)) =
      Split.negShifts n (slotWord (S.outR D) (G.outerWord C q).get) *
        S.innerSymbols B (S.inR D) (G.innerWordOfCard C he q).get := by
  apply Split.split_symbols
  intro x
  rw [innerWordOfCard, List.map_map, ← G.splitWord_prod C q x]
  congr 2

end HTProof.Graph
