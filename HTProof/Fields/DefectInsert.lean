module

public import HTProof.Fields.DefectReduce
public import HTProof.Fields.InsertionAction

/-!
# The contraction of an induced graph commutes with the free letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). The contraction `insert` of the
edges of an induced graph is linear over the polynomials in the derivatives of the free letters
(`reduce_free`, `insert_free`), and a derivative at the target of an edge is minus the derivative at
its source (`insert_target`).

Let `A` be a graph and `B` a set of its vertices, which is contracted first. The ends of the edges
outside `B` are free letters in this first step. The map `exterior` is the contraction of the
induced graph on `B`, followed by the differences of the derivatives at the two ends of the
remaining edges. The differences can also be taken for all edges before the contraction
(`exterior_stage`). The value on a monomial is `exterior_word`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι : Type} {N : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (v : Fin n × Fin (h+r) → Jets ι (h+r)) (hc : 0 < r+s)

/-- A polynomial in the derivatives of the free letters is a factor of the contraction `reduce`. -/
theorem reduce_free (P : Jets ι (h+r)) (Q : EdgeJets m ι (h+r)) :
    reduce D G v t hc (rename (fun i => (Sum.inr i.1,i.2)) P * Q) =
      P * reduce D G v t hc Q := by
  induction Q using wordJet_induction with
  | add Q R hq hr => rw [mul_add,map_add,map_add,hq,hr,mul_add]
  | word q A =>
    rw [show rename (fun i => (Sum.inr i.1,i.2)) P * wordJet q A = wordJet q (P * A) by
      rw [wordJet,wordJet,map_mul,mul_assoc]]
    generalize hq : List.ofFn q = w
    have he (B : Jets ι (h+r)) : wordJet q B = wordJet w.get B := by
      subst w
      simp [wordJet,← List.prod_ofFn]
    rw [he,he A,reduce_word,reduce_word,mul_assoc]

variable [Fintype ι] (u : Fin n ↪ Fin N) (ρ : ι → Fin N)

/-- A polynomial in the derivatives of the free letters is a factor of the contraction `insert`. -/
theorem insert_free (P : Jets ι (h+r)) (Q : Jets (Letter m ι) (h+r)) :
    insert D G u ρ t hc (rename (fun i => (Sum.inr (Sum.inr i.1),i.2)) P * Q) =
      P * insert D G u ρ t hc Q := by
  have he : (differences m ι (h+r)).comp
      (rename fun i : ι × Fin (h+r) => (Sum.inr (Sum.inr i.1),i.2)) =
      rename (fun i => (Sum.inr i.1,i.2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [differences]
  simp only [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
  rw [← AlgHom.comp_apply,he,reduce_free]

/-- A derivative of the letter at the target of an edge acts as minus the derivative of the letter
at its source. -/
theorem insert_target (e : Fin m) (a : Fin (h+r)) (P : Jets (Letter m ι) (h+r)) :
    insert D G u ρ t hc (X (.inr (.inl e),a) * P) =
      insert D G u ρ t hc (-X (.inl e,a) * P) := by
  simp [insert,differences]

variable (A : Graph (n+1) (m+1)) (B E : Finset (Fin (n+1))) (w : Fin k → Fin (n+1))

/-- **The contraction of the induced graph on `B`**, followed by the differences of the derivatives
at the ends of the other edges. The vertices in `E` are on the defect, and the letter `i` is at the
vertex `w i`. -/
def exterior (t : ℕ) (hc : 0 < r+s) : Jets (Stages A B (Fin k)) (h+r) →ₗ[ℂ]
    EdgeJets (A.edgeSet B)ᶜ.card (Fin k) (h+r) :=
  (differences _ _ _).toLinearMap.comp (insert (innerMarks E B) (A.induced B)
    (B.orderEmbOfFin rfl).toEmbedding (remainingOwner w A B) t hc)

/-- Also for `exterior` a derivative at the target of an edge acts as minus the derivative at its
source, for the edges in `B` and for the others. -/
theorem exterior_target (j : Fin (m+1) × Fin (h+r)) (P : Jets (Stages A B (Fin k)) (h+r)) :
    exterior A B E w t hc (X (toTarget A B j) * P) =
      exterior A B E w t hc (-X (toEdge A B j) * P) := by
  simp only [exterior,LinearMap.comp_apply,AlgHom.toLinearMap_apply,toTarget,toEdge]
  cases A.splitLetter B j with
  | inl i => rw [Sum.elim_inl,Sum.elim_inl,insert_target]
  | inr i =>
    let f : Letter (A.edgeSet B)ᶜ.card (Fin k) × Fin (h+r) → Stages A B (Fin k) × Fin (h+r) :=
      fun y => (.inr (.inr y.1),y.2)
    have he (y) : X (f y) = rename f (R := ℂ) (X y) := (rename_X f y).symm
    rw [Sum.elim_inr,Sum.elim_inr,he (.inr (.inl i.1),i.2),he (.inl i.1,i.2),
      ← map_neg,insert_free,insert_free,map_mul,map_mul,map_neg]
    simp only [differences,aeval_X,Sum.elim_inr,Sum.elim_inl]

/-- The differences for all edges can be taken before the contraction of `B`. -/
theorem exterior_stage (P : Jets (Letter (m+1) (Fin k)) (h+r)) :
    exterior A B E w t hc (rename (stageEquiv A B _ _) P) =
      exterior A B E w t hc (splitJets A B _ _ (differences _ _ _ P)) := by
  refine compare_variables (exterior A B E w t hc) (map_add _) (rename (stageLabels A B))
    ((splitJets A B (Fin k) _).comp (differences _ _ _)) ?_ P
  rintro ⟨e|e|i,a⟩ Q <;>
    simp only [rename_X,stageLabels,Sum.elim_inl,Sum.elim_inr,AlgHom.comp_apply,
      differences,aeval_X,splitJets,map_neg]
  exact exterior_target hc A B E w (e,a) Q

/-- The value of `exterior` on the monomial with the derivatives `q` in the shifts of the edges and
`l` of the letters: the derivatives in the shifts of the edges in `B` are replaced by the momentum
polynomial of the induced graph. -/
theorem exterior_word (q : List (Fin (m+1) × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    exterior A B E w t hc (splitJets A B _ _ (edgeSymbol q l)) =
      edgeSymbol (A.outerWord B q.get) l * resolveMomentum A B w _
        (aeval (A.momentumOperator B)
          (symbol (innerMarks E B) (A.induced B) t hc (A.innerWord B q.get))) := by
  simp only [exterior,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [edgeSymbol_eq,splitJets_wordJet,insert_word,map_mul,differences_withEdges]
  congr 1
  have he : (differences (A.edgeSet B)ᶜ.card (Fin k) (h+r)).comp
      (aeval (innerVariable w A B)) =
      (resolveMomentum A B w (h+r)).comp (aeval (A.momentumOperator B)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X,differences_inner]
  exact DFunLike.congr_fun he _

end HTProof.Pairing.Marked
end
