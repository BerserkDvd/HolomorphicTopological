module

public import HTProof.Fields.DefectInsert
public import HTProof.Fields.IntrinsicJetReduce
public import HTProof.Universal.IntrinsicInduced

/-!
# The derivatives of the remaining letters in a contraction

Layer F, for statement D8 of `SPEC.md`, section 7. The maps `reduce` and `insert` are the
contractions of `IntrinsicJetReduce.lean`.

* `reduce_free`, `insert_free`: a polynomial in the derivatives of the remaining letters is a factor
  of the result.
* `insert_target`: the derivative of the second letter of a pair acts as minus the derivative of the
  first letter.
* `exterior` contracts the pairs of a graph `A` with both letters at vertices in a set `B`, and
  turns the derivatives of the letters of the other pairs into derivatives of the edges of the
  contracted graph.
* `exterior_stage`: the derivatives of all pairs can also be turned into derivatives of the edges
  before the contraction. `exterior_word`: the value on a word of derivatives of the edges and of
  the remaining letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι : Type} {N : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (v : Fin n × Fin (h+r) → Jets ι (h+r)) (hc : 0 < r+s)

/-- A polynomial `P` in the derivatives of the remaining letters is a factor of `reduce`. -/
theorem reduce_free (P : Jets ι (h+r)) (Q : EdgeJets m ι (h+r)) :
    reduce D G E v t hc (rename (fun i => (Sum.inr i.1,i.2)) P * Q) =
      P * reduce D G E v t hc Q := by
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

/-- A polynomial `P` in the derivatives of the remaining letters is a factor of `insert`. -/
theorem insert_free (P : Jets ι (h+r)) (Q : Jets (Letter m ι) (h+r)) :
    insert D G E u ρ t hc (rename (fun i => (Sum.inr (Sum.inr i.1),i.2)) P * Q) =
      P * insert D G E u ρ t hc Q := by
  have he : (differences m ι (h+r)).comp
      (rename fun i : ι × Fin (h+r) => (Sum.inr (Sum.inr i.1),i.2)) =
      rename (fun i => (Sum.inr i.1,i.2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [differences]
  simp only [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
  rw [← AlgHom.comp_apply,he,reduce_free]

/-- The derivative of the second letter of a pair acts as minus that of the first letter. -/
theorem insert_target (e : Fin m) (a : Fin (h+r)) (P : Jets (Letter m ι) (h+r)) :
    insert D G E u ρ t hc (X (.inr (.inl e),a) * P) =
      insert D G E u ρ t hc (-X (.inl e,a) * P) := by
  simp [insert,differences]

variable (A : Graph (n+1) (m+1)) (B D : Finset (Fin (n+1))) (F : Finset (Fin (m+1))) (w : Fin k → Fin (n+1))

/-- The contraction of the pairs of the graph `A` with both letters at vertices in the set `B`. The
result is a polynomial in the derivatives of the edges of the contracted graph and of the remaining
letters, which are at the vertices `w`. `D` is the set of the vertices on the defect and `F` the set
of the defect edges of `A`. -/
def exterior (t : ℕ) (hc : 0 < r+s) : Jets (Stages A B (Fin k)) (h+r) →ₗ[ℂ]
    EdgeJets (A.edgeSet B)ᶜ.card (Fin k) (h+r) :=
  (differences _ _ _).toLinearMap.comp (insert (innerMarks D B) (A.induced B) (Graph.Defect.Intrinsic.innerSpecies A F B)
    (B.orderEmbOfFin rfl).toEmbedding (remainingOwner w A B) t hc)

theorem exterior_target (j : Fin (m+1) × Fin (h+r)) (P : Jets (Stages A B (Fin k)) (h+r)) :
    exterior A B D F w t hc (X (toTarget A B j) * P) =
      exterior A B D F w t hc (-X (toEdge A B j) * P) := by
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

/-- The derivatives of the letters of all pairs can be turned into derivatives of the edges of `A`
before the contraction inside `B`. -/
theorem exterior_stage (P : Jets (Letter (m+1) (Fin k)) (h+r)) :
    exterior A B D F w t hc (rename (stageEquiv A B _ _) P) =
      exterior A B D F w t hc (splitJets A B _ _ (differences _ _ _ P)) := by
  refine compare_variables (exterior A B D F w t hc) (map_add _) (rename (stageLabels A B))
    ((splitJets A B (Fin k) _).comp (differences _ _ _)) ?_ P
  rintro ⟨e|e|i,a⟩ Q <;>
    simp only [rename_X,stageLabels,Sum.elim_inl,Sum.elim_inr,AlgHom.comp_apply,
      differences,aeval_X,splitJets,map_neg]
  exact exterior_target hc A B D F w (e,a) Q

/-- **The contraction of the edges in `B` on a word of derivatives**: the derivatives of the other
edges and of the letters stay, and the derivatives of the edges in `B` are replaced by the weight of
the graph on `B`. The momentum of a vertex in this weight is the sum of the derivatives of its
remaining letters and, with signs, of its other edges. -/
theorem exterior_word (q : List (Fin (m+1) × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    exterior A B D F w t hc (splitJets A B _ _ (Pairing.edgeSymbol q l)) =
      Pairing.edgeSymbol (A.outerWord B q.get) l * resolveMomentum A B w _
        (aeval (A.momentumOperator B)
          (symbol (innerMarks D B) (A.induced B) (Graph.Defect.Intrinsic.innerSpecies A F B) t hc (A.innerWord B q.get))) := by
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

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
