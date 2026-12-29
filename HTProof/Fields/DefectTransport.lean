module

public import HTProof.Fields.DefectEvaluate

/-!
# The contraction of an induced graph after a change of the letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). The contraction `insert` of the
edges of a graph commutes with an inclusion `f` of the free letters into a larger set of letters
(`insert_transport`). The additional letters have to be at vertices which do not belong to the
graph. A special case is a renaming of the free letters (`insert_along`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι κ : Type} {N N' m' : ℕ} (D : Finset (Fin n)) (A : Graph n m)
  (hc : 0 < r+s) (f : ι ↪ κ)

/-- The contraction `reduce` commutes with a renaming `f` of the free letters, if the polynomials
which are put in for the momenta of the vertices are renamed too. -/
theorem reduce_rename (v : Fin n × Fin (h+r) → Jets ι (h+r))
    (w : Fin n × Fin (h+r) → Jets κ (h+r))
    (hw : ∀ i, rename (Prod.map f id) (v i) = w i) (Q : EdgeJets m ι (h+r)) :
    reduce D A w t hc (rename (Prod.map (Sum.map id f) id) Q) =
      rename (Prod.map f id) (reduce D A v t hc Q) := by
  have he : (rename (Prod.map f id)).comp (aeval v) = aeval w := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hw]
  induction Q using wordJet_induction with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add,map_add]
  | word q P =>
    have eq : rename (Prod.map (Sum.map id f) id) (wordJet q P) =
        wordJet q (rename (Prod.map f id) P) := by
      rw [wordJet,wordJet,map_mul,map_prod,rename_rename,rename_rename]
      simp only [rename_X]
      rfl
    have hq {α : Type} (U : Jets α (h+r)) : wordJet q U = wordJet (List.ofFn q).get U := by
      simp [wordJet,← List.prod_ofFn]
    rw [eq,hq,hq P,reduce_word,reduce_word,map_mul,← AlgHom.comp_apply,he]

variable [Fintype ι] [Fintype κ]

/-- **The contraction commutes with an inclusion `f` of the free letters.** The graph `F` is `A`
with another name for the number of its edges. The letters `i` and `f i` are at the same vertices of
the graph, and the letters which are not in the image of `f` are not at vertices of the graph. -/
theorem insert_transport (F : Graph n m') (u : Fin n ↪ Fin N) (u' : Fin n ↪ Fin N')
    (ρ : ι → Fin N) (ρ' : κ → Fin N') (e : m = m')
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i) (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hf : ∀ i j, ρ' (f i) = u' j ↔ ρ i = u j)
    (hoff : ∀ i, i ∉ Set.range f → ρ' i ∉ Set.range u')
    (P : Jets (Letter m ι) (h+r)) :
    insert D F u' ρ' t hc (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (insert D A u ρ t hc P) := by
  subst m'
  have hF : F = A := by
    cases F
    cases A
    congr <;> exact funext (by assumption)
  subst F
  have he : (differences m κ (h+r)).comp (rename (Prod.map (along rfl f) id)) =
      (rename (Prod.map (Sum.map id f) id)).comp (differences m ι _) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i|i|i,j⟩ <;> simp [differences,along]
  simp only [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply]
  refine reduce_rename D A hc f _ _ ?_ _
  intro i
  rw [jetAt,jetAt,map_sum]
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro j hj
    exact ite_eq_right (fun hh => hoff j hj ⟨_,hh.symm⟩)
  · intro j
    simp [hf,apply_ite (rename (Prod.map f id))]

/-- The contraction commutes with a bijection `g` of the free letters which respects their
vertices. -/
theorem insert_along (F : Graph n m') (u : Fin n ↪ Fin N)
    (ρ : ι → Fin N) (ρ' : κ → Fin N) (e : m = m') (g : ι ≃ κ)
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i) (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hf : ∀ i, ρ' (g i) = ρ i) (P : Jets (Letter m ι) (h+r)) :
    insert D F u ρ' t hc (rename (Prod.map (along e g) id) P) =
      rename (Prod.map g id) (insert D A u ρ t hc P) := by
  refine insert_transport D A hc g.toEmbedding F u u ρ ρ' e hs ht ?_ ?_ P
  · intro i j
    exact iff_of_eq (congrArg (· = u j) (hf i))
  · intro i hi
    exact (hi (g.surjective i)).elim

end HTProof.Pairing.Marked
end
