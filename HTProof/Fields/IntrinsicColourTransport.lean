module

public import HTProof.Fields.IntrinsicJetInsert
public import HTProof.Fields.DefectTransport

/-!
# Contractions and the numbering of the remaining letters

Layer F, for statement D8 of `SPEC.md`, section 7. The contraction `insert` of
`IntrinsicJetReduce.lean` does not depend on the numbering of the remaining letters. The graphs `A`
and `F` have the same edges in the same order and the same defect edges `E` and `E'`. Only the
number of the edges is written in two ways, as `m` and as `m'`, with a proof `e` of `m = m'`.

* `insert_transport`: the remaining letters `ι` are embedded by `f` into a larger set of letters.
  The letters outside the image of `f` are not at vertices of the graph. Then these do not take part
  in the contraction. `reduce_rename` is the statement for the contraction of the edges.
* `insert_along`: the statement for a bijection `g` of the remaining letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι κ : Type} {N N' m' : ℕ} (D : Finset (Fin n)) (A : Graph n m) (E : Finset (Fin m))
  (hc : 0 < r+s) (f : ι ↪ κ)

/-- The contraction of the edges commutes with an embedding `f` of the remaining letters, if the
polynomials which replace the momenta correspond to each other. -/
theorem reduce_rename (v : Fin n × Fin (h+r) → Jets ι (h+r))
    (w : Fin n × Fin (h+r) → Jets κ (h+r))
    (hw : ∀ i, rename (Prod.map f id) (v i) = w i) (Q : EdgeJets m ι (h+r)) :
    reduce D A E w t hc (rename (Prod.map (Sum.map id f) id) Q) =
      rename (Prod.map f id) (reduce D A E v t hc Q) := by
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

/-- **Letters at other vertices do not take part in a contraction.** The contraction with the
letters `κ` is the image under `f` of the contraction with the letters `ι`, if the letters outside
the image of `f` are not at vertices of the graph. -/
theorem insert_transport (F : Graph n m') (E' : Finset (Fin m')) (u : Fin n ↪ Fin N) (u' : Fin n ↪ Fin N')
    (ρ : ι → Fin N) (ρ' : κ → Fin N') (e : m = m')
    (he : ∀ i, Fin.cast e i ∈ E' ↔ i ∈ E)
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i) (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hf : ∀ i j, ρ' (f i) = u' j ↔ ρ i = u j)
    (hoff : ∀ i, i ∉ Set.range f → ρ' i ∉ Set.range u')
    (P : Jets (Letter m ι) (h+r)) :
    insert D F E' u' ρ' t hc (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (insert D A E u ρ t hc P) := by
  subst m'
  have hF : F = A := by
    cases F
    cases A
    congr <;> exact funext (by assumption)
  subst F
  have hE : E' = E := Finset.ext he
  subst E'
  have he : (differences m κ (h+r)).comp (rename (Prod.map (along rfl f) id)) =
      (rename (Prod.map (Sum.map id f) id)).comp (differences m ι _) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i|i|i,j⟩ <;> simp [differences,along]
  simp only [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply]
  refine reduce_rename D A E hc f _ _ ?_ _
  intro i
  rw [jetAt,jetAt,map_sum]
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro j hj
    exact ite_eq_right (fun hh => hoff j hj ⟨_,hh.symm⟩)
  · intro j
    simp [hf,apply_ite (rename (Prod.map f id))]

/-- The contraction commutes with a bijection `g` of the remaining letters which preserves their
vertices. -/
theorem insert_along (F : Graph n m') (E' : Finset (Fin m')) (u : Fin n ↪ Fin N)
    (ρ : ι → Fin N) (ρ' : κ → Fin N) (e : m = m') (g : ι ≃ κ)
    (he : ∀ i, Fin.cast e i ∈ E' ↔ i ∈ E)
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i) (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hf : ∀ i, ρ' (g i) = ρ i) (P : Jets (Letter m ι) (h+r)) :
    insert D F E' u ρ' t hc (rename (Prod.map (along e g) id) P) =
      rename (Prod.map g id) (insert D A E u ρ t hc P) := by
  refine insert_transport D A E hc g.toEmbedding F E' u u ρ ρ' e he hs ht ?_ ?_ P
  · intro i j
    exact iff_of_eq (congrArg (· = u j) (hf i))
  · intro i hi
    exact (hi (g.surjective i)).elim

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
