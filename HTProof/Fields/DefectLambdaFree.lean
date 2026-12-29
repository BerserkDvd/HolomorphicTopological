module

public import HTProof.Fields.DefectLambdaPack

/-!
# The output of a graph after a permutation of the free letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). If the letters which are left over
are permuted, together with their derivatives, the local operator on the defect which they give
changes by the Koszul sign of the odd letters (`pack_move`). The contraction of the edges for inputs
with momenta commutes with such a permutation (`act_free`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Koszul JetWord
variable (τ : Equiv.Perm (Fin k)) (a : Fin k → ι) (hk : 0 < k)
  (odd : ι → Bool)

/-- After a permutation `τ` of the letters the letter `τ i` has the exponents which the letter `i`
had. -/
theorem index_move (d : Fin k × Fin h →₀ ℕ) (i : Fin k) (j : Fin h) :
    d.mapDomain (Prod.map τ id) (τ i,j) = d (i,j) :=
  Finsupp.mapDomain_apply_of_injective (f := Prod.map τ id)
    (Function.Injective.prodMap τ.injective Function.injective_id) d (i,j)

/-- **The operator after a permutation `τ` of the letters** changes by the Koszul sign. -/
theorem pack_move (h t r : ℕ) (P : Jets (Fin k) (h+r)) :
    packOp odd h t r (a ∘ τ.symm) hk (rename (Prod.map τ id) P) =
      letterSign (oddPlaces odd a) τ • packOp odd h t r a hk P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,smul_add]
  | monomial d c =>
    let e := d.mapDomain (Prod.map τ id)
    let A := Defect.labels odd h t r
    have he : tangentIndex e = (tangentIndex d).mapDomain (Prod.map τ id) := by
      ext ⟨i,j⟩
      obtain ⟨b,rfl⟩ := τ.surjective i
      rw [index_move]
      exact index_move τ d b _
    have ha (i) : jetLabels (a ∘ τ.symm) (normalIndex e) (τ i) =
        jetLabels a (normalIndex d) i := by
      simp only [jetLabels,Function.comp_apply,Equiv.symm_apply_apply,Prod.mk.injEq,true_and]
      exact funext fun j => index_move τ d i _
    let B := jetLabels (a ∘ τ.symm) (normalIndex e)
    have hb (i) : (A.fields.letters B).jet (τ i) =
        (A.fields.letters (jetLabels a (normalIndex d))).jet i := by
      simp only [Fields.letters,B,ha]
    have hm := Letters.realize_move (A.fields.super_letters (jetLabels a (normalIndex d)))
      τ hb (monomial (tangentIndex d) 1)
    rw [rename_monomial,← he] at hm
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,smul_comm (letterSign _ _),rename_monomial,
      pack_one,pack_one]
    erw [hm,map_smul]
    rfl

variable (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (hc : 0 < r+s)
  (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- The contraction of the edges commutes with a permutation `τ` of the free letters. -/
theorem act_free (t : ℕ) (P : Jets (Letter m (Fin k)) (h+r)) :
    act D A (ρ ∘ τ.symm) μ t hc (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) P) =
      rename (Prod.map τ id) (act D A ρ μ t hc P) := by
  rw [act,act,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,freeMove_differences]
  refine Marked.reduce_rename D A hc τ.toEmbedding _ _ (fun i => ?_) _
  simp only [source,map_add,rename_C,jetAt,map_sum]
  congr 1
  refine Fintype.sum_equiv τ _ _ fun j => ?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  split <;> simp

end HTProof.Pairing.Defect.Momentum
end
