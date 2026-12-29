module

public import HTProof.Universal.DefectVertexMove
public import HTProof.Fields.DefectEdgeValue

/-!
# Renumbering the vertices of a graph with vertices on the defect

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). A permutation `π` of
the vertices changes the integral of a graph by the sign for the permutation of the volume forms of
the vertices (`edge_vertices`). The number of the differentials of a vertex is the dimension of the
bulk or of the defect (`width`). The product of the coefficients of the vertices changes by the sign
for the permutation of the letters and by the same sign for the volume forms (`parameters`), if the
total parities are as in `DefectSigns.lean`. So the two signs of the volume forms cancel in the
product.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct Koszul Operator JetWord Pairing.Defect
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s l : ℕ}


section
variable {R : Type} [Ring R] [Algebra ℂ R]
  (f u p : Fin n → ℕ) (c : Fin n → R) (π : Equiv.Perm (Fin n))

/-- The product of the signs `variableCrossing` for the vertices in the new order is the sign for
the product of the coefficients in this order, times the signs for the permutation of the letters
and of the volume forms. -/
theorem crossings :
    koszulPairs (variableCrossing f u p) (List.ofFn π.symm) =
      (fieldMove f π * fieldMove p π) *
        koszulPairs (fun i j => interchange ((u ∘ π.symm) i) ((f ∘ π.symm) j))
          (indices Finset.univ) := by
  rw [indices_univ,pairs_ofFn,pairs_ofFn,fieldMove,fieldMove,← Finset.prod_mul_distrib,
    ← Equiv.prod_comp π.symm (fun i => (∏ j, inversion π i j ^ (f i * f j)) *
      ∏ j, inversion π i j ^ (p i * p j)),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib,← Equiv.prod_comp π.symm (fun j =>
    inversion π (π.symm i) j ^ (f (π.symm i) * f j) *
      inversion π (π.symm i) j ^ (p (π.symm i) * p j)),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · by_cases k : π.symm j < π.symm i
    · simp [variableCrossing,inversion,h,h.not_gt,k,interchange]
      ring
    · simp [variableCrossing,inversion,h,k]
  · simp [h,inversion]
  · simp [inversion,h,h.not_gt]

/-- **The product of the coefficients of the vertices in a new order**, with its Koszul sign. The
sign is the one for the permutation of the letters times the one for the permutation of the volume
forms. -/
theorem parameters (hp : Profile f u p) (hr : SuperCommutes u c) :
    collect f u c Finset.univ = (fieldMove f π * fieldMove p π) •
        collect (f ∘ π.symm) (u ∘ π.symm) (c ∘ π.symm) Finset.univ := by
  have h : (List.ofFn π.symm).Perm (indices Finset.univ) := by
    rw [indices_univ]
    exact Equiv.Perm.ofFn_comp_perm π.symm id
  have he := perm_pairs c (variableCrossing f u p) (variable_swap f u p c hp hr) h
  rw [crossings,variable_ordered,List.map_ofFn] at he
  rw [collect,← he,mul_smul,collect,indices_univ,List.map_ofFn,Function.comp_id]
end

variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

/-- The sign for the permutation of the differentials of the positions is `fieldMove` for the
dimensions of the planes of the vertices. -/
theorem vertex_sign :
    (-1 : ℂ)^vertexInv D π h t r s = fieldMove (width D h t r s) π := by
  rw [vertexInv,fieldMove,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h₁ : j < i
  · rcases lt_or_gt_of_ne (π.injective.ne h₁.ne) with h₂|h₂ <;>
      simp [inversion,h₁,h₂,h₂.not_gt,width]
  · simp [inversion,h₁]

include he in
/-- **The integral of the graph with renumbered vertices** changes by the sign for the permutation
of the volume forms. The vertices `E` on the defect are the images of those in `D`. -/
theorem edge_vertices (A : Graph n m) (ρ : Fin k → Fin n) (a : TestForm k (h+r) (t+s))
    (L : Λ) (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue E (A.permVertices π) (π ∘ ρ) a L U =
      fieldMove (width D h t r s) π * edgeValue D A ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,mul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,edgeValue_monomial,edgeValue_monomial,← partialJet_twice,
      ← permForm_eq_partialJet,graphIntegral_vertices D E π he,vertex_sign,mul_smul_comm]

end HTProof.Pairing.Marked
end
