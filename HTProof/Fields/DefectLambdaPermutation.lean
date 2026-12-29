module

public import HTProof.Fields.DefectLambdaVertices

/-!
# The contribution of a matching after a permutation of the vertices

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). If the inputs of a bracket are
permuted, together with their momenta and with the set of the vertices on the defect, the
contribution of a matching changes by two signs: one for the permutation of the odd letters of the
inputs, and one for the permutation of the volume forms of the vertices (`term_vertices`). The
momentum of the output does not change, and `identify` is the corresponding identification of the
spaces of the outputs.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Koszul JetWord
variable [Ring R] [Algebra ℂ R] (G : PairingData ι (h+r) (t+s))
  (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (hc : 0 < r+s) (μ : Fin (n+1) → Lambda.Mom (h+r)) (ℏ b : R)
  (hG : G.fields.Compatible) (hn : 0 < n)

/-- The momentum of the output does not depend on the order of the inputs. -/
theorem tangent_perm : tangent (h := h) (r := r) (μ ∘ π.symm) = tangent μ := by
  funext a
  exact Equiv.sum_comp π.symm (fun i => μ i (Fin.castAdd r a))

include he in
/-- The output of a graph after a permutation `π` of its vertices changes by the sign for the
permutation of the volume forms. -/
theorem exterior_vertices (odd : ι → Bool) (t : ℕ) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
    (A : Graph (n+1) m) (hk : 0 < k) (hd : D.Nonempty) (hg : A.Connected) (hm : 0 < m)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    Lambda.changeMom (jetOdd odd r) (tangent_perm π μ)
      (exterior odd E hc (μ ∘ π.symm) t a (π ∘ ρ) (A.permVertices π) hk U) =
      fieldMove (width D h t r s) π • exterior odd D hc μ t a ρ A hk U := by
  have H := pack_mem odd a hk t (tangent μ)
    (reduce_vertices D E π he A hc hd hg hm ρ μ t (differences m (Fin k) (h+r) U))
  simp only [exterior,LinearMap.comp_apply,act,AlgHom.toLinearMap_apply,Lambda.changeMom,
    Submodule.mkQ_apply,Submodule.mapQ_apply,LinearMap.id_apply]
  apply sub_eq_zero.mp
  rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_sub,← map_smul,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr H

/-- The identification of the spaces of the outputs for the inputs in the two orders, for which the
momenta of the outputs are equal. -/
def identify : Target G.odd h r (μ ∘ π.symm) R →ₗ[ℂ] Target G.odd h r μ R :=
  (Lambda.changeMom (jetOdd G.odd r) (tangent_perm π μ)).rTensor R

include he hn in
/-- **The contribution of a matching after a permutation `π` of the inputs** changes by the signs
for the permutation of the odd letters and of the volume forms. -/
theorem term_vertices (hd : D.Nonempty) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (U : Jets (Fin l) (h+r)) (p : Matching w) :
    identify G π μ (term G E hc (μ ∘ π.symm) ℏ b a (relabel π w p) U) =
      (fieldMove (count (oddPlaces G.odd a) w) π * fieldMove (width D h t r s) π) •
        term G D hc μ ℏ b a p U := by
  have hh : (graph (relabel π w p)).Connected ↔ (graph p).Connected := by
    rw [graph_relabel]
    refine ⟨fun h => ?_,fun h => h.permVertices π⟩
    have h' := h.permVertices π⁻¹
    erw [← permVertices_mul (graph p) π⁻¹ π,inv_mul_cancel,permVertices_one] at h'
    exact h'
  rw [term_eq,term_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hp' : (graph (relabel π w p)).Connected ∧ 0 < (unused (relabel π w p)).card :=
      ⟨hh.mpr hp.1,hp.2⟩
    rw [dite_eq_left hp',dite_eq_left hp,wickFactor_mixed,map_smul,identify,LinearMap.rTensor_tmul]
    change (fieldMove (count (oddPlaces G.odd a) w) π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) •
      (Lambda.changeMom (jetOdd G.odd r) (tangent_perm π μ)
        (exterior G.odd E hc (μ ∘ π.symm) t (a ∘ freeLabel p) (π ∘ freeOwner p)
          ((graph p).permVertices π) hp.2 (arrange p U)) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)) = _
    rw [exterior_vertices D E π he hc μ _ _ _ _ _ _ hd hp.1
        (hn.trans_le (Nat.le_of_succ_le_succ (edge_bound _ hp.1))),
      ← TensorProduct.smul_tmul',smul_smul,smul_smul,mul_right_comm]
  · have hp' : ¬ ((graph (relabel π w p)).Connected ∧ 0 < (unused (relabel π w p)).card) :=
      fun h => hp ⟨hh.mp h.1,h.2⟩
    rw [dite_eq_right hp',dite_eq_right hp,smul_zero,map_zero]

end HTProof.Pairing.Defect.Momentum
end
