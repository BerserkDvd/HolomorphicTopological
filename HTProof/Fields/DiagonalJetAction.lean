module

public import HTProof.Universal.DiagonalVertex
public import HTProof.Fields.JetInsertion

/-!
# Momentum substitution on a product of jets

Layer F, for D3. After restriction to the diagonal the polynomial
in vertex derivatives acts by substitution of the sum of the
letter derivatives. The last momentum is omitted on both sides.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {k n H T : ℕ} {a : TestForm k H T} (ha : IsTestData a)
  (ρ : Fin k → Fin (n+1)) (l : List (Fin k × Fin H))

include ha

theorem vertexJet_chain (ρ : Fin k → Fin n) (l : List (Fin k × Fin H))
    (q : List (Fin n × Fin H)) :
    vertexIntegral (partialJet (fun _ => 0) q
      (partialJet ρ l a)) = vertexJet a (variablesOf l *
        aeval (fun i : Fin n × Fin H => jetAt ρ i.1 i.2) (variablesOf q)) := by
  induction q generalizing l with
  | nil =>
    rw [partialJet_twice,show variablesOf ([] : List (Fin n × Fin H)) = 1
      by simp [variablesOf],map_one,mul_one,vertexJet_variables ha]
    rfl
  | cons i q ih =>
    rw [partialJet_chain ha,vertexIntegral_sum _ _
      (fun j => (ha.partialJet ρ (l ++ [(j,i.2)])).partialJet _ _)]
    rw [show variablesOf (i::q) = X i * variablesOf q from rfl,
      map_mul (aeval _),aeval_X,jetAt,← Finset.sum_filter,Finset.sum_mul,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, ← mul_assoc]
    have h : variablesOf (l ++ [(j,i.2)]) = variablesOf l * X (j,i.2) := by
      simp [variablesOf]
    rw [h]

theorem vertexJet_nonroot (q : List (Fin n × Fin H)) :
    vertexIntegral (partialJet (fun _ => 0) (q.map fun i => (i.1.castSucc,i.2))
      (partialJet ρ l a)) = vertexJet a (variablesOf l *
        aeval (fun i : Fin n × Fin H => jetAt ρ i.1.castSucc i.2) (variablesOf q)) := by
  let f := fun i : Fin n × Fin H => (i.1.castSucc,i.2)
  have he : (aeval (R := ℂ) (fun i : Fin (n+1) × Fin H => jetAt ρ i.1 i.2)).comp (rename f) =
      aeval (fun i : Fin n × Fin H => jetAt ρ i.1.castSucc i.2) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  rw [vertexJet_chain ha,← he,AlgHom.comp_apply,rename_variablesOf]

theorem diagonalAction_jetAt (P : Jets (Fin n) H) :
    diagonalAction (partialJet ρ l a) P =
      (-1 : ℂ)^((H+T)*((H+T)*n)) * vertexJet a (variablesOf l *
        aeval (fun i : Fin n × Fin H => jetAt ρ i.1.castSucc i.2) P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,hp,hq,map_add,mul_add,map_add,mul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list, map_smul, diagonalAction_vertex (ha.partialJet ρ l),
      vertexJet_nonroot ha, map_smul, mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem wholeTerm_jetAt {m : ℕ} (F : Graph (n+1) (m+1)) (hl : F.Laman H T)
    (q : List (Fin (m+1) × Fin H)) :
    F.wholeTerm (partialJet ρ l a) q.get =
      (-1 : ℂ)^((H+T)*((H+T)*n)) * vertexJet a
        (variablesOf l * F.substituteI T q (fun i => jetAt ρ i.1 i.2)) := by
  rw [wholeTerm,ite_eq_left hl,diagonalAction_jetAt ha,substituteI]

end HTProof.Pairing
end
