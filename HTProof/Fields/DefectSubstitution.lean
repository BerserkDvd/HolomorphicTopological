module

public import HTProof.Universal.DefectVertex
public import HTProof.Fields.DiagonalJetAction
public import HTProof.Fields.IntegratedJets

/-!
# Substitution of the surviving letter momenta

Section 7, D3. Each vertex momentum acts as the sum of momenta of
the surviving letters owned by that vertex. This holds also for
the last vertex and for vertices with no free letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect MvPolynomial
open scoped Classical
variable {n k h t r s : ℕ}

def substitute (ρ : Fin k → Fin n) (H : ℕ) : Jets (Fin n) H →ₐ[ℂ] Jets (Fin k) H :=
  aeval fun i => jetAt ρ i.1 i.2

variable (a : Probe k h t r s) (ρ : Fin k → Fin n) (l : List (Fin k × Fin (h+r)))

theorem one_chain (q : List (Fin n × Fin (h+r))) :
    oneIntegral h t r s (partialJet (fun _ => 0) q (partialJet ρ l a.a)) =
      Graph.Defect.action a (variablesOf l * substitute ρ _ (variablesOf q)) := by
  induction q generalizing l with
  | nil =>
    rw [partialJet_twice,show variablesOf ([] : List (Fin n × Fin (h+r))) = 1
      by simp [variablesOf],map_one,mul_one,action_one]
    rfl
  | cons i q ih =>
    rw [partialJet_chain a.test,one_sum _ _
      (fun j => (a.test.partialJet ρ (l ++ [(j,i.2)])).partialJet _ _)]
    rw [show variablesOf (i::q) = X i * variablesOf q from rfl,
      substitute,map_mul (aeval _),aeval_X,jetAt,← Finset.sum_filter,Finset.sum_mul,
      Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, ← mul_assoc]
    have he : variablesOf (l ++ [(j,i.2)]) = variablesOf l * X (j,i.2) := by
      simp [variablesOf]
    rw [he]
    rfl

theorem action_substitute (P : Momenta n h r) :
    Graph.Defect.action (⟨_,a.test.partialJet ρ l⟩ : Probe n h t r s) P =
      Graph.Defect.action a (variablesOf l * substitute ρ _ P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,hp,hq,map_add,mul_add,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list,map_smul,action_one,map_smul,mul_smul_comm,map_smul]
    exact congrArg (c • ·) (one_chain a ρ l _)

variable {ι J σ : Type} [LinearOrder σ] {odd : ι → Bool}
  (φ : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι) (hk : 0 < k) (j : Fin k → J)

def letters : Probe k h t r s := ⟨φ.separated x j,φ.separated_regular x hk j⟩

theorem collision_letters {m : ℕ} (D : Finset (Fin n)) (hd : D.Nonempty)
    (G : Graph n (m+1)) (hg : G.Connected) (hc : 0 < r+s)
    (q : List (Fin (m+1) × Fin (h+r))) :
    Diagram.collision (⟨n,m,q.length,D,hd,G,hg,_,φ.remainder_test x j hk ρ l,q.get⟩ :
      Diagram h t r s) =
    Graph.Defect.action (letters φ x hk j) (variablesOf l *
      substitute ρ _ (mixedPoly D G q.get t hg hd hc)) := by
  rw [Diagram.collision_polynomial _ hc]
  exact action_substitute (letters φ x hk j) ρ l _

end HTProof.Pairing.Defect
end
