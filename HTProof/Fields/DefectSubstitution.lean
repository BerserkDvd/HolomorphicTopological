module

public import HTProof.Universal.DefectVertex
public import HTProof.Fields.DiagonalJetAction
public import HTProof.Fields.IntegratedJets

/-!
# The momentum of a vertex as the sum of the momenta of its letters

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). When all vertices of a connected
graph with a vertex on the defect come together, the graph contributes a local term. It is given by
a polynomial in the holomorphic momenta of the vertices (`Graph.Defect.mixedPoly`), which acts on
the test form by derivatives. The result is integrated over the defect (`Graph.Defect.action`).

Here the test form comes from a form in the positions of `k` letters, for example from a product of
letters, and the letters are placed at the vertices by a map `ρ`. Then the momentum of a vertex acts
as the sum of the momenta of the letters at this vertex. This is the substitution `substitute ρ`. A
vertex without letters has momentum zero.

* `action_substitute`: a momentum polynomial of the vertices acts on the form at the vertices as its
  substitution acts on the form in the independent positions of the letters.
* `collision_letters`: the limit of the anomaly of a graph at small scales, for a test form which is
  a product of letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect MvPolynomial
open scoped Classical
variable {n k h t r s : ℕ}

/-- The substitution of the sum of the momenta of the letters at the vertex `v` for the momentum of
`v`. The letter `i` is at the vertex `ρ i`. -/
def substitute (ρ : Fin k → Fin n) (H : ℕ) : Jets (Fin n) H →ₐ[ℂ] Jets (Fin k) H :=
  aeval fun i => jetAt ρ i.1 i.2

variable (a : Probe k h t r s) (ρ : Fin k → Fin n) (l : List (Fin k × Fin (h+r)))

/-- Let `a` be a test form in the positions of `k` letters, and let the letter `i` be at the vertex
`ρ i`. Derivatives `q` in the positions of the vertices act on `a` as the sums of the derivatives in
the positions of the letters at these vertices. The derivatives `l` of the letters are taken
first. -/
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

/-- **A momentum polynomial `P` of the vertices acts on a test form in the positions of the
letters** as its substitution, a polynomial in the momenta of the letters. The derivatives `l` of
the letters are taken first. -/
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

/-- The letters `x i` at independent positions, with the component `j i` of the test field at the
letter `i`, as test data for a graph with one vertex for each letter. -/
def letters : Probe k h t r s := ⟨φ.separated x j,φ.separated_regular x hk j⟩

/-- The limit of the anomaly of a graph at small scales (`Diagram.collision`), for a product of
letters at the vertices: the momentum polynomial of the graph acts on the letters. -/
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
