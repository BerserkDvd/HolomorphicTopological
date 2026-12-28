module

public import HTProof.Universal.DefectCornerIdentity
public import HTProof.Fields.DefectLambdaSource
public import HTProof.Fields.DefectLambdaIdeal

/-!
# Composition of mixed graph symbols

Section 7, U7. The quotient momentum of the contracted vertex is the sum
of the momenta of its preimages. Keep the vertex normalization outside
the two successive reductions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (A : Graph n m)
  (B : Finset (Fin n)) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r))

def compose (t : ℕ) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r)) :
    MvPolynomial (A.InsertionVar B (h+r)) ℂ →ₗ[ℂ] Jets (Fin n) (h+r) :=
  (reduce (outerMarks D B) (A.contract B)
    (fun i => jetAt (collapse B) i.1 i.2) t hc).comp
    ((LinearMap.mulLeft ℂ (edgeSymbol (A.outerWord B q) [])).comp
      (aeval (Sum.elim (positionVar (id : Fin n → Fin n) _) (shiftVar n))).toLinearMap)

theorem compose_word (w : List (A.InsertionVar B (h+r))) :
    compose D A B t hc q (variablesOf w) =
      variablesOf (w.filterMap Sum.getLeft?) *
        Pairing.Defect.substitute (collapse B) _
          (symbol (outerMarks D B) (A.contract B) t hc
            (A.outerWord B q ++ w.filterMap Sum.getRight?)) := by
  have he : positionVar (id : Fin n → Fin n) (A.edgeSet B)ᶜ.card (H := h+r) =
      freeVar (A.edgeSet B)ᶜ.card := by
    funext i
    simp [positionVar]
  rw [compose,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply,resolve_word,he]
  have hu : edgeSymbol (A.outerWord B q) ([] : List (Fin n × Fin (h+r))) *
      (((w.filterMap Sum.getLeft?).map (freeVar (A.edgeSet B)ᶜ.card)).prod *
        ((w.filterMap Sum.getRight?).map (shiftVar n)).prod) =
      edgeSymbol (A.outerWord B q ++ w.filterMap Sum.getRight?) (w.filterMap Sum.getLeft?) := by
    simp only [edgeSymbol,List.map_append,List.map_nil,List.prod_nil,one_mul,List.prod_append]
    ring
  rw [hu,edgeSymbol_eq,reduce_word]
  rfl

theorem surface_symbol (hg : A.Connected) (hd : D.Nonempty) (hm : 0 < m)
    (a : Probe n h t r s) (u : List (Fin m × Fin (h+r))) :
    Tendsto (surface D A u.get a.a) (𝓝[>] 0)
      (𝓝 (vertexFactor h * Graph.Defect.action a (symbol D A t hc u))) := by
  cases m with
  | zero => omega
  | succ m =>
    let d : Diagram h t r s := ⟨n,m,u.length,D,hd,A,hg,a.a,a.test,u.get⟩
    rw [symbol,dite_eq_left hg,dite_eq_left hd,map_smul,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (vertexFactor_ne h),one_mul]
    have hl := surface_limit d hc
    rw [d.collision_polynomial hc] at hl
    exact hl

theorem compose_limit (hg : A.Connected) (hd : D.Nonempty)
    (hn : B.Nonempty) (hp : B ≠ Finset.univ) (a : Probe n h t r s)
    (P : MvPolynomial (A.InsertionVar B (h+r)) ℂ) :
    Tendsto (fun L => Rim.contracted D A B q a.a L P) (𝓝[>] 0)
      (𝓝 (vertexFactor h * Graph.Defect.action a (compose D A B t hc q P))) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add,mul_add]
    exact hP.add hQ
  | monomial b c =>
    let w := (Finsupp.toMultiset b).toList
    have he (L : ℝ) : Rim.contracted D A B q a.a L (monomial b 1) =
        Rim.outerValue D A B q a.a L w := Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ b
    have hv := surface_symbol (outerMarks D B) (A.contract B) hc
      (A.connected_contract B hg hn) (outer_marked B hd) (outer_positive A B hg hn hp)
      (⟨_,a.test.partialJet (collapse B) (w.filterMap Sum.getLeft?)⟩ : Probe _ h t r s)
      (A.outerWord B q ++ w.filterMap Sum.getRight?)
    rw [Pairing.Defect.action_substitute] at hv
    rw [show monomial b c = c • monomial b (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one]]
    simp only [map_smul,he,smul_eq_mul]
    rw [← variablesOf_list,compose_word,mul_left_comm]
    exact hv.const_mul _

end HTProof.Pairing.Marked
end
