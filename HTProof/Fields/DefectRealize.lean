module

public import HTProof.Fields.DefectDifferentials
public import HTProof.Fields.TensorMonomials
public import HTProof.Fields.DefectWick

/-!
# Polynomials in the momenta of bulk fields as interactions on the defect

Layer F, for the statements F3 and D3 of `SPEC.md` with a defect (section 7). Let `x 0, …, x (k-1)`
be bulk fields at one point of the defect. A monomial in their momenta, with `h+r` holomorphic
directions for each field, stands for a product of derivatives `∂^p φ_i` of these fields. The normal
part of the exponents gives the letters of the defect, and the other part gives derivatives of these
letters along the defect (`packed`). So every polynomial `P` in the momenta defines an interaction
on the defect (`realize`).

* `lift_packed`: written as a word of bulk fields, the word `packed x d` is the product of the
  derivatives of the fields `x i` with the exponents `d`.
* `integral_realize`: the integral of the interaction of `P` on a test field of the bulk is the
  integral over the defect of `P`, acting on the product of the letters. In `realize` there is a
  power of `π`, because `integral` has the normalization of `dvol` and `Graph.Defect.action` has
  not.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect Operator MvPolynomial
open scoped Classical
variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {odd : ι → Bool}
  {k h t r s : ℕ}

/-- The exponents of the letter `i` in the normal directions, for a monomial in the momenta of `k`
letters. -/
def normalIndex (d : Fin k × Fin (h+r) →₀ ℕ) (i : Fin k) (b : Fin r) := d (i,Fin.natAdd h b)

/-- The exponents in the directions along the defect, for a monomial in the momenta of `k`
letters. -/
def tangentIndex (d : Fin k × Fin (h+r) →₀ ℕ) : Fin k × Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun ia => d (ia.1,Fin.castAdd r ia.2))

variable (x : Fin k → ι) (hk : 0 < k) (d : Fin k × Fin (h+r) →₀ ℕ)

/-- **The word on the defect of a monomial in the momenta** with the exponents `d`. The `i`-th
letter has the bulk field `x i` and the normal derivatives given by `d`, and its derivatives along
the defect are given by the other exponents. -/
def packed : JetWord (Jet ι r) h where
  len := k
  pos := hk
  label := jetLabels x (normalIndex d)
  jet := separate (tangentIndex d)

/-- The word of bulk fields for `packed x d` consists of the fields `x i` with the derivatives given
by `d`. -/
theorem lift_packed : liftWord (packed x hk d) =
    (⟨k,hk,x,separate d⟩ : JetWord ι (h+r)) := by
  have he : (liftWord (packed x hk d)).jet = separate d := by
    funext i
    change rename (Fin.castAdd r) (separate (tangentIndex d) i) *
      (∏ a, MvPolynomial.X (Fin.natAdd h a) ^ normalIndex d i a) = separate d i
    unfold separate
    rw [Fin.prod_univ_add,map_prod]
    simp only [map_pow,rename_X]
    rfl
  exact congrArg (fun u => (⟨k,hk,x,u⟩ : JetWord ι (h+r))) he

variable (φ : TestField odd (h+r) (t+s) σ J) (j : Fin k → J)

omit [Fintype σ] [Fintype J] in
/-- If the components at the letters contain no normal differential, the product of the derivatives
of their functions at a point of the defect is the one for the restricted test field. -/
theorem letter_product (ha : Tangential h t r s φ x j) (z : Space h t) :
    multiProduct (fun i => φ.fn (x i) (j i)) d (embedPoint r s z) =
      multiProduct (fun i => (restrict odd h t r s φ).fn
        (jetLabels x (normalIndex d) i) (j i)) (tangentIndex d) z := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [restrict,jetLabels,ite_eq_left (ha i)]
  exact jet_trace (φ.smooth (x i) (j i)) (fun a => d (i,a)) z

omit [Fintype J] in
/-- The action of a monomial in the momenta on one component of the test field at each letter is
`π^h` times the integral over the defect of the derivatives along the defect of the same components
of the restricted test field. -/
theorem letter_component :
    Graph.Defect.action (letters φ x hk j) (monomial d 1) • φ.coefficient x j =
      (vertexFactor h)⁻¹ •
        (vertexJet ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j)
          (monomial (tangentIndex d) 1) •
          (restrict odd h t r s φ).coefficient (jetLabels x (normalIndex d)) j) := by
  let y := jetLabels x (normalIndex d)
  let ψ := restrict odd h t r s φ
  have he := mixed_separated (fun i => φ.fn (x i) (j i))
    (fun i => φ.smooth _ _) (fun i => φ.compact _ _) (φ.differentials x j) hk d
  change Graph.Defect.action (letters φ x hk j) (monomial d 1) = _ at he
  rw [he]
  by_cases ha : Tangential h t r s φ x j
  · have hv := vertex_separated (fun i => ψ.fn (y i) (j i))
      (fun i => ψ.smooth _ _) (fun i => ψ.compact _ _) (ψ.differentials y j) (tangentIndex d)
    change vertexJet (ψ.separated y j) (monomial (tangentIndex d) 1) = _ at hv
    change _ = (vertexFactor h)⁻¹ •
      (vertexJet (ψ.separated y j) (monomial (tangentIndex d) 1) • ψ.coefficient y j)
    rw [hv,params_eq φ x j (normalIndex d) ha,smul_smul,← mul_assoc,inv_mul_cancel₀ (vertexFactor_ne h),
      one_mul]
    simp only [letter_product x d φ j ha,trace_eq φ x j (normalIndex d) ha]
    rfl
  · rw [trace_zero φ x j ha]
    unfold Tangential at ha
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    have hz : ψ.fn (y i) (j i) = 0 := by
      simp only [ψ,y,jetLabels,restrict,hi,ite_false]
    have he' := ψ.separated_zero y j i hz
    have hr := ψ.separated_regular y hk j
    rw [he'] at hr
    have hv := vertexJet_move (Equiv.refl _) hr 0 (by simpa using hr)
      (monomial (tangentIndex d) 1)
    have hh : Prod.map (⇑(Equiv.refl (Fin k))) (id : Fin h → Fin h) = id := rfl
    simp only [zero_smul,zero_mul,hh,rename_id,AlgHom.id_apply] at hv
    change _ = (vertexFactor h)⁻¹ •
      (vertexJet (ψ.separated y j) (monomial (tangentIndex d) 1) • ψ.coefficient y j)
    rw [he',hv]
    simp

/-- The action of a monomial in the momenta on the product of the letters is `π^h` times the
integral over the defect of the word `packed x d`. -/
theorem letter_monomial :
    (∑ j : Fin k → J, Graph.Defect.action (letters φ x hk j) (monomial d 1) • φ.coefficient x j) =
      (vertexFactor h)⁻¹ • integral odd h t r s φ ((labels odd h t r).wordClass (packed x hk d)) := by
  rw [integral_word,TestField.integrateWord_eq]
  change _ = (vertexFactor h)⁻¹ • (restrict odd h t r s φ).integrateJets
    (jetLabels x (normalIndex d)) (tensorJets (separate (tangentIndex d)))
  rw [tensor_separate,TestField.integrateJets_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => letter_component x hk d φ j

/-- **The interaction on the defect of a polynomial in the momenta** of the bulk fields
`x 0, …, x (k-1)`: the linear map which takes the monomial with the exponents `d` to `π^h` times the
class of the word `packed x d`. The factor `π^h` is the inverse of `vertexFactor h`. -/
def realize (odd : ι → Bool) (h t r : ℕ) (x : Fin k → ι) (hk : 0 < k) :
    Momenta k h r →ₗ[ℂ] Local odd h r :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    (vertexFactor h)⁻¹ • (labels odd h t r).wordClass (packed x hk d)

/-- The interaction of the monomial with the exponents `d` is `π^h` times the class of the word
`packed x d`. -/
theorem realize_monomial :
    realize odd h t r x hk (monomial d 1) =
      (vertexFactor h)⁻¹ • (labels odd h t r).wordClass (packed x hk d) :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

/-- **The integral of the interaction of `P`** on a test field of the bulk is the integral over the
defect of the polynomial `P`, acting on the product of the letters `x i`. -/
theorem integral_realize (P : Momenta k h r) :
    integral odd h t r s φ (realize odd h t r x hk P) =
      ∑ j : Fin k → J, Graph.Defect.action (letters φ x hk j) P • φ.coefficient x j := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => simp only [map_add,hp,hq,add_smul,Finset.sum_add_distrib]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,realize_monomial]
    erw [map_smul (integral odd h t r s φ),← letter_monomial x hk d φ,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,smul_smul]

end HTProof.Pairing.Defect
end
