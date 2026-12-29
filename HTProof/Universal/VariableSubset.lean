module

public import HTProof.Universal.GraphCollisionAction

/-!
# Polynomials in a subset of the variables

Layer U, for statement D8 of `SPEC.md`, section 7. No field appears here. `permitted p` is the space
of the complex polynomials in the variables `X i` with `p i`. It contains one and these variables
and is closed under products (`one_mem`, `var_mem`, `mul_mem`, `product_mem`). `map_mem`: a morphism
of algebras which maps the variables `X i` with `p i` into `permitted q` maps `permitted p` into
`permitted q`.

In `IntrinsicValidInputs.lean` the permitted variables are the derivatives of the letters, without
the normal derivatives of the fields of the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.VariableSubset
open scoped Classical
set_option maxHeartbeats 120000
open MvPolynomial Graph
variable {α β : Type} (p : α → Prop) (q : β → Prop)

/-- The span of the products of the variables `X i` with `p i`, that is, the polynomials in these
variables. -/
def permitted : Submodule ℂ (MvPolynomial α ℂ) :=
  Submodule.span ℂ {P | ∃ l : List α, (∀ x ∈ l, p x) ∧ P = variablesOf l}

/-- A variable `X i` with `p i` is permitted. -/
theorem var_mem (i : α) (hi : p i) : X i ∈ permitted p := by
  exact Submodule.subset_span ⟨[i],by simpa using hi,by simp [variablesOf]⟩

/-- The polynomial one is permitted. -/
theorem one_mem : (1 : MvPolynomial α ℂ) ∈ permitted p :=
  Submodule.subset_span ⟨[],by simp,by simp [variablesOf]⟩

/-- The product of two permitted polynomials is permitted. -/
theorem mul_mem {P Q : MvPolynomial α ℂ} (hP : P ∈ permitted p) (hQ : Q ∈ permitted p) :
    P * Q ∈ permitted p := by
  unfold permitted at hP hQ
  induction hP using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    induction hQ using Submodule.span_induction with
    | mem Q hq =>
      obtain ⟨w,hw,rfl⟩ := hq
      exact Submodule.subset_span ⟨v ++ w,fun i hi =>
        (List.mem_append.mp hi).elim (hv i) (hw i),by simp [variablesOf]⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- A finite product of permitted polynomials is permitted. -/
theorem product_mem {ι : Type} (u : Finset ι) {f : ι → MvPolynomial α ℂ}
    (hf : ∀ i ∈ u, f i ∈ permitted p) : ∏ i ∈ u, f i ∈ permitted p := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem p
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_mem p (hf _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **A morphism of algebras which maps the permitted variables to permitted polynomials** maps all
permitted polynomials to permitted ones. -/
theorem map_mem (F : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial β ℂ)
    (hF : ∀ i, p i → F (X i) ∈ permitted q) {P : MvPolynomial α ℂ} (hP : P ∈ permitted p) :
    F P ∈ permitted q := by
  unfold permitted at hP
  induction hP using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    induction v with
    | nil => simpa [variablesOf] using one_mem q
    | cons i l ih =>
      rw [variablesOf,List.map_cons,List.prod_cons,map_mul]
      exact mul_mem q (hF _ (hv i (by simp))) (ih fun j hj => hv j (by simp [hj]))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- If every variable is permitted, every polynomial is. -/
theorem any_mem (P : MvPolynomial α ℂ) : P ∈ permitted (fun _ => True) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => exact Submodule.add_mem _ hp hq
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,fun _ _ => trivial,rfl⟩)

end HTProof.VariableSubset
end
