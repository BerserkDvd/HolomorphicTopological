module

public import HTProof.Fields.IntrinsicLift
public import HTProof.Fields.DefectRealize

/-!
# Polynomials in the derivatives of letters as interactions on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The letters are fields of the bulk, with labels
in `ι`, and fields of the defect, with labels in `κ`. A field of the bulk can have derivatives in
all directions of `ℂ^(h+r)`. A field of the defect has only derivatives along the defect, in the
directions of `ℂ^h`.

* `realize` maps a polynomial in the derivatives of given letters to an interaction on the defect. A
  monomial is mapped to zero if a field of the defect has a normal derivative in it.
* `integral_realize`: the integral of this interaction over the defect is given by the same
  derivatives of the test functions. Here the test functions of the fields of the defect are
  extended to the bulk (`ambientTest`). Near the defect the extension is constant in the normal
  directions, so its normal derivatives are zero on the defect (`invalid_zero`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Graph Graph.Defect Operator MvPolynomial
variable {ι κ σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {k h t r s : ℕ}

/-- The letter on the defect which belongs to a field with normal derivatives. A field of the bulk
keeps its normal derivatives. For a field of the defect they are dropped. -/
def project : Jet (ι ⊕ κ) r → Label ι κ r
  | (.inl i,b) => .inl (i,b)
  | (.inr i,_) => .inr i

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (w : JetWord (Jet (ι ⊕ κ) r) h)

/-- **The interaction on the defect of a word** in fields of the bulk and of the defect with normal
derivatives. It is zero if a field of the defect has a normal derivative. -/
def projectWord (odd : ι → Bool) : Local odd A r :=
  if ∀ i, asJet (project (w.label i)) = w.label i then
    (theory odd A r).wordClass ⟨w.len,w.pos,project ∘ w.label,w.jet⟩
  else 0

omit [Fintype σ] [Fintype J] in
/-- If a field of the defect has a normal derivative, the test function of this letter is zero on
the defect. -/
theorem invalid_zero (a : Jet (ι ⊕ κ) r) (ha : asJet (project a) ≠ a) (j : J) :
    (restrict _ h t r s (ambientTest G A φ ψ)).fn a j = 0 := by
  rcases a with ⟨i|i,b⟩
  · exact (ha rfl).elim
  · rw [trace_intrinsic,ite_eq_right]
    exact fun hb => ha (by subst b; rfl)

/-- The integral of the interaction `projectWord` over the defect is the integral of the word for
the restriction of the extended test fields to the defect. -/
theorem integral_project :
    integral G.odd A φ ψ (projectWord A w G.odd) =
      (restrict _ h t r s (ambientTest G A φ ψ)).integrateWord w := by
  let F := restrict _ h t r s (ambientTest G A φ ψ)
  let T := test G.odd A φ ψ
  rw [projectWord,TestField.integrateWord_eq,TestField.integrateJets_apply]
  split
  · rename_i hv
    rw [integral,PairingData.integratedClass_word,TestField.integrateWord_eq,
      TestField.integrateJets_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he (i : Fin w.len) := trace_test G A φ ψ (project (w.label i)) (j i)
    simp only [hv] at he
    simp only [TestField.separated,TestField.differentials,TestField.coefficient,
      Function.comp_apply,fun i => (he i).1,fun i => (he i).2.1,fun i => (he i).2.2]
  · rename_i hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [map_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz := F.separated_zero w.label j i (invalid_zero G A φ ψ _ hi _)
    have ha := F.separated_regular w.label w.pos j
    rw [hz] at ha
    have he := vertexJet_move (Equiv.refl _) ha 0 (by simpa using ha) (tensorJets w.jet)
    have hh : Prod.map (⇑(Equiv.refl (Fin w.len))) (id : Fin h → Fin h) = id := rfl
    simp only [zero_smul,zero_mul,hh,rename_id,AlgHom.id_apply] at he
    rw [hz,he,zero_smul]

variable (x : Fin k → ι ⊕ κ) (hk : 0 < k)

/-- **A polynomial in the derivatives of the letters `x i` as an interaction on the defect.** A
monomial gives the class of the product of the letters with these derivatives, or zero if a field of
the defect has a normal derivative. The factor `vertexFactor h = π^(-h)` of the integral over the
defect is divided out. -/
def realize (odd : ι → Bool) : Momenta k h r →ₗ[ℂ] Local odd A r :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    (vertexFactor h)⁻¹ • projectWord A (packed x hk d) odd

/-- The interaction of a monomial. -/
theorem realize_monomial (odd : ι → Bool) (d : Fin k × Fin (h+r) →₀ ℕ) :
    realize A x hk odd (monomial d 1) =
      (vertexFactor h)⁻¹ • projectWord A (packed x hk d) odd :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

/-- **The integral of the interaction of a polynomial** `P` over the defect: the derivatives in `P`
act on the test functions of the letters, at coinciding points of the defect. The sum runs over the
components of the test fields. -/
theorem integral_realize (P : Momenta k h r) :
    integral G.odd A φ ψ (realize A x hk G.odd P) =
      ∑ j : Fin k → J, Graph.Defect.action (letters (ambientTest G A φ ψ) x hk j) P •
        (ambientTest G A φ ψ).coefficient x j := by
  rw [← Defect.integral_realize]
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,map_smul,realize_monomial,Defect.realize_monomial,
      map_smul,integral_project]
    erw [map_smul (Defect.integral _ h t r s (ambientTest G A φ ψ)),Defect.integral_word]

end HTProof.Pairing.Defect.Intrinsic
end
