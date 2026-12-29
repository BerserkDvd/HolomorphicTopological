module

public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.DefectWick

/-!
# The test fields and the words of the defect in terms of the bulk

Layer F, for statement D8 of `SPEC.md`, section 7. The integral of a graph with vertices in the bulk
and on the defect is defined with a test form on the bulk. So the test fields and the words of the
defect are written in terms of the bulk, for the fields `ι ⊕ κ` of the bulk and of the defect.

* `ambientTest G A φ ψ` has the components of `φ` for the fields of the bulk, and for the fields of
  the defect extensions of the components of `ψ` to the bulk with compact support. Near the defect
  these do not depend on the normal directions. So their normal derivatives are zero on the defect
  (`trace_intrinsic`).
* `trace_test`: for the letters on the defect the restrictions of `ambientTest G A φ ψ` are the
  components of `test G.odd A φ ψ`.
* `bulkWord` and `defectWord` turn the words of the bulk and the words on the defect into words of
  the fields `ι ⊕ κ` with holomorphic derivatives in all `h+r` directions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- The test field on the bulk for the fields of the bulk and of the defect together. The components
of `ψ` are extended to the bulk with a cutoff function which is one near the defect. -/
def ambientTest : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J where
  fn := Sum.elim φ.fn fun i j => Normal.extend 0 (ψ.fn i j) ∘ split h t r s
  smooth := by
    rintro (i|i) j
    · exact φ.smooth i j
    · exact (Normal.extend_smooth _ (ψ.smooth i j)).comp (split h t r s).contDiff
  compact := by
    rintro (i|i) j
    · exact φ.compact i j
    · exact (Normal.extend_compact _ (ψ.compact i j)).comp_isClosedEmbedding
        (split h t r s).toHomeomorph.isClosedEmbedding
  forms := Sum.elim φ.forms fun i j => (ψ.forms i j).map (tangent h t r s)
  params := Sum.elim φ.params ψ.params
  parity := by
    rintro (i|i) j hn
    · exact φ.parity i j hn
    · simp only [Sum.elim_inr,Finset.card_map]
      apply ψ.parity i j
      intro hz
      apply hn
      funext x
      simp [hz,Normal.extend,Normal.term]

/-- A letter on the defect as a letter of the fields `ι ⊕ κ` with normal derivatives. A field of the
defect gets no normal derivatives. -/
def asJet : Label ι κ r → Jet (ι ⊕ κ) r
  | .inl (i,b) => (.inl i,b)
  | .inr i => (.inr i,0)

/-- On the defect the extension of `ψ` is `ψ`, and its normal derivatives are zero. -/
theorem trace_intrinsic (i : κ) (p : Fin r → ℕ) (j : J) :
    (restrict _ h t r s (ambientTest G A φ ψ)).fn (.inr i,p) j =
      if 0 = p then ψ.fn i j else 0 := by
  have hi : (⇑(split h t r s) ∘ ⇑(split h t r s).symm) = id := by
    funext x
    exact (split h t r s).apply_symm_apply _
  simp only [restrict,ambientTest,Sum.elim_inr,Set.mem_range_self,↓reduceIte,
    Function.comp_assoc,hi,Function.comp_id,Normal.trace_extend _ _ (ψ.smooth i j)]

/-- **The extended test field has the right restriction.** For every letter on the defect the
function, the differentials and the Grassmann parameters of the restriction of `ambientTest` are
those of `test`. -/
theorem trace_test (i : Label ι κ r) (j : J) :
    let F := restrict _ h t r s (ambientTest G A φ ψ)
    let T := test G.odd A φ ψ
    F.fn (asJet i) j = T.fn i j ∧ F.forms (asJet i) j = T.forms i j ∧
      F.params (asJet i) j = T.params i j := by
  rcases i with ⟨i,b⟩|i
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨?_,pull_map _,rfl⟩
    exact (trace_intrinsic G A φ ψ i 0 j).trans (ite_eq_left rfl)

/-- A word of the bulk as a word of the fields of the bulk and of the defect together. -/
def bulkWord (κ : Type) (x : JetWord ι (h+r)) : JetWord (ι ⊕ κ) (h+r) :=
  ⟨x.len,x.pos,Sum.inl ∘ x.label,x.jet⟩

/-- A word on the defect as a word of the fields of the bulk and of the defect together. The normal
derivatives of a letter become part of its polynomial in the derivatives. -/
def defectWord (x : JetWord (Label ι κ r) h) : JetWord (ι ⊕ κ) (h+r) :=
  liftWord ⟨x.len,x.pos,asJet ∘ x.label,x.jet⟩

end HTProof.Pairing.Defect.Intrinsic
end
