module

public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.DefectWick

/-!
# Ambient representatives for tests with intrinsic fields

Section 7, F3 and D2. Extend an intrinsic test with a compact cutoff
constant near the zero section. Its zeroth normal trace recovers the
test and every higher normal trace vanishes.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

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

def asJet : Label ι κ r → Jet (ι ⊕ κ) r
  | .inl (i,b) => (.inl i,b)
  | .inr i => (.inr i,0)

theorem trace_intrinsic (i : κ) (p : Fin r → ℕ) (j : J) :
    (restrict _ h t r s (ambientTest G A φ ψ)).fn (.inr i,p) j =
      if 0 = p then ψ.fn i j else 0 := by
  have hi : (⇑(split h t r s) ∘ ⇑(split h t r s).symm) = id := by
    funext x
    exact (split h t r s).apply_symm_apply _
  simp only [restrict,ambientTest,Sum.elim_inr,Set.mem_range_self,↓reduceIte,
    Function.comp_assoc,hi,Function.comp_id,Normal.trace_extend _ _ (ψ.smooth i j)]

theorem trace_test (i : Label ι κ r) (j : J) :
    let F := restrict _ h t r s (ambientTest G A φ ψ)
    let T := test G.odd A φ ψ
    F.fn (asJet i) j = T.fn i j ∧ F.forms (asJet i) j = T.forms i j ∧
      F.params (asJet i) j = T.params i j := by
  rcases i with ⟨i,b⟩|i
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨?_,pull_map _,rfl⟩
    exact (trace_intrinsic G A φ ψ i 0 j).trans (ite_eq_left rfl)

def bulkWord (κ : Type) (x : JetWord ι (h+r)) : JetWord (ι ⊕ κ) (h+r) :=
  ⟨x.len,x.pos,Sum.inl ∘ x.label,x.jet⟩

def defectWord (x : JetWord (Label ι κ r) h) : JetWord (ι ⊕ κ) (h+r) :=
  liftWord ⟨x.len,x.pos,asJet ∘ x.label,x.jet⟩

end HTProof.Pairing.Defect.Intrinsic
end
