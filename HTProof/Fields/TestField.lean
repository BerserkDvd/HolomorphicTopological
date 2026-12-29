module

public import HTProof.Fields.CoefficientOrder
public import HTProof.Universal.SingleVertex
public import HTProof.Universal.VertexProduct

/-!
# Evaluation of the surviving letters

Layer F, for D2 and D3. Each component of a test field is a finite
sum of compactly supported scalar functions times a differential
monomial and a monomial in the odd test parameters. Keep an
independent position for every surviving letter until its
derivatives have acted. The assignment of positions need not be
surjective.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul
open scoped Classical

abbrev Directions (H T : ℕ) := Fin H ⊕ₗ Fin T

/-- A test field. The component of each letter is a finite sum over `J` of smooth functions with
compact support, times a monomial in the differentials and a monomial in the Grassmann parameters
`σ`. Together the two monomials have the parity of the letter. -/
structure TestField {ι : Type} (odd : ι → Bool) (H T : ℕ) (σ J : Type)
    [LinearOrder σ] where
  fn : ι → J → Space H T → ℂ
  smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fn i j)
  compact : ∀ i j, HasCompactSupport (fn i j)
  forms : ι → J → Finset (Directions H T)
  params : ι → J → Finset σ
  parity : ∀ i j, fn i j ≠ 0 →
    (-1 : ℂ)^((forms i j).card + (params i j).card) = (-1 : ℂ)^(odd i).toNat

namespace TestField

/-- The zero test field. -/
def zero {ι J σ : Type} [LinearOrder σ] {H T : ℕ} (odd : ι → Bool) : TestField odd H T σ J :=
  ⟨0,fun _ _ => contDiff_const,fun _ _ => HasCompactSupport.zero,fun _ _ => ∅,fun _ _ => ∅,
    fun _ _ hn => (hn rfl).elim⟩

variable {ι J σ : Type} [LinearOrder σ] {odd : ι → Bool} {H T k n : ℕ}
  (φ : TestField odd H T σ J) (a : Fin k → ι) (j : Fin k → J)

/-- The differential monomial at each letter, in the original order. -/
def differentials : Grassmann (PosDir k H T) :=
  orderedProduct fun i => Grassmann.monomial
    ((φ.forms (a i) (j i)).map
      ⟨fun t => toLex (i,t),fun _ _ h => congrArg (fun z : PosDir k H T => (ofLex z).2) h⟩)

/-- Move test parameters past subsequent differentials. -/
def coefficient [Fintype σ] : Grassmann σ :=
  collect (fun i => (φ.forms (a i) (j i)).card) (fun i => (φ.params (a i) (j i)).card)
    (fun i => Grassmann.monomial (φ.params (a i) (j i))) Finset.univ

def remainderForm (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) : TestForm n H T :=
  partialJet ρ l (separatedForm (fun i => φ.fn (a i) (j i)) (φ.differentials a j))

theorem remainder_test (hk : 0 < k) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    IsTestData (φ.remainderForm a j ρ l) :=
  vertexProduct_test _ _ hk (fun i => φ.smooth (a i) (j i))
    (fun i => φ.compact (a i) (j i)) ρ l

theorem remainder_perm (hk : 0 < k) (ρ : Fin k → Fin n)
    {l l' : List (Fin k × Fin H)} (he : l.Perm l') :
    φ.remainderForm a j ρ l = φ.remainderForm a j ρ l' := by
  have h := separated_test (fun i => φ.fn (a i) (j i)) (φ.differentials a j) hk
    (fun i => φ.smooth (a i) (j i)) (fun i => φ.compact (a i) (j i))
  funext x
  unfold remainderForm partialJet
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [positionWord_perm ⟨h.1 I,h.2.1 I⟩ he]

end TestField
end HTProof.Pairing
end
