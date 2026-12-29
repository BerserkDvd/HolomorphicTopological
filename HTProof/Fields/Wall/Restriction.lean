module

public import HTProof.Fields.DefectRestrict
public import HTProof.Fields.LetterSubstitution

/-!
# The restriction of local operators and of interactions to a wall

Layer F, for statement D13 of `SPEC.md`. For a wall of codimension one all holomorphic derivatives
are along the wall. So the restriction of a total derivative to the wall is a total derivative, and
the restriction of local operators (`restrictOp`) induces a restriction of interactions, that is, of
local operators modulo total derivatives and constants (`restrictClass`). It is injective: an
operator of the bulk is a total derivative, up to a constant, if and only if its restriction to the
wall is one (`restrictOp_class`).

Setting the independent wall fields to zero is a left inverse on both
operators and interactions. It gives the linear decomposition
`splitWallClass` of wall interactions. This concerns the vector spaces
of interactions before imposing any equation on the couplings. If there
are no independent wall fields, `restrictClassEquiv` identifies these spaces.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator Operator.PairingData

variable {ι κ : Type} {h t : ℕ} (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)

/-- **The restriction to the wall** of an interaction of the bulk. -/
def restrictClass : In G.odd (h+0) →ₗ[ℂ] Local G.odd A 0 :=
  descendAlg (H := h) (odd := G.odd) (odd' := (theory G.odd A 0).odd) (restrictOp G A)
    fun a x => restrictOp_derivative G A a x

theorem restrictClass_class (x : Alg G.odd (h+0)) : restrictClass G A (G.localClass x) =
    (theory G.odd A 0).localClass (restrictOp G A x) :=
  descendAlg_class (H := h) (F := G) (G := theory G.odd A 0) (restrictOp G A)
    (fun a x => restrictOp_derivative G A a x) x

/-- The restriction to the wall replaces the letters `φ^i` by their restrictions. -/
theorem restrictOp_letters (x : Alg G.odd (h+0)) : restrictOp G A x =
    mapLetters (odd := G.odd) (odd' := (theory G.odd A 0).odd) (H := h) (f := fun i => .inl (i, 0))
      (fun _ => rfl) x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes]; exact (AlgHom.commutes _ z).symm
  | j i p =>
    rw [restrictOp_jet, Subsingleton.elim (p ∘ Fin.natAdd h) 0]
    exact (mapLetters_jet (odd := G.odd) (odd' := (theory G.odd A 0).odd) (H := h)
      (f := fun i => .inl (i, 0)) (fun _ => rfl) i p).symm
  | mul x y hx hy => rw [map_mul, hx, hy]; exact (map_mul _ x y).symm
  | add x y hx hy => rw [map_add, hx, hy]; exact (map_add _ x y).symm

/-- An operator of the bulk is a total derivative, up to a constant, if and only if its restriction
to the wall is one. -/
theorem restrictOp_class (x : Alg G.odd (h+0)) :
    (theory G.odd A 0).localClass (restrictOp G A x) = 0 ↔ G.localClass x = 0 := by
  rw [restrictOp_letters]
  exact mapLetters_class (G := G) (G' := theory G.odd A 0) (f := fun i => .inl (i, 0))
    (fun _ => rfl) fun i j h => (Prod.ext_iff.mp (Sum.inl.inj h)).1

/-- Set all independent wall fields to zero and retain the restricted bulk fields.
For a topological normal direction there is no normal holomorphic jet index. -/
def forgetWallOp : Alg (theory G.odd A 0).odd h →ₐ[ℂ] Alg G.odd (h+0) :=
  dropLetters (H := h) (odd := G.odd) (odd' := (theory G.odd A 0).odd)
    (f := fun i => .inl (i, 0)) (fun _ => rfl)
    (fun _ _ e => (Prod.ext_iff.mp (Sum.inl.inj e)).1)

theorem forgetWallOp_field (i : κ) (p : Fin h → ℕ) :
    forgetWallOp G A (jet (theory G.odd A 0).odd (.inr i) p) = 0 := by
  apply dropLetters_other
  rintro ⟨j, h⟩
  cases h

theorem forgetWallOp_derivative (a : Fin h) (x : Alg (theory G.odd A 0).odd h) :
    forgetWallOp G A ((derivatives _ h).D a x) =
      (derivatives G.odd h).D a (forgetWallOp G A x) :=
  dropLetters_derivative _ _ _ _

theorem forgetWallOp_restrict (x : Alg G.odd (h+0)) :
    forgetWallOp G A (restrictOp G A x) = x := by
  rw [restrictOp_letters]
  exact dropLetters_map _ _ _

/-- Forgetting the wall fields descends through constants and total derivatives. -/
def forgetWallClass : Local G.odd A 0 →ₗ[ℂ] In G.odd (h+0) :=
  descendAlg (H := h) (odd := (theory G.odd A 0).odd) (odd' := G.odd)
    (forgetWallOp G A) (forgetWallOp_derivative G A)

theorem forgetWallClass_class (x : Alg (theory G.odd A 0).odd h) :
    forgetWallClass G A ((theory G.odd A 0).localClass x) = G.localClass (forgetWallOp G A x) :=
  descendAlg_class (H := h) (F := theory G.odd A 0) (G := G)
    (forgetWallOp G A) (forgetWallOp_derivative G A) x

theorem forgetWallClass_restrict (x : In G.odd (h+0)) :
    forgetWallClass G A (restrictClass G A x) = x := by
  obtain ⟨y, rfl⟩ := G.localClass_surjective x
  rw [restrictClass_class, forgetWallClass_class, forgetWallOp_restrict]

theorem restrictClass_injective : Function.Injective (restrictClass G A) :=
  Function.LeftInverse.injective (forgetWallClass_restrict G A)

/-- The space of wall interactions splits into interactions from the bulk and
classes vanishing when the wall fields are set to zero. This splitting is linear. -/
def splitWallClass : Local G.odd A 0 ≃ₗ[ℂ] In G.odd (h+0) × LinearMap.ker (forgetWallClass G A) where
  toFun x := (forgetWallClass G A x,
    ⟨x - restrictClass G A (forgetWallClass G A x), LinearMap.mem_ker.mpr (by
      rw [map_sub, forgetWallClass_restrict, sub_self])⟩)
  invFun p := p.2.val + restrictClass G A p.1
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨x, y⟩
    have hy : forgetWallClass G A y.val = 0 := y.prop
    apply Prod.ext
    · change forgetWallClass G A (y.val + restrictClass G A x) = x
      rw [map_add, hy, forgetWallClass_restrict, zero_add]
    · apply Subtype.ext
      change y.val + restrictClass G A x -
        restrictClass G A (forgetWallClass G A (y.val + restrictClass G A x)) = y.val
      rw [map_add, hy, forgetWallClass_restrict, zero_add, add_sub_cancel_right]
  map_add' x y := by
    apply Prod.ext (map_add _ _ _)
    apply Subtype.ext
    change x + y - restrictClass G A (forgetWallClass G A (x + y)) =
      (x - restrictClass G A (forgetWallClass G A x)) + (y - restrictClass G A (forgetWallClass G A y))
    rw [map_add, map_add, add_sub_add_comm]
  map_smul' c x := by
    apply Prod.ext (map_smul _ _ _)
    apply Subtype.ext
    change c • x - restrictClass G A (forgetWallClass G A (c • x)) =
      c • (x - restrictClass G A (forgetWallClass G A x))
    rw [map_smul, map_smul, smul_sub]

theorem splitWallClass_fst (x : Local G.odd A 0) :
    (splitWallClass G A x).1 = forgetWallClass G A x := rfl

theorem splitWallClass_restrict (x : In G.odd (h+0)) :
    splitWallClass G A (restrictClass G A x) = (x, 0) := by
  apply Prod.ext (forgetWallClass_restrict G A x)
  apply Subtype.ext
  change restrictClass G A x - restrictClass G A (forgetWallClass G A (restrictClass G A x)) = 0
  rw [forgetWallClass_restrict, sub_self]

/-- Without independent wall fields every wall operator is a restriction.
This uses that the normal direction is topological. -/
theorem restrictOp_forgetWallOp [IsEmpty κ] (x : Alg (theory G.odd A 0).odd h) :
    restrictOp G A (forgetWallOp G A x) = x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rcases i with ⟨i, n⟩ | k
    · have hn : n = 0 := Subsingleton.elim _ _
      subst n
      have hj : restrictOp G A (jet G.odd i p) =
          jet (theory G.odd A 0).odd (.inl (i, 0)) p := by
        rw [restrictOp_letters]
        exact mapLetters_jet (odd := G.odd) (odd' := (theory G.odd A 0).odd)
          (H := h) (f := fun j => .inl (j, 0)) (fun _ => rfl) i p
      rw [← hj, forgetWallOp_restrict]
    · exact isEmptyElim k
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem restrictClass_forgetWallClass [IsEmpty κ] (x : Local G.odd A 0) :
    restrictClass G A (forgetWallClass G A x) = x := by
  obtain ⟨y, rfl⟩ := (theory G.odd A 0).localClass_surjective x
  rw [forgetWallClass_class, restrictClass_class, restrictOp_forgetWallOp]

/-- For a wall with no independent fields the two spaces of densities modulo
constants and total holomorphic derivatives are canonically isomorphic. -/
def restrictClassEquiv [IsEmpty κ] : In G.odd (h+0) ≃ₗ[ℂ] Local G.odd A 0 where
  toLinearMap := restrictClass G A
  invFun := forgetWallClass G A
  left_inv := forgetWallClass_restrict G A
  right_inv := restrictClass_forgetWallClass G A

end HTProof.Pairing.Defect.Intrinsic.Wall
end
