module

public import HTProof.Fields.TestField

/-!
# Ordered products of forms

Layer F, for statement D8 of `SPEC.md`, section 7. The test form of a word is the ordered product of
one form for every letter. Such products (`wedgeList`) have differentiable coefficients if the
factors have (`wedgeList_diff`), and they are compatible with the map which identifies the positions
of the letters at the same vertex (`ordered_pull`). The differential of a test field is taken in the
directions `∂/∂x̄_a` and `∂/∂x_b` of the space of one position (`TestField.sourceFrame`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph
open scoped Classical

set_option maxHeartbeats 1200000

variable {H T k n : ℕ}

/-- The ordered product of the forms `A i`. -/
def wedgeList (A : Fin k → TestForm n H T) : TestForm n H T :=
  fun x => orderedProduct (fun i => A i x)

/-- An ordered product of forms with differentiable coefficients has differentiable coefficients. -/
theorem wedgeList_diff (A : Fin k → TestForm n H T) (x : Fin n → Space H T)
    (ha : ∀ i, Form.DiffAt (A i) x) : Form.DiffAt (wedgeList A) x := by
  induction k with
  | zero => exact Form.diffAt_const 1 x
  | succ k ih => exact Form.diffAt_mul (ha 0) (ih (fun i => A i.succ) (fun i => ha i.succ))

/-- The identification of the positions by `ρ` commutes with ordered products, also with a numerical
factor for each form. -/
theorem ordered_pull (ρ : Fin k → Fin n) {m : ℕ}
    (D : Fin m → Grassmann (PosDir k H T)) (f : Fin m → ℂ) :
    (∏ i, f i) • partialPull ρ (orderedProduct D) =
      orderedProduct (fun i => f i • partialPull ρ (D i)) := by
  induction m with
  | zero => simp [orderedProduct]
  | succ m ih =>
    rw [Fin.prod_univ_succ,orderedProduct,orderedProduct,map_mul,
      smul_mul_assoc,← ih (fun i => D i.succ) (fun i => f i.succ),mul_smul_comm,mul_smul]

end HTProof.Pairing

namespace HTProof.Pairing.TestField

open Graph
open scoped Classical

set_option maxHeartbeats 1000000

variable {H T : ℕ}

/-- **The directions of the differential on the space of one position**: `∂/∂x̄_a` for the
holomorphic and `∂/∂x_b` for the topological directions. -/
def sourceFrame (H T : ℕ) : Frame (Space H T) (Directions H T) where
  re t := ((frame H T).re (Sum.inlₗ t)).1
  im t := ((frame H T).im (Sum.inlₗ t)).1

end HTProof.Pairing.TestField

end
