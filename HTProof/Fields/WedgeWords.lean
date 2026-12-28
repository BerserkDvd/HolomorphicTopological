module

public import HTProof.Fields.TestField

/-!
# Ordered products of generators in the terms of a test field

Layer F. The frame of the space of a vertex, and products of odd generators in the order of a list,
for the differential of the test fields at the letters of a word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Graph
open scoped Classical

set_option maxHeartbeats 1200000

variable {H T k n : ℕ}

def wedgeList (A : Fin k → TestForm n H T) : TestForm n H T :=
  fun x => orderedProduct (fun i => A i x)

theorem wedgeList_diff (A : Fin k → TestForm n H T) (x : Fin n → Space H T)
    (ha : ∀ i, Form.DiffAt (A i) x) : Form.DiffAt (wedgeList A) x := by
  induction k with
  | zero => exact Form.diffAt_const 1 x
  | succ k ih => exact Form.diffAt_mul (ha 0) (ih (fun i => A i.succ) (fun i => ha i.succ))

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

open Graph TestIntegral
open scoped Classical

set_option maxHeartbeats 1000000

variable {H T : ℕ}

def sourceFrame (H T : ℕ) : Frame (Space H T) (Directions H T) where
  re t := ((frame H T).re (Sum.inlₗ t)).1
  im t := ((frame H T).im (Sum.inlₗ t)).1

end HTProof.Pairing.TestField

end
