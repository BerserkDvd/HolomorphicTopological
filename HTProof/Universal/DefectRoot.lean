module

public import HTProof.Analysis.TopCut
public import HTProof.Universal.DefectLine

/-!
# The volume form in the relative positions and the times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). If all vertices of a graph are
at the same point, the differentials of their positions in one direction are equal. The common point
can move in the directions `Root`: those along the defect if some vertex lies on the defect, and all
directions of the bulk otherwise. The homomorphism `rootPull` is the pull-back of forms to these
configurations at constant Schwinger times. It maps the differentials of the times to zero.

The form `relativeVolume` is dual to `rootPull`. A constant test form `a` defines the functional
`pairing` on forms, the top coefficient of the product with `a`, up to signs. Its value on
`relativeVolume` is the top coefficient of the pull-back of `a` (`relative_pair`). So
`relativeVolume` plays the role of the volume form in the relative positions and in the times. It is
annihilated by the differentials of all times (`relative_clock`). It does not depend on the edges of
the graph, but only on their number and on the vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ}
  (D : Finset (Fin n))

/-- The directions in which the common point of all vertices can move: the directions along the
defect if some vertex lies on the defect, and all directions of the bulk otherwise. -/
def Live (h t r s : ℕ) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :=
  D.Nonempty → ∀ i, a ≠ normal h t r s i

/-- The type of the directions in which the common point of all vertices can move. -/
abbrev Root (h t r s : ℕ) := {a // Live D h t r s a}

/-- The image of the differential `j` under the pull-back to a common point of the vertices. The
differential of a position is mapped to the differential of the common point in the same direction,
and the differential of a time to zero. -/
def rootVector (h t r s : ℕ) (j : J n m h t r s) : Root D h t r s → ℂ :=
  match ofLex j with
  | .inl p => fun i => (Pi.single (ofLex p).2 1 : (Fin (h+r) ⊕ₗ Fin (t+s)) → ℂ) i.val
  | .inr _ => 0

/-- If some vertex lies on the defect, the differentials of the normal positions are mapped to
zero. -/
theorem root_normal (hd : D.Nonempty) (v : Fin n) (i : Fin r ⊕ Fin s) :
    rootVector D h t r s (m := m) (pos v (normal h t r s i)) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (j.prop hd i) _

/-- A map on the differentials which is zero on the normal directions of the vertices in `D` defines
a linear map on the one-forms on the configurations with these vertices on the defect. -/
theorem lift_projected {A : Type} (w : J n m h t r s → A → ℂ)
    (hw : ∀ v ∈ D, ∀ i, w (pos v (normal h t r s i)) = 0) (j : J n m h t r s) :
    (Pi.basisFun ℂ (Dir D m h t r s)).constr ℂ (fun k => w k.val)
      (proj D m h t r s (Pi.single j 1)) = w j := by
  by_cases hj : Kept D j
  · have he : proj D m h t r s (Pi.single j 1) = Pi.single (⟨j,hj⟩ : Dir D m h t r s) 1 := by
      funext k
      have hh : k.val = j ↔ k = ⟨j,hj⟩ := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
      simp [proj,Pi.single_apply,hh]
    rw [he,← Pi.basisFun_apply,Module.Basis.constr_basis]
  · unfold Kept at hj
    push Not at hj
    obtain ⟨v,hv,i,rfl⟩ := hj
    rw [show (Pi.single (pos v (normal h t r s i)) 1 : J n m h t r s → ℂ) =
      posVec v (normal h t r s i) from rfl]
    rw [proj_normal D hv,map_zero,hw v hv i]

/-- The linear map on one-forms given by `rootVector`. -/
def rootLinear (m h t r s : ℕ) :
    (Dir D m h t r s → ℂ) →ₗ[ℂ] (Root D h t r s → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (fun j => rootVector D h t r s j.val)

/-- The pull-back of forms to the configurations with all vertices at the same point and with
constant times. -/
def rootPull (m h t r s : ℕ) :
    Grassmann (Dir D m h t r s) →ₐ[ℂ] Grassmann (Root D h t r s) :=
  ExteriorAlgebra.map (rootLinear D m h t r s)

/-- The pull-back `rootPull` maps the differential `j`, restricted to the defect, to the one-form
`rootVector j`. -/
theorem root_generator (j : J n m h t r s) :
    rootPull D m h t r s (ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single j 1))) =
      ExteriorAlgebra.ι ℂ (rootVector D h t r s j) := by
  rw [rootPull,ExteriorAlgebra.map_apply_ι,rootLinear,
    lift_projected D (rootVector D h t r s) (fun v hv => root_normal D ⟨v,hv⟩ v)]

/-- The pull-back of the differential of a position is the differential of the common point in the
same direction. -/
theorem root_position (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    rootPull D m h t r s (pullForm D m h t r s (θ (toLex (v,a)))) =
      ExteriorAlgebra.ι ℂ (rootVector D h t r s (m := m) (pos v a)) := by
  rw [pullForm,AlgHom.comp_apply,posEmbed_θ,θ,ExteriorAlgebra.map_apply_ι,root_generator]
  rfl

/-- The form which is dual to the pull-back `rootPull` to a common point of all vertices. -/
def relativeVolume (m h t r s : ℕ) : Grassmann (Dir D m h t r s) :=
  blockDual (rootPull D m h t r s)

/-- On `relativeVolume` the functional `pairing` of a constant test form is the top coefficient of
the pull-back of the test form to the common point. -/
theorem relative_pair (a : Grassmann (PosDir n (h+r) (t+s))) :
    pairing D m a (relativeVolume D m h t r s) =
      coeff Finset.univ (rootPull D m h t r s (pullForm D m h t r s a)) := by
  rw [pairing,LinearMap.comp_apply,LinearMap.mulLeft_apply,relativeVolume,blockDual_apply,involute_sq]

/-- The differentials of the times annihilate `relativeVolume`. -/
theorem relative_clock (e : Fin m) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * relativeVolume D m h t r s = 0 := by
  apply topDual_ext
  intro b
  have he : rootPull D m h t r s (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))) = 0 :=
    (root_generator D (time e)).trans (map_zero _)
  rw [← mul_assoc,relativeVolume,blockDual_apply,rootPull,← involute_map,map_mul]
  rw [rootPull] at he
  rw [he,mul_zero,map_zero,map_zero,mul_zero,map_zero]

/-- The parity of `relativeVolume` is that of the number of all differentials minus the number of
the directions of the common point. -/
theorem relative_graded :
    involute (relativeVolume D m h t r s) =
      ((-1 : ℂ)^Fintype.card (Dir D m h t r s) * (-1 : ℂ)^Fintype.card (Root D h t r s)) •
        relativeVolume D m h t r s :=
  blockDual_graded _ (fun x => (involute_map _ x).symm)

end HTProof.Graph.Defect
end
