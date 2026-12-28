module

public import HTProof.Analysis.TopCut
public import HTProof.Universal.DefectBulkAction

/-!
# Odd variables at the contracted vertex

Section 7, U8(d). Collapsing a cluster identifies position generators,
kills the internal clocks and drops normal generators if any vertex
is marked. The dual of this pullback represents the relative volume.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ}
  (D : Finset (Fin n))

def Live (h t r s : ℕ) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :=
  D.Nonempty → ∀ i, a ≠ normal h t r s i

abbrev Root (h t r s : ℕ) := {a // Live D h t r s a}

def rootVector (h t r s : ℕ) (j : J n m h t r s) : Root D h t r s → ℂ :=
  match ofLex j with
  | .inl p => fun i => (Pi.single (ofLex p).2 1 : (Fin (h+r) ⊕ₗ Fin (t+s)) → ℂ) i.val
  | .inr _ => 0

theorem root_normal (hd : D.Nonempty) (v : Fin n) (i : Fin r ⊕ Fin s) :
    rootVector D h t r s (m := m) (pos v (normal h t r s i)) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (j.prop hd i) _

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

def rootLinear (m h t r s : ℕ) :
    (Dir D m h t r s → ℂ) →ₗ[ℂ] (Root D h t r s → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (fun j => rootVector D h t r s j.val)

def rootPull (m h t r s : ℕ) :
    Grassmann (Dir D m h t r s) →ₐ[ℂ] Grassmann (Root D h t r s) :=
  ExteriorAlgebra.map (rootLinear D m h t r s)

theorem root_generator (j : J n m h t r s) :
    rootPull D m h t r s (ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single j 1))) =
      ExteriorAlgebra.ι ℂ (rootVector D h t r s j) := by
  rw [rootPull,ExteriorAlgebra.map_apply_ι,rootLinear,
    lift_projected D (rootVector D h t r s) (fun v hv => root_normal D ⟨v,hv⟩ v)]

theorem root_position (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    rootPull D m h t r s (pullForm D m h t r s (θ (toLex (v,a)))) =
      ExteriorAlgebra.ι ℂ (rootVector D h t r s (m := m) (pos v a)) := by
  rw [pullForm,AlgHom.comp_apply,posEmbed_θ,θ,ExteriorAlgebra.map_apply_ι,root_generator]
  rfl

def relativeVolume (m h t r s : ℕ) : Grassmann (Dir D m h t r s) :=
  blockDual (rootPull D m h t r s)

theorem relative_pair (a : Grassmann (PosDir n (h+r) (t+s))) :
    pairing D m a (relativeVolume D m h t r s) =
      coeff Finset.univ (rootPull D m h t r s (pullForm D m h t r s a)) := by
  rw [pairing,LinearMap.comp_apply,LinearMap.mulLeft_apply,relativeVolume,blockDual_apply,involute_sq]

theorem relative_clock (e : Fin m) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * relativeVolume D m h t r s = 0 := by
  apply topDual_ext
  intro b
  have he : rootPull D m h t r s (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))) = 0 :=
    (root_generator D (time e)).trans (map_zero _)
  rw [← mul_assoc,relativeVolume,blockDual_apply,rootPull,← involute_map,map_mul]
  rw [rootPull] at he
  rw [he,mul_zero,map_zero,map_zero,mul_zero,map_zero]

theorem relative_graded :
    involute (relativeVolume D m h t r s) =
      ((-1 : ℂ)^Fintype.card (Dir D m h t r s) * (-1 : ℂ)^Fintype.card (Root D h t r s)) •
        relativeVolume D m h t r s :=
  blockDual_graded _ (fun x => (involute_map _ x).symm)

end HTProof.Graph.Defect
end
