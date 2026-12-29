module

public import HTProof.Universal.DefectPaired

/-!
# Positions along and normal to the defect

Layer U, for statement U8 of `SPEC.md` with a defect (section 7). A configuration of the vertices in
the bulk `ℂ^(h+r) × ℝ^(t+s)` with the vertices `D` on the defect `ℂ^h × ℝ^t` is given by the
tangential positions of all vertices and the normal positions of the vertices outside `D`. `merge`
is the configuration with these coordinates, and `ambient` is this configuration with the times of
the edges.

A derivative in the shift of an edge multiplies the integrand by the function `-y^a` of this edge.
For a direction `a` along the defect this function depends only on the tangential positions
(`shift_left`), and for a normal direction only on the normal positions (`shift_right`). So the
factor of a word of such derivatives is the product of a factor for the tangential and one for the
normal directions (`split_word`). The normal derivatives also occur for edges which end on the
defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n))

/-- The configuration in the bulk with given tangential positions of all vertices and given normal
positions of the vertices outside `D`. The normal coordinates of the vertices in `D` are zero. -/
def merge (h t r s : ℕ) : JointSpace n Dᶜ.card h t r s →L[ℝ] Positions n (h+r) (t+s) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z v =>
      (Fin.append (z.1 v).1 (anchorPos _ r s z.2 (collapse D v)).1,
       Fin.append (z.1 v).2 (anchorPos _ r s z.2 (collapse D v)).2)
    map_add' := by
      intro x y
      funext v
      apply Prod.ext <;> ext i <;> refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        simp [map_add]
    map_smul' := by
      intro c x
      funext v
      apply Prod.ext <;> ext i <;> refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        simp [map_smul] }

/-- The configuration `merge` together with the times of the edges. -/
def ambient (z : Points D h t r s m) : X n m h t r s := (merge D h t r s z.1,z.2)

/-- In the configuration `ambient D z` the vertices in `D` lie on the defect. -/
theorem on_ambient (z : Points D h t r s m) : On D (ambient D z) := by
  intro v hv
  simp [ambient,merge,pinned_zero D _ hv]

/-- The tangential positions of the configuration `ambient D z`. -/
theorem tangent_ambient (z : Points D h t r s m) : tangentPoint (ambient D z) = (z.1.1,z.2) := by
  refine Prod.ext (funext fun v => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
    simp [tangentPoint,ambient,merge]

/-- The normal positions of the configuration `ambient D z`. -/
theorem normal_ambient (z : Points D h t r s m) : normalPoint D (ambient D z) = (z.1.2,z.2) := by
  refine Prod.ext (funext fun v => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
    simp [normalPoint,normalPos,ambient,merge,anchorPos_castSucc]

variable (G : Graph n m) (ho : Off D G)

/-- For a direction `a` along the defect the function `y^a` of an edge is that of the tangential
positions. -/
theorem shift_left (e : Fin m) (a : Fin h) (z : Points D h t r s m) :
    yCoord (Fin.castAdd r a) (G.lift.anchoredEdgeMap e (ambient D z)) =
      yCoord a (G.lift.anchoredEdgeMap e (z.1.1,z.2)) := by
  rw [G.lift_anchoredEdgeMap,G.lift_anchoredEdgeMap,← tangent_ambient D z]
  rfl

/-- For a normal direction `a` the function `y^a` of an edge is that of the graph `pinned` at the
normal positions. -/
theorem shift_right (e : Fin m) (a : Fin r) (z : Points D h t r s m) :
    yCoord (Fin.natAdd h a) (G.lift.anchoredEdgeMap e (ambient D z)) =
      yCoord a ((pinned D G ho).anchoredEdgeMap e (z.1.2,z.2)) := by
  have hh (v : Fin n) : anchorPos _ r s (normalPoint D (ambient D z)).1 (collapse D v) =
      normalPos (ambient D z) v := normal_eq D (on_ambient D z) v
  rw [G.lift_anchoredEdgeMap,← normal_ambient D z,yCoord,yCoord,anchoredEdgeMap_fst,
    pinned_position,hh,hh]
  rfl

/-- **The factor of a word of derivatives in the shifts** is the product of the factor of a word in
the directions along the defect and that of a word in the normal directions. The second one is taken
in the graph `pinned`, where the vertices in `D` are identified. -/
theorem split_word (u : Fin k → Fin m × Fin (h+r)) :
    ∃ (b c : ℕ) (q : Fin b → Fin m × Fin h) (w : Fin c → Fin m × Fin r),
      ∀ z : Points D h t r s m, G.lift.zFactor u (ambient D z) =
        G.lift.zFactor q (z.1.1,z.2) * (pinned D G ho).zFactor w (z.1.2,z.2) := by
  induction k with
  | zero =>
    exact ⟨0,0,Fin.elim0,Fin.elim0,fun z => by simp [zFactor]⟩
  | succ k ih =>
    obtain ⟨b,c,q,w,he⟩ := ih (u ∘ Fin.succ)
    rcases Fin.addCases (motive := fun i =>
      (∃ a, Fin.castAdd r a = i) ∨ (∃ a, Fin.natAdd h a = i))
      (fun a => .inl ⟨a,rfl⟩) (fun a => .inr ⟨a,rfl⟩) (u 0).2 with ⟨a,ha⟩ | ⟨a,ha⟩
    · refine ⟨b+1,c,Fin.cons ((u 0).1,a) q,w,fun z => ?_⟩
      specialize he z
      simp only [zFactor,Function.comp_apply] at he
      rw [zFactor,Fin.prod_univ_succ,← ha,shift_left,he,zFactor,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,zFactor,mul_assoc]
    · refine ⟨b,c+1,q,Fin.cons ((u 0).1,a) w,fun z => ?_⟩
      specialize he z
      simp only [zFactor,Function.comp_apply] at he
      rw [zFactor,Fin.prod_univ_succ,← ha,shift_right D G ho,he,zFactor,zFactor,
        Fin.prod_univ_succ (n := c)]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_left_comm]

end HTProof.Graph.Defect
end
