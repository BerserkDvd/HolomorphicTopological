module

public import HTProof.Universal.DefectPaired

/-!
# Restricted positions and arbitrary words of holomorphic derivatives

Section 7, U8. Put the tangential and free normal coordinates back
into the original bulk graph. Every word on contracted legs splits
into two words. The normal coordinates vanish on D, while the normal
derivatives at such vertices remain.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n))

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

def ambient (z : Points D h t r s m) : X n m h t r s := (merge D h t r s z.1,z.2)

theorem on_ambient (z : Points D h t r s m) : On D (ambient D z) := by
  intro v hv
  simp [ambient,merge,pinned_zero D _ hv]

theorem tangent_ambient (z : Points D h t r s m) : tangentPoint (ambient D z) = (z.1.1,z.2) := by
  refine Prod.ext (funext fun v => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
    simp [tangentPoint,ambient,merge]

theorem normal_ambient (z : Points D h t r s m) : normalPoint D (ambient D z) = (z.1.2,z.2) := by
  refine Prod.ext (funext fun v => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
    simp [normalPoint,normalPos,ambient,merge,anchorPos_castSucc]

variable (G : Graph n m) (ho : Off D G)

theorem shift_left (e : Fin m) (a : Fin h) (z : Points D h t r s m) :
    yCoord (Fin.castAdd r a) (G.lift.anchoredEdgeMap e (ambient D z)) =
      yCoord a (G.lift.anchoredEdgeMap e (z.1.1,z.2)) := by
  rw [G.lift_anchoredEdgeMap,G.lift_anchoredEdgeMap,← tangent_ambient D z]
  rfl

theorem shift_right (e : Fin m) (a : Fin r) (z : Points D h t r s m) :
    yCoord (Fin.natAdd h a) (G.lift.anchoredEdgeMap e (ambient D z)) =
      yCoord a ((pinned D G ho).anchoredEdgeMap e (z.1.2,z.2)) := by
  have hh (v : Fin n) : anchorPos _ r s (normalPoint D (ambient D z)).1 (collapse D v) =
      normalPos (ambient D z) v := normal_eq D (on_ambient D z) v
  rw [G.lift_anchoredEdgeMap,← normal_ambient D z,yCoord,yCoord,anchoredEdgeMap_fst,
    pinned_position,hh,hh]
  rfl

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
