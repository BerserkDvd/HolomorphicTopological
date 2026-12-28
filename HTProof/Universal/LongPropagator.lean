module

public import HTProof.Analysis.ExteriorTime
public import HTProof.Universal.GraphTestLift

/-!
# A heat propagator as a spatial form plus dt times a kernel

U8. Read off the two spatial forms directly from the
ordered holomorphic and real differentials of the edge. Neither
form contains time generators.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

open Grassmann GraphDir

variable {n m a b H T k l : ℕ} (G : Graph n m)

def edgeSpace (e : Fin m) (u : ℝ) (i : Fin H ⊕ Fin T) : Grassmann (PosDir n H T) :=
  slotScale (e,i) (fun _ => u) • ∑ v, (G.lift.incidence e v : ℂ) •
    θ (toLex (v,toLex i) : PosDir n H T)

def edgeTime (u : ℝ) (y : Space H T) : Fin H ⊕ Fin T → ℂ
  | .inl i => -yCoord i (y,u) / (u : ℂ)
  | .inr i => -sCoord i (y,u) / (2 * (u : ℂ))

def longKernel (e : Fin m) (u : ℝ) : Form (Space H T) (PosDir n H T) :=
  fun y => weightAt 0 (y,u) • timeCoeff (G.edgeSpace e u) (edgeTime u y) (compList H T)

def longBase (e : Fin m) (u : ℝ) : Form (Space H T) (PosDir n H T) :=
  fun y => weightAt 0 (y,u) • ((compList H T).map (G.edgeSpace e u)).prod

def edgeProp (x : Fin n → Space H T) (t : Fin m → ℝ) (e : Fin m) :=
  propagatorAlong (graphFrame n m H T) (G.edgeMap e) 0 (x,t)

theorem edgeSpace_anti (e : Fin m) (u : ℝ) (i : Fin H ⊕ Fin T) (w : GraphDir n a H T) :
    θ w * posEmbed (G.edgeSpace e u i) = -(posEmbed (G.edgeSpace e u i) * θ w) := by
  simp only [edgeSpace,map_smul,map_sum,posEmbed_θ,mul_smul_comm,smul_mul_assoc,
    Finset.mul_sum,Finset.sum_mul,θ_mul_θ_comm w,smul_neg,Finset.sum_neg_distrib]

theorem edge_slot (e : Fin m) (i : Fin H ⊕ Fin T)
    (x : Fin n → Space H T) (t : Fin m → ℝ) :
    ExteriorAlgebra.ι ℂ (G.lift.slotVec (e,i) (x,t)) =
      posEmbed (G.edgeSpace e (t e) i) +
        edgeTime (t e) (x (G.src e) - x (G.tgt e)) i • θ (time e) := by
  simp only [slotVec,posE,edgeSpace,map_add,map_smul,map_sum,posEmbed_θ,
    slotCoeff,lift_anchoredEdgeMap]
  cases i <;> rfl

theorem edgeProp_form (x : Fin n → Space H T) {t : Fin m → ℝ} (e : Fin m) (ht : 0 < t e) :
    G.edgeProp x t e = weightAt 0 (x (G.src e) - x (G.tgt e),t e) •
      ((compList H T).map fun i => posEmbed (G.edgeSpace e (t e) i) +
        edgeTime (t e) (x (G.src e) - x (G.tgt e)) i • θ (time e)).prod := by
  have he : vecsAlong (graphFrame n m H T) (G.lift.anchoredEdgeMap e) (x,t) =
      (compList H T).map fun i => G.lift.slotVec (e,i) (x,t) := by
    simp only [vecsAlong,compList,List.map_append,List.map_map,List.ofFn_eq_map]
    congr 1
    · exact List.map_congr_left fun i _ => G.lift.symVec_yD_anchored e i (x,t)
    · exact List.map_congr_left fun i _ => G.lift.symVec_sD_anchored e i ht
  rw [lift_anchoredEdgeMap] at he
  rw [edgeProp,propagatorAlong_apply _ _ _ (show 0 < (G.edgeMap e (x,t)).2 from ht),he,
    List.map_map]
  simp only [Function.comp_def,edge_slot]
  rfl

theorem edgeProp_split (x : Fin n → Space H T) {t : Fin m → ℝ} (e : Fin m) (ht : 0 < t e) :
    G.edgeProp x t e = posEmbed (G.longBase e (t e) (x (G.src e) - x (G.tgt e))) +
      θ (time e) * posEmbed (G.longKernel e (t e) (x (G.src e) - x (G.tgt e))) := by
  rw [edgeProp_form _ _ _ ht,timeCoeff_split _ _ _ _ (fun i => G.edgeSpace_anti e _ i _)]
  simp only [longBase,longKernel,map_smul,smul_add,mul_smul_comm]

theorem edgeProp_right (x : Fin n → Space H T) {t : Fin m → ℝ} (e : Fin m) (ht : 0 < t e) :
    G.edgeProp x t e = posEmbed (G.longBase e (t e) (x (G.src e) - x (G.tgt e))) +
      (-((-1 : ℂ)^(H+T))) •
        (posEmbed (G.longKernel e (t e) (x (G.src e) - x (G.tgt e))) * θ (time e)) := by
  rw [edgeProp_split _ _ _ ht]
  simp only [longKernel,map_smul,mul_smul_comm,smul_mul_assoc]
  rw [timeCoeff_right _ _ _ _ (fun i => G.edgeSpace_anti e _ i _)]
  simp only [compList,List.length_append,List.length_map,List.length_finRange,pow_succ,
    mul_neg_one,smul_comm (weightAt _ _)]

end HTProof.Graph
end
