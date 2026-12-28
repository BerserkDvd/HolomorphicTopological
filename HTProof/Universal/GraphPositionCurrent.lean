module

public import HTProof.Universal.VertexShift

/-!
# Holomorphic differentiation before taking a partial diagonal

Section 7, U8(d). At fixed positive times every linear functional of
the propagator product has the same logarithmic derivative, in the
sense of a multiplicative identity valid at zeros. No connectedness
assumption is needed on the graph of exterior edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph
open Grassmann GraphDir
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (τ : Fin m → ℝ)

variable (v : Fin n) (j : Fin H) (x : Fin n → Space H T)

private theorem slice_hol {f : GraphSpace n m H T → ℂ} (hf : DifferentiableAt ℝ f (x,τ)) :
    DifferentiableAt ℝ (fun z => f (z,τ)) x ∧
    wirt v j (fun z => f (z,τ)) x =
      (holFrame v j).deriv (pos v (Sum.inlₗ j)) f (x,τ) / 2 := by
  have hd : HasFDerivAt (fun y => f (y,τ))
      ((fderiv ℝ f (x,τ)).comp (ContinuousLinearMap.inl ℝ (Fin n → Space H T) (Fin m → ℝ))) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x τ)
  exact ⟨hd.differentiableAt,by
    rw [wirt,hd.fderiv]
    rfl⟩

private theorem constant_forms (L : Module.Dual ℂ (Grassmann (GraphDir n m H T)))
    (ht : ∀ e, 0 < τ e) :
    DifferentiableAt ℝ (fun y => L (G.lift.anchoredForms (y,τ))) x ∧
      wirt v j (fun y => L (G.lift.anchoredForms (y,τ))) x = 0 := by
  let i : GraphDir n m H T := pos v (Sum.inlₗ j)
  obtain ⟨hd,he⟩ := G.lift.holDeriv_anchoredForms v j i (p := (x,τ)) ht
  have hl : DifferentiableAt ℝ (fun p => L (G.lift.anchoredForms p)) (x,τ) := by
    have hu : (fun p => L (G.lift.anchoredForms p)) = fun p =>
        ∑ I, Form.coeff I G.lift.anchoredForms p * L (monomial I) := by
      funext p
      conv_lhs => rw [Form.eq_sum_coeff G.lift.anchoredForms p]
      simp
    rw [hu]
    exact DifferentiableAt.fun_sum fun I _ => (hd I).mul_const _
  obtain ⟨h₁,h₂⟩ := slice_hol τ v j x hl
  rw [Form.deriv_linear_apply _ _ L hd,he,map_zero,zero_div] at h₂
  exact ⟨h₁,h₂⟩

variable (q : List (Fin m × Fin H))

def edgeWeight (x : Fin n → Space H T) :=
  G.lift.zFactor q.get (x,τ) * G.lift.anchoredWeight 0 0 (x,τ)

theorem edgeWeight_deriv (ht : ∀ e, 0 < τ e) :
    DifferentiableAt ℝ (G.edgeWeight τ q) x ∧
    wirt v j (G.edgeWeight τ q) x = -G.lift.shiftFun v j (x,τ) * G.edgeWeight τ q x := by
  let f := fun p : GraphSpace n m H T =>
    G.lift.ysProd Finset.univ q.get ∅ p * G.lift.anchoredWeight 0 0 p
  have hf : G.lift.IsWeight τ j f := G.lift.isWeight_ysProd ht j _ _ _
  obtain ⟨hd,he⟩ := slice_hol τ v j x (hf.diff x)
  rw [hf.hol] at he
  have hu : G.edgeWeight (T := T) τ q = fun y => f (y,τ) * (-1 : ℂ)^q.length := by
    funext y
    simp only [edgeWeight,zFactor,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,f,ysProd,
      Finset.prod_empty,mul_one]
    ring
  rw [hu]
  refine ⟨hd.mul_const _,?_⟩
  rw [wirt_eq,Frame.deriv_mul_const _ _ hd,← wirt_eq,he]
  ring

def testedEdges (L : Module.Dual ℂ (Grassmann (GraphDir n m H T))) (x : Fin n → Space H T) :=
  G.lift.zFactor q.get (x,τ) * L (G.lift.anchoredForm 0 0 (x,τ))

theorem testedEdges_deriv (L : Module.Dual ℂ (Grassmann (GraphDir n m H T)))
    (ht : ∀ e, 0 < τ e) :
    DifferentiableAt ℝ (G.testedEdges τ q L) x ∧
    wirt v j (G.testedEdges τ q L) x =
      -G.lift.shiftFun v j (x,τ) * G.testedEdges τ q L x := by
  have hu : G.testedEdges τ q L = fun y =>
      G.edgeWeight τ q y * L (G.lift.anchoredForms (y,τ)) := by
    funext y
    rw [testedEdges,anchoredForm_eq_smul,map_smul,smul_eq_mul,edgeWeight,mul_assoc]
  obtain ⟨hd,he⟩ := G.edgeWeight_deriv τ v j x q ht
  obtain ⟨hd',he'⟩ := constant_forms G τ v j x L ht
  rw [hu]
  refine ⟨hd.mul hd',?_⟩
  rw [wirt_eq,Frame.deriv_mul _ _ hd hd',← wirt_eq,he,he',mul_zero,add_zero,mul_assoc]

theorem zFactor_list (p : GraphSpace n m H T) :
    G.lift.zFactor q.get p = (q.map fun i => -yCoord i.2 (G.edgeMap i.1 p)).prod := by
  simp only [zFactor,lift_anchoredEdgeMap]
  let f := fun i : Fin m × Fin H => -yCoord i.2 (G.edgeMap i.1 p)
  change ∏ i, f (q.get i) = _
  rw [← List.prod_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

theorem incidence_edges (L : Module.Dual ℂ (Grassmann (GraphDir n m H T)))
    (ht : ∀ e, 0 < τ e) :
    wirt v j (G.testedEdges τ q L) x = ∑ e, (G.lift.incidence e v : ℂ) *
      G.testedEdges τ ((e,j)::q) L x := by
  rw [(testedEdges_deriv G τ v j x q L ht).2,shiftFun,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [testedEdges,testedEdges,zFactor_list,zFactor_list,List.map_cons,List.prod_cons,
    lift_anchoredEdgeMap]
  ring

end HTProof.Graph
end
