module

public import HTProof.Universal.DefectCutAction
public import HTProof.Universal.GraphExteriorSymbol

/-!
# The exterior amplitude in the contracted odd frame

Section 7, U8(d). The graph of outside edges still has the original
vertices. A fixed linear functional on its forms both identifies the
odd coordinates and projects away confined normal directions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def diagFrame (m h t r s : ℕ) := embed (outerMarks D C) m h t r s (collapse C) id id

def diagTop (m h t r s : ℕ) : Module.Dual ℂ (Grassmann (J n m h t r s)) :=
  coeff Finset.univ ∘ₗ (ExteriorAlgebra.map (diagFrame D C m h t r s)).toLinearMap

theorem diag_pos (a : Grassmann (PosDir n (h+r) (t+s))) :
    ExteriorAlgebra.map (diagFrame D C m h t r s) (posEmbed a) =
      pullForm (outerMarks D C) m h t r s (partialPull (collapse C) a) := by
  suffices (ExteriorAlgebra.map (diagFrame D C m h t r s)).comp posEmbed =
      (pullForm (outerMarks D C) m h t r s).comp (partialPull (collapse C)) from
    DFunLike.congr_fun this a
  refine equal_on_θ fun j => ?_
  rw [AlgHom.comp_apply,AlgHom.comp_apply,partialPull_θ,pullForm,AlgHom.comp_apply,
    posEmbed_θ,posEmbed_θ,θ,θ,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι]
  revert j
  refine Lex.rec ?_
  rintro ⟨v,a⟩
  change ExteriorAlgebra.ι ℂ (diagFrame D C m h t r s (posVec v a)) = _
  rw [diagFrame,embed_pos,Sum.map_id_id]
  rfl

def edgeTimes (τ : Fin m → ℝ) (e : Fin (G.edgeSet C)ᶜ.card) := τ (G.outerEdge C e)

theorem excise_point (p : X n m h t r s) (e : Fin (G.edgeSet C)ᶜ.card) :
    G.edgeMap (G.outerEdge C e) p =
      (G.exteriorEdges C).edgeMap e (p.1,edgeTimes G C p.2) := rfl

theorem cut_edge (p : X n m h t r s) (e : Fin (G.edgeSet C)ᶜ.card)
    (hp : 0 < p.2 (G.outerEdge C e)) :
    cutPull D G C h t r s
      (propagatorAlong (frame D m h t r s) (G.edgeMap (G.outerEdge C e)) 0 p) =
      ExteriorAlgebra.map (diagFrame D C _ h t r s)
        (propagatorAlong (graphFrame n _ (h+r) (t+s)) ((G.exteriorEdges C).edgeMap e)
          0 (p.1,edgeTimes G C p.2)) := by
  have he :
      (vecsAlong (frame D m h t r s) (G.edgeMap (G.outerEdge C e)) p).map
        (cutLinear D G C h t r s) =
      (vecsAlong (graphFrame n _ (h+r) (t+s)) ((G.exteriorEdges C).edgeMap e)
        (p.1,edgeTimes G C p.2)).map (diagFrame D C _ h t r s) := by
    rw [vecs]
    simp only [vecsAlong,List.map_append,List.map_ofFn,Function.comp_def,symVec_yD,
      symVec_sD,map_add,map_sub,map_smul,cut_position,cut_outer,diagFrame,embed_time,embed_pos]
    rfl
  rw [propagatorAlong_apply _ _ _ hp,
    propagatorAlong_apply _ ((G.exteriorEdges C).edgeMap e) _ (p := (p.1,edgeTimes G C p.2)) hp,
    cutPull,map_smul,map_smul,excise_point G C p e]
  congr 1
  have hu {A B : Type} (M : (A → ℂ) →ₗ[ℂ] (B → ℂ)) (l : List (A → ℂ)) :
      ExteriorAlgebra.map M (l.map (ExteriorAlgebra.ι ℂ)).prod =
        ((l.map M).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun _ _ => ExteriorAlgebra.map_apply_ι _ _)
  rw [hu,hu,he]

theorem cut_outside (p : X n m h t r s) (hp : ∀ e, 0 < p.2 (G.outerEdge C e)) :
    cutPull D G C h t r s (outside D G C p) =
      ExteriorAlgebra.map (diagFrame D C _ h t r s)
        ((G.exteriorEdges C).lift.anchoredForm 0 0 (p.1,edgeTimes G C p.2)) := by
  simp only [outside_order,anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap,List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun e _ => cut_edge D G C p e (hp e))

def outerTimes (τ : ↥(G.edgeSet C)ᶜ → ℝ) (e : Fin (G.edgeSet C)ᶜ.card) := τ (G.outerEdge C e)

theorem times_frozen (τ : ↥(G.edgeSet C)ᶜ → ℝ) :
    edgeTimes G C (frozen (G.edgeSet C) τ) = outerTimes G C τ := by
  funext e
  rw [edgeTimes,frozen,dite_eq_left (G.outerEdge C e).prop]
  rfl

theorem scalar_exterior {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    cutScalar D G C u a τ =
      (G.exteriorEdges C).edgeTest (outerTimes G C τ) (diagTop D C _ h t r s) (G.outerWord C u) a := by
  funext x
  let p := (x,frozen (G.edgeSet C) τ)
  have hp : ∀ e, 0 < p.2 (G.outerEdge C e) := by
    change ∀ e, 0 < edgeTimes G C (frozen (G.edgeSet C) τ) e
    rw [times_frozen]
    exact fun _ => hτ _
  change outsideShift G C u p * coeff Finset.univ (_ * cutPull D G C h t r s (outside D G C p)) = _
  rw [cut_outside D G C p hp,edgeTest,diagTop,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (ExteriorAlgebra.map _),diag_pos,zFactor_list]
  simp only [outsideShift,p,times_frozen,excise_point G C]

theorem diagonal_point (x : Positions (Cᶜ.card+1) (h+r) (t+s))
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (e : Fin (G.edgeSet C)ᶜ.card) :
    (G.contract C).edgeMap e (x,t') = (G.exteriorEdges C).edgeMap e (x ∘ collapse C,t') := rfl

theorem diagonal_product (x : Positions (Cᶜ.card+1) (h+r) (t+s))
    (t' : Fin (G.edgeSet C)ᶜ.card → ℝ) (ht : ∀ e, 0 < t' e) :
    ExteriorAlgebra.map (diagFrame D C _ h t r s)
      ((G.exteriorEdges C).lift.anchoredForm 0 0 (x ∘ collapse C,t')) =
    product (outerMarks D C) (G.contract C) h t r s 0 (x,t') := by
  simp only [product,anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap,List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map]
  symm
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  refine prop_map _ _ _ _ _ _ (ht e) (diagonal_point G C x t' e) ?_
  rw [vecs]
  simp only [vecsAlong,List.map_append,List.map_ofFn,Function.comp_def,symVec_yD,
    symVec_sD,map_add,map_sub,map_smul,diagFrame,embed_time,embed_pos]
  rfl

end HTProof.Graph.Defect
end
