module

public import HTProof.Universal.DefectBulkOrder
public import HTProof.Universal.IntrinsicFacePull
public import HTProof.Universal.IntrinsicPureOrder
public import HTProof.Universal.IntrinsicPureTest

/-!
# The faces of a graph on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

Let all vertices and all edges of a graph be on the defect. There are no normal positions, and the
integral over the positions is the integral over the tangential positions (`plane_integral`). The
flux `flow` through the face of an edge `e` is the integral over the positions of the coefficient of
all differentials in `dt_e` times the form of the graph. The theorem `pure_flow` says that it is
that of the same graph in `ℂ^h × ℝ^t`, without a defect, with the test form restricted to the
defect. The words of the derivatives in the shifts have to give the same factors. The equation at
fixed positions is `pure_trace`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann MeasureTheory
variable {n m h t r s k l : ℕ} {D : Finset (Fin n)}

/-- If all vertices are on the defect, the integral over the positions is the integral over the
tangential positions. -/
theorem plane_integral (hd : D = Finset.univ) (f : Positions n h t → ℂ) :
    (∫ x : Config D h t r s, f x.1) = ∫ x, f x := by
  have hc : Dᶜ.card = 0 := by simp [hd]
  have hv : (volume : Measure (Positions Dᶜ.card r s)).real Set.univ = 1 := by
    rw [Measure.real,
      show (Set.univ : Set (Positions Dᶜ.card r s)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,volume_pi_pi]
    have hi : IsEmpty (Fin Dᶜ.card) := ⟨fun i => by have := i.isLt; omega⟩
    simp
  change (∫ x, f x.1 ∂(volume.prod (volume : Measure (Positions Dᶜ.card r s)))) = _
  rw [integral_fun_fst,hv,one_smul]

/-- If all vertices are on the defect, the positions in the bulk are the images of the tangential
positions. -/
theorem ambient_plane (hd : D = Finset.univ) (z : Config D h t r s) :
    merge D h t r s z = includePlane n h t r s z.1 := by
  subst D
  have hu : Subsingleton (Positions (Finset.univ : Finset (Fin n))ᶜ.card r s) := by
    simp only [Finset.compl_univ,Finset.card_empty]
    infer_instance
  exact congrArg (merge Finset.univ h t r s) (Prod.ext rfl (Subsingleton.elim z.2 0))

variable (G : Graph n m)
  (a : Probe n h t r s)

/-- If all vertices and edges are on the defect, the density on the face of the edge `e` at fixed
positions is that of the graph in `ℂ^h × ℝ^t` with the restricted test form. -/
theorem pure_trace (hd : D = Finset.univ) (e : Fin m) (z : Points D h t r s m)
    (hp : ∀ i, 0 < z.2 i) :
    traceForm D G Finset.univ e (ambient D z) (a.a (ambient D z).1) =
      coeff Finset.univ (θ (GraphDir.time e) *
        (posEmbed (planeTest a z.1.1) * G.lift.anchoredForm 0 0 (z.1.1,z.2))) := by
  have he : (∀ i, 0 < (ambient D z).2 i) := hp
  have hT : ExteriorAlgebra.map (tangentForms D m h t r s) (θ (GraphDir.time e)) =
      ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) := by
    rw [θ,ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι ℂ) (embed_time D id (Fin.castAdd r) (Fin.castAdd s) e)
  simp only [traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]
  rw [tangent_product D G he,tangent_ambient,restrict_pull hd,← hT]
  have hx : (ambient D z).1 = includePlane n h t r s z.1.1 := ambient_plane hd _
  rw [hx,tangentTest,AlgHom.comp_apply,Grassmann.ext,← left_eq,← map_mul,← map_mul,left_top hd]
  simp only [planeTest,anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap]
  rfl

/-- **The faces of a graph on the defect.** If all vertices and edges are on the defect, the flux
through the face of the edge `e`, with the sign for the number of the position directions, is that
of the graph in `ℂ^h × ℝ^t` with the restricted test form. -/
theorem pure_flow {G : Graph n (m+1)} (u : Fin k → Fin (m+1) × Fin (h+r))
    (w : Fin l → Fin (m+1) × Fin h)
    (hd : D = Finset.univ)
    (hu : ∀ z : Points D h t r s (m+1), G.lift.zFactor u (ambient D z) =
      G.lift.zFactor w (z.1.1,z.2)) (e : Fin (m+1)) (τ : Times (m+1)) (hp : ∀ i, 0 < τ i) :
    (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * flow D G Finset.univ u a.a e τ =
      coeff Finset.univ (θ e * G.wD (planeTest a) w τ) := by
  have had : Finset.univ ⊆ G.edgeSet D := fun i _ =>
    (G.mem_edgeSet _ _).mpr (by simp [hd])
  have hc : Dᶜ.card = 0 := by simp [hd]
  rw [flow,← integral_const_mul,wD_eq_wA,wA,fibreIntegral_eq_fibre,Form.fibre,marked_integral,
    ← plane_integral (r := r) (s := s) hd]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace had _ _ _ hp,hu,pure_trace G a hd e _ hp,time_fibre,map_smul,smul_eq_mul,
    full_coeff,mul_smul_comm,map_smul,smul_eq_mul]
  simp only [normalization,hc,mul_zero,add_zero]

end HTProof.Graph.Defect.Intrinsic
end
