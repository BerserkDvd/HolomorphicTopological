module

public import HTProof.Universal.IntrinsicDivergence
public import HTProof.Universal.IntrinsicFlux

/-!
# Stokes' theorem on the box of times

Layer U, for statement U8(c) of `SPEC.md` with a defect (section 7). The codimension of the defect
is positive.

For a graph with bulk and defect edges let `Diagram.vector` be the flux in the direction of the
Schwinger time `t_e`: the integral over all positions of the component of the form of the graph
without `dt_e`, with a sign. The form of the graph is closed up to the differential `da` of the test
form. So the divergence of the flux in the times is the integral over the positions with `da` in
place of `a` (`Diagram.vector_div`). Integration over the box `[ε, L]` of the times gives Stokes'
theorem:

* `Diagram.stokes`: the sum over the upper faces `t_e = L` minus the term with `da`, together called
  `anomalyAt`, is the sum `Diagram.lower` over the lower faces `t_e = ε`. The sign of the term with
  `da` is `(-1)^N` for the number `N` of the position directions.
* `Diagram.lower_limit`: for `ε → 0` the sum over the lower faces converges to the anomaly at the
  scale `L`.
* `Series.stokes`: Stokes' theorem on the box for finite sums of graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology Grassmann GraphDir
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s)

/-- The flux of the graph in the direction of the time `t_e`: the integral over all positions of the
component of the form of the graph on the face of `e`, times `(-1)^N` for the number `N` of the
position directions. -/
def vector (e : Fin (d.m+1)) (τ : Times (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * flow d.D d.G d.E d.q d.a e τ

/-- The flux is differentiable at positive times. -/
theorem vector_diff (e : Fin (d.m+1)) {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    DifferentiableAt ℝ (d.vector e) τ :=
  (diff_flow d.D d.E d.q d.connected d.test hp e).const_mul _

/-- The differentials other than `dt_e` are those of the positions and of the times of the other
edges. -/
theorem erase (e : Fin (d.m+1)) :
    output d.D h t r s (Finset.univ.erase e) = Finset.univ.erase (d.dt e) := by
  ext j
  simp only [output,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
  constructor
  · intro he hh
    exact he e (congrArg Subtype.val hh) rfl
  · intro hn i hi he
    subst i
    exact hn (Subtype.ext hi)

/-- The restriction to the configurations with vertices on the defect keeps the differential
`dt_e`. -/
theorem projected_time (e : Fin (d.m+1)) :
    ExteriorAlgebra.map (proj d.D (d.m+1) h t r s) (θ (GraphDir.time e)) = θ (d.dt e) := by
  rw [θ,θ,ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  change (Pi.single (GraphDir.time e) 1 : J d.n (d.m+1) h t r s → ℂ) j.val = _
  simp only [@Pi.single_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (Subtype.ext h1)).elim
  · exact (h1 (congrArg Subtype.val h3)).elim
  · rfl

/-- The flux at positive times is the sign `faceSign` of the face times the integral over the
positions of the component without `dt_e`. -/
theorem vector_eq (e : Fin (d.m+1)) {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    d.vector e τ = d.faceSign e *
      integratePos (Intrinsic.density d.D d.G d.E h t r s d.q d.a (Finset.univ.erase e)) τ := by
  rw [vector,flow,integratePos,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [field,current,LinearMap.comp_apply,LinearMap.mulLeft_apply,top,LinearMap.smul_apply,
    AlgHom.toLinearMap_apply,map_mul,d.projected_time,projected _ _ _ _ _ d.allowed (z,τ) hp,mul_smul_comm,
    map_smul,smul_eq_mul,faceSign,Intrinsic.density,d.erase]
  rw [coeff_univ_θ_mul (d.dt e)]
  ring_nf
  congr 9 <;> exact Subsingleton.elim _ _

/-- **The divergence of the flux** in the times is the integral over the positions with the
differential of the test form, up to the sign for the position directions. -/
theorem vector_div {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    (∑ e, fderiv ℝ (d.vector e) τ (Pi.single e 1)) =
      (-1 : ℂ)^d.positionDegree * integratePos d.kinetic τ := by
  have hf (e) : fderiv ℝ (d.vector e) τ =
      (-1 : ℂ)^d.positionDegree • fderiv ℝ (flow d.D d.G d.E d.q d.a e) τ :=
    ((diff_flow d.D d.E d.q d.connected d.test hp e).hasFDerivAt.const_mul _).fderiv
  simp only [hf,smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [integrated d.D d.E d.q d.connected d.test hp d.allowed,integratePos]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected _ _ _ _ _ d.allowed (z,τ) hp,map_smul,smul_eq_mul,kinetic,Intrinsic.density,output_top,mul_assoc]

/-- The integral of the flux over the face `t_e = c` of the box `[ε, L]` of the times. -/
def boxFace (ε L : ℝ) (e : Fin (d.m+1)) (c : ℝ) :=
  ∫ x in timeBox d.m ε L, d.vector e (Fin.insertNth (α := fun _ => ℝ) e c x)

/-- The sum of the integrals over the lower faces `t_e = ε` of the box `[ε, L]` of the times. -/
def lower (ε L : ℝ) := ∑ e, d.boxFace ε L e ε

/-- For `c = L` the integral over the face is that of the density on the upper face. -/
theorem box_upper {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (e : Fin (d.m+1)) :
    d.boxFace ε L e L = ∫ x in timeBox d.m ε L, d.upperDensity L e x :=
  setIntegral_congr_fun measurableSet_Icc fun _ hx =>
    d.vector_eq e (insertNth_pos e hL fun j => hε.trans_le (hx.1 j))

/-- **Statement U8(c), Stokes' theorem on the box.** For `0 < ε ≤ L` the sum over the upper faces
minus the term with the differential of the test form is the sum over the lower faces. -/
theorem stokes (hc : 0 < r+s) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    d.anomalyAt ε L = d.lower ε L := by
  let a : Times (d.m+1) := fun _ => ε
  let b : Times (d.m+1) := fun _ => L
  have hp (τ) (hτ : τ ∈ Set.Icc a b) : τ ∈ posTimes (d.m+1) := fun i => hε.trans_le (hτ.1 i)
  have hd (e) (τ) (hτ : τ ∈ Set.Icc a b) := (d.vector_diff e (hp τ hτ)).hasFDerivAt
  have he : Set.EqOn (fun τ => ∑ e, fderiv ℝ (d.vector e) τ (Pi.single e 1))
      (fun τ => (-1 : ℂ)^d.positionDegree * integratePos d.kinetic τ) (Set.Icc a b) :=
    fun τ hτ => d.vector_div (hp τ hτ)
  have hcont : ContinuousOn (integratePos d.kinetic) (Set.Icc a b) := by
    have h := ((d.kinetic_converges hc).bound one_pos).1
    simp only [one_smul] at h
    exact fun τ hτ => (h τ (hp τ hτ)).continuousWithinAt
  have hi : IntegrableOn (fun τ => ∑ e, fderiv ℝ (d.vector e) τ (Pi.single e 1))
      (Set.Icc a b) volume := by
    have h1 : IntegrableOn (fun τ => (-1 : ℂ)^d.positionDegree * integratePos d.kinetic τ)
        (Set.Icc a b) volume := (continuousOn_const.mul hcont).integrableOn_Icc
    exact h1.congr_fun he.symm measurableSet_Icc
  have hh := integral_divergence_of_hasFDerivAt_off_countable' a b (fun _ => hle) d.vector
    (fun e τ => fderiv ℝ (d.vector e) τ) ∅ Set.countable_empty
    (fun e τ hτ => (hd e τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ e => hd e τ ⟨fun i => (hτ.1 i (Set.mem_univ i)).1.le,
      fun i => (hτ.1 i (Set.mem_univ i)).2.le⟩) hi
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,Finset.sum_sub_distrib] at hh
  change (-1 : ℂ)^d.positionDegree * regulated d.kinetic L ε =
    (∑ e, d.boxFace ε L e L) - d.lower ε L at hh
  simp_rw [box_upper d hε (hε.trans_le hle)] at hh
  rw [anomalyAt,hh,sub_sub_cancel]

/-- **The limit of the lower faces.** For `ε → 0` the sum over the lower faces converges to the
anomaly at the scale `L`. -/
theorem lower_limit (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => d.lower ε L) (𝓝[>] 0) (𝓝 (d.anomaly L)) := by
  refine (d.anomaly_limit hc hL).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  exact d.stokes hc hε.1 hε.2

end HTProof.Graph.Defect.Intrinsic.Diagram

namespace HTProof.Graph.Defect.Intrinsic.Series
variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

/-- The sum over the lower faces for a finite sum of graphs with coefficients in a vector space. -/
def lower (ε L : ℝ) : M := eval (fun d => d.lower ε L) x

/-- Stokes' theorem on the box for a finite sum of graphs. -/
theorem stokes (hc : 0 < r+s) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    x.anomalyAt ε L = x.lower ε L := by
  rw [anomalyAt,lower]
  exact congrArg (fun f => eval f x) (funext fun d => d.stokes hc hε hle)

end HTProof.Graph.Defect.Intrinsic.Series
end
