module

public import HTProof.Universal.DefectDivergence
public import HTProof.Universal.DefectFlux

/-!
# Stokes' theorem on the box of the Schwinger times

Layer U, for statement U8(c) of `SPEC.md` with a defect (section 7). Let `d` be a connected graph
with a vertex on the defect, with a test form (`Diagram`), and let the defect be smaller than the
bulk. Consider the box on which all Schwinger times are in `[ε,L]`, for `0 < ε ≤ L`.

* `stokes`: the sum of the integrals over the upper faces, minus `(-1)^N` times the integral with
  the differential of the test form, is the sum of the integrals over the lower faces (`lower`).
  Here `N` is the number of the differentials of the positions. The left side is `anomalyAt ε L`.
* `lower_limit`: so for `ε → 0` the sum over the lower faces tends to `anomaly L`.

For the proof, the integrals over the positions are the components of a vector field on the space of
the times (`vector`). It is differentiable at positive times, and its divergence is the integral
with the differential of the test form (`vector_diff`, `vector_div`). The statement `Series.stokes`
is the one for finite sums of graphs with coefficients in a vector space.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open MeasureTheory Filter Topology Grassmann GraphDir
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s)

/-- The flux in the direction of the time of the edge `e`: the top coefficient of `dt_e` times the
form of the graph, integrated over the positions, with the sign `(-1)^N` for the number `N` of the
differentials of the positions. -/
def vector (e : Fin (d.m+1)) (τ : Times (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * flow d.D d.G d.q d.a e τ

/-- The flux is differentiable at positive times. -/
theorem vector_diff (e : Fin (d.m+1)) {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    DifferentiableAt ℝ (d.vector e) τ :=
  (diff_flow d.D d.q d.connected d.test hp e).const_mul _

/-- The differentials of all positions and of the times of all edges but `e` are all differentials
except `dt_e`. -/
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

/-- The differential of a time is not changed by the restriction to the configurations with the
vertices on the defect. -/
theorem projected_time (e : Fin (d.m+1)) :
    ExteriorAlgebra.map (proj d.D (d.m+1) h t r s) (θ (time e)) = θ (d.dt e) := by
  rw [θ,θ,ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  change (Pi.single (time e) 1 : J d.n (d.m+1) h t r s → ℂ) j.val = _
  simp only [@Pi.single_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (Subtype.ext h1)).elim
  · exact (h1 (congrArg Subtype.val h3)).elim
  · rfl

/-- The flux at positive times is the integral over the positions of `componentDensity`, for all
edges except `e`, times the sign `faceSign e`. -/
theorem vector_eq (e : Fin (d.m+1)) {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    d.vector e τ = d.faceSign e *
      integratePos (componentDensity d.D d.G h t r s d.q d.a (Finset.univ.erase e)) τ := by
  rw [vector,flow,integratePos,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : ∀ i, 0 < (ambient d.D (z,τ)).2 i := hp
  simp only [field,current,LinearMap.comp_apply,LinearMap.mulLeft_apply,top,LinearMap.smul_apply,
    AlgHom.toLinearMap_apply,map_mul,d.projected_time,projected _ _ _ _ _ he,mul_smul_comm,
    map_smul,smul_eq_mul,faceSign,componentDensity,d.erase]
  rw [coeff_univ_θ_mul (d.dt e)]
  ring_nf
  congr 9 <;> exact Subsingleton.elim _ _

/-- **The divergence of the flux** is, up to a sign, the integral over the positions for the
differential of the test form. -/
theorem vector_div {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    (∑ e, fderiv ℝ (d.vector e) τ (Pi.single e 1)) =
      (-1 : ℂ)^d.positionDegree * integratePos d.kinetic τ := by
  have hf (e) : fderiv ℝ (d.vector e) τ =
      (-1 : ℂ)^d.positionDegree • fderiv ℝ (flow d.D d.G d.q d.a e) τ :=
    ((diff_flow d.D d.q d.connected d.test hp e).hasFDerivAt.const_mul _).fderiv
  simp only [hf,smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [integrated d.D d.q d.connected d.test hp,integratePos]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : ∀ i, 0 < (ambient d.D (z,τ)).2 i := hp
  simp only [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected _ _ _ _ _ he,map_smul,smul_eq_mul,kinetic,integrand,mul_assoc]

/-- The integral of the flux over the face `t_e = c` of the box, with the other times in `[ε,L]`. -/
def boxFace (ε L : ℝ) (e : Fin (d.m+1)) (c : ℝ) :=
  ∫ x in timeBox d.m ε L, d.vector e (Fin.insertNth (α := fun _ => ℝ) e c x)

/-- The sum of the integrals over the lower faces `t_e = ε` of the box. -/
def lower (ε L : ℝ) := ∑ e, d.boxFace ε L e ε

/-- The integral of the flux over the upper face `t_e = L` of the box is that of the density
`upperDensity`. -/
theorem box_upper {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (e : Fin (d.m+1)) :
    d.boxFace ε L e L = ∫ x in timeBox d.m ε L, d.upperDensity L e x :=
  setIntegral_congr_fun measurableSet_Icc fun _ hx =>
    d.vector_eq e (insertNth_pos e hL fun j => hε.trans_le (hx.1 j))

/-- **Stokes' theorem on the box `[ε,L]` of the times**: the sum over the upper faces minus the term
with the differential of the test form is the sum over the lower faces. -/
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

/-- For `ε → 0` the sum over the lower faces tends to the anomaly at the scale `L`. -/
theorem lower_limit (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => d.lower ε L) (𝓝[>] 0) (𝓝 (d.anomaly L)) := by
  refine (d.anomaly_limit hc hL).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  exact d.stokes hc hε.1 hε.2

end HTProof.Graph.Defect.Diagram

namespace HTProof.Graph.Defect.Series
variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

/-- The sum over the lower faces for a finite sum of graphs with coefficients in a vector space. -/
def lower (ε L : ℝ) : M := eval (fun d => d.lower ε L) x

/-- Stokes' theorem on the box of the times, for a finite sum of graphs. -/
theorem stokes (hc : 0 < r+s) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    x.anomalyAt ε L = x.lower ε L := by
  rw [anomalyAt,lower]
  exact congrArg (fun f => eval f x) (funext fun d => d.stokes hc hε hle)

end HTProof.Graph.Defect.Series
end
