module

public import HTProof.Universal.DefectSurfaceMove

/-!
# The integral over the upper faces after a change of the edges

Layer U, for statements U4(a) and U8(d) of `SPEC.md` with a defect (section 7). Let `surface` be the
integral of a graph with vertices on a defect over the upper faces of the cube of its times, and let
`d = h+r+t+s` be the dimension of the bulk.

* `surface_permEdges`: a permutation `σ` of the edges multiplies it by `sgn(σ)^(d+1)`. The edges of
  the derivatives in the shifts are renumbered.
* `surface_orient`: reversing the edges in a set `S` multiplies it by `(-1)^(d |S|)` and by `-1` for
  each derivative in the shift of an edge in `S`.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m)
  (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))

/-- The flux after a permutation `σ` of the edges: its component `e` is the component `σ e` of the
original flux, with the sign `sgn(σ)^(d+1)`. -/
theorem flow_permEdges (σ : Equiv.Perm (Fin m)) (e : Fin m) {τ : Times m} (ht : ∀ i, 0 < τ i) :
    flow D (G.permEdges σ) q a e τ =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        flow D G (Prod.map σ id ∘ q) a (σ e) (τ ∘ σ.symm) := by
  rw [flow,flow,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hf := G.lift.anchoredForm_permEdges σ (0 : Fin n → Fin (h+r) → ℂ) 0 ht
    (merge D h t r s z)
  change (G.lift.permEdges σ).anchoredForm _ 0 _ = _ at hf
  simp only [field,ambient,current,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rw [source,source,show (G.permEdges σ).lift = G.lift.permEdges σ by rfl,
    G.lift.zFactor_permEdges,hf,mul_smul_comm,mul_smul_comm,
    ← relabel_permDir_posEmbed σ (a (merge D h t r s z)),← map_mul,
    mul_smul_comm,mul_smul_comm,← theta_edges σ e,← map_mul (relabel (permDir σ)),
    map_smul,map_smul,top_perm,map_smul]
  simp only [relabel_permDir_posEmbed,permTimes_apply,smul_eq_mul,Function.comp_def,pow_succ]
  ring

/-- **A permutation `σ` of the edges** multiplies the integral over the upper faces by
`sgn(σ)^(d+1)`, with `d = h+r+t+s`. -/
theorem surface_permEdges (L : ℝ) (σ : Equiv.Perm (Fin m)) :
    surface D (G.permEdges σ) q a L =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        surface D G (Prod.map σ id ∘ q) a L := by
  unfold surface
  split
  · rename_i hL
    rw [← rimFlux_mul,← rim_perm σ (fun i u => _ * (_ * flow D G _ a i u))]
    refine rim_congr hL fun e τ ht => ?_
    rw [flow_permEdges D G a q σ e ht,mul_left_comm]
  · rw [mul_zero]

/-- **Reversing the edges in `S`** multiplies the integral over the upper faces by `(-1)^(d |S|)`,
with `d = h+r+t+s`, and by `-1` for each derivative in the shift of an edge in `S`. -/
theorem surface_orient (L : ℝ) (S : Finset (Fin m)) :
    surface D (G.orient S) q a L =
      (Graph.orientation S (h+r+(t+s)) * reflectWord S q) * surface D G q a L := by
  have he : (G.orient S).lift = G.lift.orient S := by
    cases G
    unfold Graph.lift orient
    congr 1 <;> funext i <;> simp [apply_ite Fin.castSucc]
  unfold surface
  split
  · rename_i hL
    rw [← rimFlux_mul]
    refine rim_congr hL fun e τ _ => ?_
    rw [flow,flow,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hf := G.lift.orient_form S (0 : Fin n → Fin (h+r) → ℂ) 0 (merge D h t r s z,τ)
    simp only [Pi.zero_apply,neg_zero,ite_self] at hf
    change (G.lift.orient S).anchoredForm 0 0 (merge D h t r s z,τ) = _ at hf
    simp only [field,ambient,source,he,G.lift.orient_zFactor,hf,mul_smul_comm,map_smul,smul_eq_mul]
    ring
  · rw [mul_zero]

end HTProof.Graph.Defect
end
