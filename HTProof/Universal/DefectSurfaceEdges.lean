module

public import HTProof.Universal.DefectSurfaceMove

/-!
# Edge orientations on upper faces

Section 7, U8(d). Relabel both the inserted differential
and the other time coordinates in the graph form.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m)
  (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))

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
