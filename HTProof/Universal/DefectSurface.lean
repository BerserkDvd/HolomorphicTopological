module

public import HTProof.Universal.DefectVertexMove

/-!
# Upper faces as graph functionals

Section 7, U8(d). The sum of upper faces is the radial integral.
At a positive radius the vector field is integrable on each face.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

def surface (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (L : ℝ) : ℂ :=
  if 0 < L then
    rimFlux (fun e τ => (-1 : ℂ)^((h+t)*n+(r+s)*Dᶜ.card) * flow D G u a e τ) L
  else 0

theorem surface_limit (d : Diagram h t r s) (hc : 0 < r+s) :
    Tendsto (surface d.D d.G d.q d.a) (𝓝[>] 0) (𝓝 d.collision) :=
  (d.radial_limit hc).congr' (eventually_nhdsWithin_of_forall fun _ hL =>
    (ite_eq_left hL).symm)

def slice (F : Fin (m+1) → Times (m+1) → ℂ) (L : ℝ) (e : Fin (m+1)) (τ : Times m) :=
  F e (Fin.insertNth (α := fun _ => ℝ) e L τ)

theorem rim_eq (F : Fin (m+1) → Times (m+1) → ℂ) {L : ℝ} (hL : 0 < L) :
    rimFlux F L = ∑ e, ∫ τ in cube m L, slice F L e τ := by
  rw [rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cube,setIntegral_cube_scale _ hL]
  simp only [slice,Complex.real_smul,Complex.ofReal_pow]
  rfl

theorem slice_integrable (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
    (e : Fin (d.m+1)) : IntegrableOn (slice d.vector L e) (cube d.m L) volume := by
  refine (d.upper_integrable hc hL e).congr ?_
  filter_upwards [ae_restrict_mem (BoxTrace.measurableSet_region _ _)] with τ hτ
  exact (d.vector_eq e (insertNth_pos e hL fun i => (hτ i (Set.mem_univ _)).1)).symm

theorem rim_congr {F F' : Fin m → Times m → ℂ} {L : ℝ} (hL : 0 < L)
    (he : ∀ e τ, (∀ i, 0 < τ i) → F e τ = F' e τ) : rimFlux F L = rimFlux F' L := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [rim_eq F hL,rim_eq F' hL]
    refine Finset.sum_congr rfl fun e _ =>
      setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ ht => ?_
    exact he e _ (insertNth_pos e hL fun i => (ht i (Set.mem_univ _)).1)

theorem rim_sum {ι : Type} (S : Finset ι) {L : ℝ} (hL : 0 < L) (c : ι → ℂ)
    (F : ι → Fin (m+1) → Times (m+1) → ℂ)
    (hi : ∀ i e, IntegrableOn (slice (F i) L e) (cube m L) volume) :
    rimFlux (fun e τ => ∑ i ∈ S, c i * F i e τ) L = ∑ i ∈ S, c i * rimFlux (F i) L := by
  simp only [rim_eq _ hL,Finset.mul_sum,← integral_const_mul]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_finsetSum S (fun i _ => (hi i e).const_mul (c i))]
  rfl


attribute [local instance] jointBorel jointHaar
variable (D : Finset (Fin n)) (G : Graph n m)

theorem surface_perm (a : TestForm n (h+r) (t+s)) {u v : List (Fin m × Fin (h+r))}
    (hu : u.Perm v) (L : ℝ) : surface D G u.get a L = surface D G v.get a L := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p := by
    let Y := fun i : Fin m × Fin (h+r) => -yCoord i.2 (G.lift.anchoredEdgeMap i.1 p)
    have hs (w : List (Fin m × Fin (h+r))) : (w.map Y).prod = ∏ j, Y (w.get j) := by
      rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    exact (hs u).symm.trans (((hu.map Y).prod_eq).trans (hs v))
  simp only [surface,flow,field,source,he]

theorem surface_scale (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))
    (L : ℝ) (c : ℂ) : surface D G q (c • a) L = c * surface D G q a L := by
  have he (e : Fin m) (τ : Times m) :
      flow D G q (c • a) e τ = c * flow D G q a e τ := by
    rw [flow,flow,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [field,source,Pi.smul_apply,map_smul,smul_mul_assoc,smul_eq_mul]
    ring
  unfold surface
  split
  · rw [← rimFlux_mul]
    simp only [he,mul_left_comm c]
  · rw [mul_zero]

theorem surface_sum {ι : Type} (S : Finset ι) (a : ι → TestForm n (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty)
    (hc : 0 < r+s) (u : Fin k → Fin m × Fin (h+r)) {L : ℝ} (hL : 0 < L) :
    surface D G u (∑ i ∈ S, a i) L = ∑ i ∈ S, surface D G u (a i) L := by
  cases m with
  | zero => omega
  | succ m =>
    let d (i) : Diagram h t r s := ⟨n,m,k,D,hd,G,hg,a i,ha i,u⟩
    have hi := rim_sum (m := m) S hL (fun _ => 1) (fun i => (d i).vector)
      (fun i => slice_integrable (d i) hc hL)
    simp only [one_mul] at hi
    simp only [surface,ite_eq_left hL]
    refine Eq.trans (rim_congr hL ?_) hi
    intro e τ ht
    change _ = ∑ i ∈ S, (-1 : ℂ)^((h+t)*n+(r+s)*Dᶜ.card) * flow D G u (a i) e τ
    rw [← Finset.mul_sum]
    unfold flow
    rw [← integral_finsetSum S fun i _ => (dominated D u hg (ha i) ht (time e)).integrable]
    simp only [field,source,Finset.sum_apply,map_sum,Finset.sum_mul,Finset.smul_sum]

end HTProof.Graph.Defect
end
