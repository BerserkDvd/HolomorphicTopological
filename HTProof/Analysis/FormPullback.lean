module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Analysis.GrassmannShuffle
public import HTProof.Analysis.FormCalculus
public import HTProof.Analysis.TopWedge

/-!
# Pull-backs of forms and the differential

Layer A of `SPEC.md`: no graph and no field appears here. The differential of forms with values in a
Grassmann algebra commutes with the pull-backs along linear maps which respect the frames
(`Form.d_ext`, `Form.d_relabel`), and its square is zero (`Form.d_d`). Here `ext e` and `relabel e`
are the maps of the Grassmann algebras for an embedding `e` of the generators, and `relabel e` after
`ext e` is the identity (`Grassmann.relabel_ext`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open scoped Classical

namespace Grassmann
variable {J J' : Type} [LinearOrder J] [Fintype J] [LinearOrder J']

/-- A generator in front of a monomial which contains it. -/
theorem θ_mul_monomial_mem {c : J} {S : Finset J} (hc : c ∈ S) : θ c * monomial S = 0 := by
  rw [monomial_sorted]
  refine mul_list_prod_eq_zero _ (fun b hb => ?_) (List.mem_map_of_mem (by simpa using hc))
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  exact ⟨Pi.single j 1, rfl⟩

/-- A generator in front of a monomial which does not contain it. -/
theorem θ_mul_monomial {c : J} {S S' : Finset J} (hc : c ∉ S) (h : ∀ i, i ∈ S' ↔ i = c ∨ i ∈ S) :
    θ c * monomial S = (-1 : ℂ)^(S.filter (· < c)).card • monomial S' := by
  have hs (A : Finset J) (p : J → Prop) [DecidablePred p] : A.sort.filter p = (A.filter p).sort :=
    ((Finset.sortedLT_sort _).pairwise.filter _).sortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
      fun j => by simp
  have h1 : S'.filter (· = c) = {c} := by
    rw [Finset.filter_eq', ite_eq_left ((h c).mpr (.inl rfl))]
  have h2 : S'.filter (fun i => ¬ i = c) = S := by
    ext i
    simp only [Finset.mem_filter, h]
    exact ⟨fun hi => hi.1.resolve_left hi.2, fun hi => ⟨.inr hi, fun he => hc (he ▸ hi)⟩⟩
  have h3 := prod_map_ι_shuffle (fun j => j = c) (fun j => Pi.single j (1 : ℂ)) S'.sort
  rw [invCount_ordered _ _ (Finset.sortedLT_sort _).pairwise, Finset.sort_toFinset, hs, hs, h1, h2,
    Finset.sum_singleton, Finset.sort_singleton, List.map_singleton, List.prod_singleton] at h3
  rw [monomial_sorted S', monomial_sorted S]
  refine Eq.trans ?_ (congrArg _ h3).symm
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

omit [Fintype J] [LinearOrder J'] in
/-- The generators outside the image of `e` are set to zero by `relabel e`. -/
theorem relabel_θ_of_notMem (e : J' ↪ J) {j : J} (h : ∀ c, e c ≠ j) : relabel e (θ j) = 0 := by
  rw [θ, relabel_ι, show Pi.single j (1 : ℂ) ∘ e = 0 from
    funext fun c => Pi.single_eq_of_ne (h c) _, map_zero]

omit [LinearOrder J] [Fintype J] [LinearOrder J'] in
/-- The map `relabel e` after `ext e` is the identity. So `ext e` is injective. -/
theorem relabel_ext (e : J' ↪ J) (x : Grassmann J') : relabel e (ext e x) = x := by
  have h : (relabel e).comp (ext e) = AlgHom.id ℂ _ := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, ext_ι, relabel_ι,
      AlgHom.id_apply]
    exact congrArg _ (funext fun c => extLin_apply e.injective v c)
  exact DFunLike.congr_fun h x

end Grassmann

namespace Form
open Grassmann
variable {E E' J J' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J']
  (F : Frame E J) (F' : Frame E' J') (L : E →L[ℝ] E') {g : E' → ℂ} {x : E}

/-- The differential in coordinates. -/
theorem d_smul_const {f : E → ℂ} (hf : DifferentiableAt ℝ f x) (w : Grassmann J) :
    d F (fun y => f y • w) x = ∑ j, F.deriv j f x • (θ j * w) :=
  Finset.sum_congr rfl fun j _ => by rw [mapCoeff_deriv_smul_const F j w hf, mul_smul_comm]

/-- The differential commutes with the pull-back along a linear map `L` which takes the direction of
the generator `e c` to the direction of `c`, and all other directions to zero. -/
theorem d_ext (e : J' ↪ J) (h : ∀ c, L (F.re (e c)) = F'.re c ∧ L (F.im (e c)) = F'.im c)
    (h0 : ∀ j, (∀ c, e c ≠ j) → L (F.re j) = 0 ∧ L (F.im j) = 0)
    (hg : DifferentiableAt ℝ g (L x)) (w : Grassmann J') :
    DiffAt (fun x => ext e (g (L x) • w)) x ∧ d F (fun x => ext e (g (L x) • w)) x =
      ext e (d F' (fun y => g y • w) (L x)) := by
  have hd : HasFDerivAt (fun y => g (L y)) ((fderiv ℝ g (L x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  simp only [map_smul]
  refine ⟨diffAt_smul_const _ hd.differentiableAt, ?_⟩
  rw [d_smul_const F hd.differentiableAt, d_smul_const F' hg, map_sum]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun c => ?_).symm
  · simp [Frame.deriv_of_hasFDerivAt F j hd, h0 j fun c hc => hj ⟨c, hc⟩]
  · rw [map_smul, map_mul, ext_θ e.injective, Frame.deriv_of_hasFDerivAt F _ hd]
    simp only [ContinuousLinearMap.comp_apply, h c]
    rfl

/-- The same for a linear map `L` which takes the direction of `c` to the direction of `e c`. The
generators which are not in the image of `e` are set to zero. -/
theorem d_relabel (e : J ↪ J') (h : ∀ c, L (F.re c) = F'.re (e c) ∧ L (F.im c) = F'.im (e c))
    (hg : DifferentiableAt ℝ g (L x)) (w : Grassmann J') :
    d F (fun x => relabel e (g (L x) • w)) x = relabel e (d F' (fun y => g y • w) (L x)) := by
  have hd : HasFDerivAt (fun y => g (L y)) ((fderiv ℝ g (L x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  simp only [map_smul]
  rw [d_smul_const F hd.differentiableAt, d_smul_const F' hg, map_sum]
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun c => ?_
  · rw [map_smul, map_mul, relabel_θ_of_notMem e fun c hc => hj ⟨c, hc⟩, zero_mul, smul_zero]
  · rw [map_smul, map_mul, ← ext_θ e.injective, relabel_ext, Frame.deriv_of_hasFDerivAt F _ hd]
    simp only [ContinuousLinearMap.comp_apply, h c]
    rfl

/-- The differential of a sum of images under linear maps `M k`, which commute with the generators
up to the sign `ε`. -/
theorem d_sum_linear {κ : Type} [Fintype κ] (η : κ → Form E J) (hη : ∀ k, DiffAt (η k) x)
    (M : κ → Grassmann J →ₗ[ℂ] Grassmann J) (ε : ℂ)
    (hM : ∀ k c w, θ c * M k w = ε • M k (θ c * w)) :
    d F (fun y => ∑ k, M k (η k y)) x = ε • ∑ k, M k (d F (η k) x) := by
  simp only [d, dOn, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mapCoeff_deriv_sum F c Finset.univ _ fun k _ => diffAt_linear (M k) (hη k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mapCoeff_deriv_linear F c (M k) (hη k), hM]

/-- The square of the differential is zero. -/
theorem d_d {ω : Form E J} (hω : ∀ I, ContDiff ℝ (⊤ : ℕ∞) (coeff I ω)) : d F (d F ω) x = 0 := by
  have h2 (I) := (hω I).of_le (m := 2) (by simp)
  have h1 : d F ω =
      fun y => ∑ I, LinearMap.mulRight ℂ (monomial I) (d F (ofFun (coeff I ω)) y) := by
    funext y
    have := d_sum_linear F (x := y) (fun I => ofFun (coeff I ω))
      (fun I => diffAt_ofFun ((h2 I).differentiable (by simp) y))
      (fun I => LinearMap.mulRight ℂ (monomial I)) 1 fun I c w => by simp [mul_assoc]
    rw [one_smul] at this
    rw [← this]
    refine congrArg (fun η => d F η y) (funext fun z => ?_)
    conv_lhs => rw [eq_sum_coeff ω z]
    simp [ofFun, Algebra.smul_def]
  rw [h1, d_sum_linear F _ (fun I => diffAt_d_ofFun F (h2 I).contDiffAt) _ 1 fun I c w => by
    simp [mul_assoc]]
  simp [d_d_ofFun F (h2 _).contDiffAt]

end Form

theorem Form.d_eq_zero {E K : Type} [LinearOrder K] [Fintype K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Frame E K) : Form.d F (0 : Form E K) = 0 := by
  have h (I) : Form.coeff I (0 : Form E K) = fun _ => 0 := funext fun _ => map_zero _
  funext x
  simp [Form.d, Form.dOn, Form.mapCoeff, Form.ofCoeff, Frame.deriv, h]

end HTProof
end
