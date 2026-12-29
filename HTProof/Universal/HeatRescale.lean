module

public import HTProof.Universal.IntrinsicTest
public import HTProof.Universal.LargeTimes

/-!
# The integrand of a graph at two families of times

Layer U, for D1 in section 7 of `SPEC.md`. Let `t` and `t'` be positive times of an edge with the
position difference `x`, and let `κ = t' / t`. Then `x̄ / t = κ x̄ / t'` and `x / √t = √κ x / √t'`.
The one-forms `d(x̄^a / t)` and `d(x_b / √t)` at the time `t` are therefore `κ` and `√κ` times those
at the time `t'`, in which the component along `dt` is multiplied by `κ`. So the form of an edge
with `H` complex and `T` real dimensions satisfies

  `𝒫(x; t) = κ^H (√κ)^T exp((1/t' - 1/t) |x|²) S 𝒫(x; t')`,

where `S` is the algebra map which multiplies `dt` by `κ` and fixes the differentials of the
positions (`propagatorAlong_scaleTime`). For a graph the map `S` multiplies each `dt_e` by `κ_e`
(`timeFactor`). It is the same for all edges, so that the identity holds for products of edges:

* `Graph.anchoredForm_time`: for the integrand of a graph, and `Graph.zFactor_time`: for the factors
  `-x̄_e^a / t_e` of a word of holomorphic derivatives;
* `Graph.Defect.Intrinsic.product_time`: for a product of bulk edges and edges on a defect.

The inverse Gaussian depends on the times through `c_e = 1/t'_e - 1/t_e` only. It is absorbed into
the test form (`Graph.heatTest`). So a coefficient of the integral over the positions at the times
`t` is the coefficient at the times `t'` for another test form, times the number `heatFactor`
(`Graph.coeff_wA_time`, `Graph.Defect.Intrinsic.density_time`).

For `t' = t / (1 + t)` one has `κ = 1 / (1 + t)` and `c = 1`, so that the new test form does not
depend on the times (`Graph.coeff_wD_heat`, `Graph.Defect.Intrinsic.integratePos_heat`). It is test
data if the old one has compact support in the positions of all vertices (`IsTestData.heatTest`).
With the estimate `tendsto_face_large` this shows that the upper faces tend to zero for `L → ∞`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory

variable {H T : ℕ}

section Edge

/-- The map `(x, t) ↦ (x, κ t)` of spacetime with a Schwinger time. -/
def scaleTime (κ : ℝ) : SpaceTime H T →L[ℝ] SpaceTime H T :=
  (ContinuousLinearMap.fst ℝ (Space H T) ℝ).prod (κ • ContinuousLinearMap.snd ℝ (Space H T) ℝ)

@[simp] theorem scaleTime_apply (κ : ℝ) (q : SpaceTime H T) :
    scaleTime κ q = (q.1, κ * q.2) := rfl

variable {κ : ℝ} {q : SpaceTime H T}

theorem yCoord_scaleTime (hκ : 0 < κ) (a : Fin H) (q : SpaceTime H T) :
    yCoord a q = (κ : ℂ) * yCoord a (scaleTime κ q) := by
  have h : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  simp only [yCoord, scaleTime_apply, Complex.ofReal_mul]
  rw [← mul_div_assoc, mul_div_mul_left _ _ h]

theorem sCoord_scaleTime (hκ : 0 < κ) (b : Fin T) (q : SpaceTime H T) :
    sCoord b q = (√κ : ℂ) * sCoord b (scaleTime κ q) := by
  simp only [sCoord, scaleTime_apply, ← Complex.ofReal_mul]
  rw [Real.sqrt_mul hκ.le, ← mul_div_assoc, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hκ).ne']

theorem yD_scaleTime (hκ : 0 < κ) (a : Fin H) (hq : 0 < q.2) :
    yD a q = (κ : ℂ) • (yD a (scaleTime κ q)).comp (scaleTime κ) := by
  have hq' : (scaleTime κ q).2 ≠ 0 := (mul_pos hκ hq).ne'
  refine (hasFDerivAt_yCoord a hq.ne').unique ?_
  rw [show yCoord a = fun p : SpaceTime H T => (κ : ℂ) • yCoord a (scaleTime κ p) from
    funext (yCoord_scaleTime hκ a)]
  exact ((hasFDerivAt_yCoord a hq').comp q (scaleTime κ).hasFDerivAt).const_smul (κ : ℂ)

theorem sD_scaleTime (hκ : 0 < κ) (b : Fin T) (hq : 0 < q.2) :
    sD b q = (√κ : ℂ) • (sD b (scaleTime κ q)).comp (scaleTime κ) := by
  have hq' : 0 < (scaleTime κ q).2 := mul_pos hκ hq
  refine (hasFDerivAt_sCoord b hq).unique ?_
  rw [show sCoord b = fun p : SpaceTime H T => (√κ : ℂ) • sCoord b (scaleTime κ p) from
    funext (sCoord_scaleTime hκ b)]
  exact ((hasFDerivAt_sCoord b hq').comp q (scaleTime κ).hasFDerivAt).const_smul (√κ : ℂ)

/-- The weight without a shift is a Gaussian in the position. -/
theorem weightAt_zero (hq : 0 < q.2) :
    weightAt 0 q = (Real.pi ^ (-(T : ℝ) / 2) * Real.exp (-(Space.esq q.1 / q.2)) : ℝ) := by
  have hs (b : Fin T) : sCoord b q ^ 2 = ((q.1.2 b ^ 2 / q.2 : ℝ) : ℂ) := by
    rw [sCoord, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hq.le]
  have hy (a : Fin H) : q.1.1 a * yCoord a q = ((‖q.1.1 a‖ ^ 2 / q.2 : ℝ) : ℂ) := by
    rw [yCoord, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
  simp only [weightAt, Pi.zero_apply, add_zero, hs, hy]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Space.esq, add_div, Finset.sum_div, Finset.sum_div,
    neg_add_rev, sub_eq_add_neg]

theorem weightAt_scaleTime (hκ : 0 < κ) (hq : 0 < q.2) :
    weightAt 0 q = (Real.exp (((κ * q.2)⁻¹ - q.2⁻¹) * Space.esq q.1) : ℂ) *
      weightAt 0 (scaleTime κ q) := by
  rw [weightAt_zero hq, weightAt_zero (q := scaleTime κ q) (mul_pos hκ hq), ← Complex.ofReal_mul,
    mul_left_comm, ← Real.exp_add, scaleTime_apply]
  congr 4
  ring

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] [Fintype J]
  {F : Frame E J} {φ : E →L[ℝ] SpaceTime H T} {σ : J → ℂ}

/-- **The form of an edge at two times.** The points `p` and `p'` have the same position and the
times `t` and `κ t`. The hypothesis on `σ` says that the scaling of the time by `κ` multiplies the
component of a one-form along the generator `j` by `σ j`. -/
theorem propagatorAlong_scaleTime (hκ : 0 < κ)
    (hσ : ∀ l : SpaceTime H T →L[ℝ] ℂ,
      F.symVec ((l.comp (scaleTime κ)).comp φ) = σ * F.symVec (l.comp φ))
    {p p' : E} (hp : 0 < (φ p).2) (he : φ p' = scaleTime κ (φ p)) :
    propagatorAlong F φ 0 p =
      ((κ ^ H * √κ ^ T * Real.exp (((φ p').2⁻¹ - (φ p).2⁻¹) * Space.esq (φ p).1) : ℝ) : ℂ) •
        Grassmann.scale σ (propagatorAlong F φ 0 p') := by
  have hp' : 0 < (φ p').2 := by
    rw [he]
    exact mul_pos hκ hp
  have hv : vecsAlong F φ p =
      (List.ofFn fun a : Fin H => (κ : ℂ) • (σ * F.symVec ((yD a (φ p')).comp φ))) ++
        List.ofFn fun b : Fin T => (√κ : ℂ) • (σ * F.symVec ((sD b (φ p')).comp φ)) := by
    simp only [vecsAlong, he, yD_scaleTime hκ _ hp, sD_scaleTime hκ _ hp,
      ContinuousLinearMap.smul_comp, Frame.symVec_smul, hσ]
  have hw : weightAt 0 (φ p) =
      (Real.exp (((φ p').2⁻¹ - (φ p).2⁻¹) * Space.esq (φ p).1) : ℂ) * weightAt 0 (φ p') := by
    rw [he]
    exact weightAt_scaleTime hκ hp
  rw [propagatorAlong_apply F φ 0 hp, propagatorAlong_apply F φ 0 hp', hv, hw, map_smul,
    Grassmann.scale_prod]
  simp only [vecsAlong, List.map_append, List.map_ofFn, List.prod_append, Function.comp_def,
    map_smul, Grassmann.prod_ofFn_smul, smul_mul_smul_comm, smul_smul]
  congr 1
  push_cast
  ring

/-- An ordered product of multiples of scaled forms. -/
theorem Grassmann.prod_ofFn_scale {J : Type*} (σ : J → ℂ) {m : ℕ} {A B : Fin m → Grassmann J}
    {c : Fin m → ℂ} (h : ∀ e, A e = c e • Grassmann.scale σ (B e)) :
    (List.ofFn A).prod = (∏ e, c e) • Grassmann.scale σ (List.ofFn B).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, h 0,
      ih (fun e => h e.succ), Fin.prod_univ_succ, map_mul, smul_mul_smul_comm]

end Edge

section Graphs

variable {n m k H' T' : ℕ}

/-- The factors of the generators: `κ e` for `dt_e`, and one for the differentials of the
positions. -/
def timeFactor (κ : Fin m → ℝ) (j : GraphDir n m H T) : ℂ :=
  match ofLex j with
  | Sum.inl _ => 1
  | Sum.inr e => κ e

/-- The position of `φ (x, t)` does not depend on `t`, and its time is `t e`. This holds by
definition for the maps `Graph.edgeMap` and `Graph.anchoredEdgeMap` of the edge `e` of a graph, and
for their projections to the directions along a defect. -/
def IsEdge (e : Fin m) (φ : GraphSpace n m H T →L[ℝ] SpaceTime H' T') : Prop :=
  ∀ x t, φ (x, t) = ((φ (x, 0)).1, t e)

variable {e : Fin m} {φ : GraphSpace n m H T →L[ℝ] SpaceTime H' T'}

theorem IsEdge.symVec (hφ : IsEdge e φ) (κ : Fin m → ℝ) (l : SpaceTime H' T' →L[ℝ] ℂ) :
    (graphFrame n m H T).symVec ((l.comp (scaleTime (κ e))).comp φ) =
      timeFactor κ * (graphFrame n m H T).symVec (l.comp φ) := by
  funext j
  simp only [Frame.symVec, ContinuousLinearMap.comp_apply, Pi.mul_apply]
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨i, rfl⟩
  · have hz (x : Fin n → Space H T) : scaleTime (κ e) (φ (x, 0)) = φ (x, 0) := by
      rw [hφ x 0]
      simp
    change l (scaleTime (κ e) (φ (_, 0))) + Complex.I * l (scaleTime (κ e) (φ (_, 0))) = 1 * _
    rw [hz, hz, one_mul]
    rfl
  · have h0 : (φ (0, 0)).1 = 0 := by
      rw [show ((0 : Fin n → Space H T), (0 : Fin m → ℝ)) = 0 from rfl, map_zero]
      rfl
    have h1 : scaleTime (κ e) (φ (0, Pi.single i 1)) = κ i • φ (0, Pi.single i 1) := by
      rw [hφ, h0]
      by_cases hi : e = i
      · subst hi
        simp
      · simp [hi]
    change l (scaleTime (κ e) (φ (0, Pi.single i 1))) + Complex.I * l (scaleTime (κ e) (φ 0)) =
      κ i * (l (φ (0, Pi.single i 1)) + Complex.I * l (φ 0))
    rw [h1, map_smul, map_zero, map_zero, map_zero, Complex.real_smul, mul_zero, add_zero, add_zero]

variable {t t' : Fin m → ℝ}

/-- **The form of an edge of a graph at two families of times.** The generators of the frame are
among those of the graph, by the map `ρ`. -/
theorem IsEdge.propagatorAlong_time {J : Type*} [LinearOrder J] [Fintype J]
    {F : Frame (GraphSpace n m H T) J} {ρ : J → GraphDir n m H T}
    (hF : ∀ j, F.re j = (graphFrame n m H T).re (ρ j) ∧ F.im j = (graphFrame n m H T).im (ρ j))
    (hφ : IsEdge e φ) (x : Fin n → Space H T) (ht : ∀ e, 0 < t e) (ht' : ∀ e, 0 < t' e) :
    propagatorAlong F φ 0 (x, t) =
      (((t' e / t e) ^ H' * √(t' e / t e) ^ T' *
        Real.exp (((t' e)⁻¹ - (t e)⁻¹) * Space.esq (φ (x, 0)).1) : ℝ) : ℂ) •
        Grassmann.scale (timeFactor (fun i => t' i / t i) ∘ ρ) (propagatorAlong F φ 0 (x, t')) := by
  have hs (l : SpaceTime H' T' →L[ℝ] ℂ) :
      F.symVec ((l.comp (scaleTime (t' e / t e))).comp φ) =
        (timeFactor (fun i => t' i / t i) ∘ ρ) * F.symVec (l.comp φ) := by
    have h1 (f : GraphSpace n m H T →L[ℝ] ℂ) : F.symVec f = (graphFrame n m H T).symVec f ∘ ρ :=
      funext fun j => by simp only [Frame.symVec, Function.comp_apply, (hF j).1, (hF j).2]
    rw [h1, h1, hφ.symVec fun i => t' i / t i]
    rfl
  have h2 (τ : Fin m → ℝ) : (φ (x, τ)).2 = τ e := by rw [hφ]
  have h := propagatorAlong_scaleTime (div_pos (ht' e) (ht e)) hs (p := (x, t)) (p' := (x, t'))
    (by rw [h2]; exact ht e)
    (by rw [hφ x t, hφ x t', scaleTime_apply, div_mul_cancel₀ _ (ht e).ne'])
  rwa [h2, h2, show (φ (x, t)).1 = (φ (x, 0)).1 by rw [hφ]] at h

/-- **The factors of a word of holomorphic derivatives at two families of times.** -/
theorem Graph.zFactor_time (G : Graph (n+1) m) (q : Fin k → Fin m × Fin H)
    (x : Fin n → Space H T) (ht : ∀ e, 0 < t e) (ht' : ∀ e, 0 < t' e) :
    G.zFactor q (x, t) = ((∏ i, t' (q i).1 / t (q i).1 : ℝ) : ℂ) * G.zFactor q (x, t') := by
  rw [Graph.zFactor, Graph.zFactor, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [yCoord_scaleTime (div_pos (ht' (q i).1) (ht (q i).1)), ← mul_neg]
  congr 3
  refine Prod.ext rfl ?_
  exact div_mul_cancel₀ _ (ht _).ne'

/-- **The integrand of a graph at two families of times.** -/
theorem Graph.anchoredForm_time (G : Graph (n+1) m) (x : Fin n → Space H T)
    (ht : ∀ e, 0 < t e) (ht' : ∀ e, 0 < t' e) :
    G.anchoredForm 0 0 (x, t) =
      (((∏ e, (t' e / t e) ^ H * √(t' e / t e) ^ T) *
        Real.exp (∑ e, ((t' e)⁻¹ - (t e)⁻¹) * Space.esq (G.anchoredDiff x e)) : ℝ) : ℂ) •
        Grassmann.scale (timeFactor fun e => t' e / t e) (G.anchoredForm 0 0 (x, t')) := by
  have h (e : Fin m) := IsEdge.propagatorAlong_time (F := graphFrame n m H T) (ρ := id)
    (φ := G.anchoredEdgeMap (H := H) (T := T) e) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) x ht ht'
  have hw (p : GraphSpace n m H T) : planeWave (0 : Fin n → Fin H → ℂ) p = 1 := by
    simp [planeWave]
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, hw, map_one, one_mul, Pi.list_prod_apply,
    List.map_ofFn, Function.comp_def]
  refine (Grassmann.prod_ofFn_scale _ h).trans ?_
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, ← Real.exp_sum]
  rfl

theorem prod_fibreSet_time (K : Finset (Fin m)) (κ : Fin m → ℝ) :
    ∏ j ∈ GraphDir.fibreSet (n := n) (H := H) (T := T) K, timeFactor κ j =
      ((∏ e ∈ K, κ e : ℝ) : ℂ) := by
  have hi : Function.Injective (GraphDir.time : Fin m → GraphDir n m H T) := fun _ _ h =>
    GraphDir.time_inj.mp h
  refine Eq.trans ?_ ((Finset.prod_image (s := K) (g := GraphDir.time) hi.injOn
    (f := timeFactor (n := n) (H := H) (T := T) κ)).trans (Complex.ofReal_prod _ _).symm)
  refine (Finset.prod_subset Finset.subset_union_right fun j hj hn => ?_).symm
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩
  · rfl
  · exact absurd (Finset.mem_image_of_mem _ ((GraphDir.time_mem_fibreSet K e).mp hj)) hn

/-- **The coefficients of the integral of test data at two families of times.** -/
theorem Graph.coeff_wA_time (G : Graph (n+1) m) (a : TestForm n H T) (q : Fin k → Fin m × Fin H)
    (ht : ∀ e, 0 < t e) (ht' : ∀ e, 0 < t' e) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wA a q t) =
      (heatFactor (fun _ => H) (fun _ => T) (fun i => (q i).1) K (fun e => t' e / t e) : ℂ) *
        Grassmann.coeff K (G.wA (G.heatTest (fun e => (t' e)⁻¹ - (t e)⁻¹) a) q t') := by
  rw [G.coeff_wA_eq_integral, G.coeff_wA_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let σ := timeFactor (n := n) (H := H) (T := T) fun e => t' e / t e
  have hp : posEmbed (a x) = Grassmann.scale σ (posEmbed (a x)) :=
    (scale_posEmbed σ (fun _ => rfl) (a x)).symm
  have hc (y : Grassmann (GraphDir n m H T)) := coeff_fibreMap_scale K σ y
  simp only [LinearMap.comp_apply, σ, prod_fibreSet_time] at hc
  simp only [G.zFactor_time q x ht ht', G.anchoredForm_time x ht ht', Graph.heatTest, map_smul,
    mul_smul_comm, smul_mul_assoc, smul_eq_mul]
  conv_lhs => rw [hp, ← map_mul, hc]
  rw [heatFactor]
  push_cast
  ring

/-- **The coefficients of `w_Γ[a]` at the times `t` and `t / (1 + t)`.** The test form `a` depends
on the positions of all vertices. The new one is `a` times `exp (∑_e |x_e|²)`. -/
theorem Graph.coeff_wD_heat (G : Graph n m) (a : TestForm n H T) (q : Fin k → Fin m × Fin H)
    (ht : ∀ e, 0 < t e) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wD a q t) =
      (heatFactor (fun _ => H) (fun _ => T) (fun i => (q i).1) K (heatRatio t) : ℂ) *
        Grassmann.coeff K (G.wD (G.lift.heatTest (fun _ => 1) a) q (heatTimes t)) := by
  rw [G.wD_eq_wA, G.wD_eq_wA, G.lift.coeff_wA_time a q ht (heatTimes_pos ht) K,
    heatTimes_div ht, heatTimes_inv_sub ht]

end Graphs

namespace Graph.Defect.Intrinsic

open Grassmann
open scoped Classical

variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}

/-- The number of complex dimensions of the edge `e`: `h` for an edge on the defect, one of the set
`E`, and `h + r` for a bulk edge. -/
def holDim (E : Finset (Fin m)) (h r : ℕ) (e : Fin m) : ℕ := if e ∈ E then h else h+r

/-- The number of real dimensions of the edge `e`. -/
def realDim (E : Finset (Fin m)) (t s : ℕ) (e : Fin m) : ℕ := if e ∈ E then t else t+s

theorem edgeDim_pos (hd : 0 < h+t) (E : Finset (Fin m)) (r s : ℕ) (e : Fin m) :
    0 < holDim E h r e + realDim E t s e := by
  unfold holDim realDim
  split_ifs <;> omega

variable {τ τ' : Times m} {x : Positions n (h+r) (t+s)}

/-- **The form of a bulk edge or an edge on the defect at two families of times.** -/
theorem edge_time (hE : E ⊆ G.edgeSet D) (hx : On D (x, τ)) (hτ : ∀ e, 0 < τ e)
    (hτ' : ∀ e, 0 < τ' e) (e : Fin m) :
    edge D G E h t r s e 0 (x, τ) =
      (((τ' e / τ e) ^ holDim E h r e * √(τ' e / τ e) ^ realDim E t s e *
        Real.exp (((τ' e)⁻¹ - (τ e)⁻¹) * Space.esq (x (G.src e) - x (G.tgt e))) : ℝ) : ℂ) •
        scale (timeFactor (fun i => τ' i / τ i) ∘ Subtype.val)
          (edge D G E h t r s e 0 (x, τ')) := by
  unfold edge holDim realDim
  split_ifs with he
  · have hm : G.src e ∈ D ∧ G.tgt e ∈ D := by
      simpa [Graph.edgeSet, Graph.mem_edgeList] using hE he
    have h1 := IsEdge.propagatorAlong_time (F := frame D m h t r s) (ρ := Subtype.val)
      (φ := (along h t r s).comp (G.edgeMap e)) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) x hτ hτ'
    have h2 : Space.esq (((along h t r s).comp (G.edgeMap (H := h+r) (T := t+s) e)) (x, 0)).1 =
        Space.esq (x (G.src e) - x (G.tgt e)) := by
      have h3 (a : Fin r) : (x (G.src e)).1 (Fin.natAdd h a) = 0 ∧
        (x (G.tgt e)).1 (Fin.natAdd h a) = 0 := ⟨(hx _ hm.1).1 a, (hx _ hm.2).1 a⟩
      have h4 (b : Fin s) : (x (G.src e)).2 (Fin.natAdd t b) = 0 ∧
        (x (G.tgt e)).2 (Fin.natAdd t b) = 0 := ⟨(hx _ hm.1).2 b, (hx _ hm.2).2 b⟩
      simp [Space.esq, along, block_apply, Fin.sum_univ_add, h3, h4]
    rwa [h2] at h1
  · exact IsEdge.propagatorAlong_time (F := frame D m h t r s) (ρ := Subtype.val)
      (φ := G.edgeMap e) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) x hτ hτ'

theorem lift_diff (G : Graph n m) (x : Fin n → Space H T) (e : Fin m) :
    G.lift.anchoredDiff x e = x (G.src e) - x (G.tgt e) := by
  rw [Graph.anchoredDiff_apply]
  exact congrArg₂ (· - ·) (anchorPos_castSucc x _) (anchorPos_castSucc x _)

/-- **A product of bulk edges and edges on the defect at two families of times.** -/
theorem product_time (hE : E ⊆ G.edgeSet D) (hx : On D (x, τ)) (hτ : ∀ e, 0 < τ e)
    (hτ' : ∀ e, 0 < τ' e) :
    product D G E h t r s 0 (x, τ) =
      (((∏ e, (τ' e / τ e) ^ holDim E h r e * √(τ' e / τ e) ^ realDim E t s e) *
        Real.exp (∑ e, ((τ' e)⁻¹ - (τ e)⁻¹) * Space.esq (G.lift.anchoredDiff x e)) : ℝ) : ℂ) •
        scale (timeFactor (fun i => τ' i / τ i) ∘ Subtype.val)
          (product D G E h t r s 0 (x, τ')) := by
  simp only [product, Pi.list_prod_apply, List.map_ofFn, Function.comp_def, Pi.zero_apply]
  refine (Grassmann.prod_ofFn_scale _ (edge_time hE hx hτ hτ')).trans ?_
  simp only [← Complex.ofReal_prod, Finset.prod_mul_distrib, ← Real.exp_sum, lift_diff]
  rfl

/-- The map of generators fixes the restriction of a form in the positions. -/
theorem scale_pullForm (κ : Fin m → ℝ) (y : Grassmann (PosDir n (h+r) (t+s))) :
    scale (timeFactor κ ∘ Subtype.val) (pullForm D m h t r s y) = pullForm D m h t r s y :=
  (relabel_scale Subtype.val (timeFactor κ) (posEmbed y)).symm.trans
    (congrArg _ (scale_posEmbed _ (fun _ => rfl) y))

theorem prod_output_time (K : Finset (Fin m)) (κ : Fin m → ℝ) :
    ∏ j ∈ output D h t r s K, timeFactor κ j.val = ((∏ e ∈ K, κ e : ℝ) : ℂ) := by
  let c (e : Fin m) : Dir D m h t r s :=
    ⟨GraphDir.time e, fun v _ _ => (GraphDir.pos_ne_time v _ e).symm⟩
  have hi : Function.Injective c := fun _ _ he => GraphDir.time_inj.mp (congrArg Subtype.val he)
  refine Eq.trans ?_ ((Finset.prod_image (s := K) (g := c) hi.injOn
    (f := fun j => timeFactor κ j.val)).trans (Complex.ofReal_prod _ _).symm)
  refine (Finset.prod_subset (fun j hj => ?_) fun j hj hn => ?_).symm
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => GraphDir.time_inj.mp hi ▸ he⟩
  · rcases GraphDir.cases j.val with ⟨v, i, hv⟩ | ⟨e, he⟩
    · rw [hv]
      rfl
    · exact absurd (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp hj).2 e he, Subtype.ext he.symm⟩)
        hn

/-- **The density of a graph with defect edges at two families of times.** -/
theorem density_time {G : Graph n (m+1)} {E : Finset (Fin (m+1))} (hE : E ⊆ G.edgeSet D)
    (u : Fin k → Fin (m+1) × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (K : Finset (Fin (m+1)))
    (z : JointSpace n Dᶜ.card h t r s) {τ τ' : Times (m+1)} (hτ : ∀ e, 0 < τ e)
    (hτ' : ∀ e, 0 < τ' e) :
    density D G E h t r s u a K (z, τ) =
      (heatFactor (holDim E h r) (realDim E t s) (fun i => (u i).1) K (fun e => τ' e / τ e) : ℂ) *
        density D G E h t r s u (G.lift.heatTest (fun e => (τ' e)⁻¹ - (τ e)⁻¹) a) K (z, τ') := by
  have hp := (scale_pullForm (D := D) (fun e => τ' e / τ e) (a (merge D h t r s z))).symm
  simp only [density, ambient, G.lift.zFactor_time u _ hτ hτ', Graph.heatTest, map_smul,
    product_time hE (on_ambient D (z, τ)) hτ hτ', mul_smul_comm, smul_mul_assoc, smul_eq_mul]
  conv_lhs => rw [hp, ← map_mul, coeff_scale]
  rw [show ∏ j ∈ output D h t r s K, (timeFactor (fun e => τ' e / τ e) ∘ Subtype.val) j = _ from
    prod_output_time K _, heatFactor]
  push_cast
  ring

/-- **The integral over the positions at the times `t` and `t / (1 + t)`.** -/
theorem integratePos_heat {G : Graph n (m+1)} {E : Finset (Fin (m+1))} (hE : E ⊆ G.edgeSet D)
    (u : Fin k → Fin (m+1) × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (K : Finset (Fin (m+1)))
    {τ : Times (m+1)} (hτ : ∀ e, 0 < τ e) :
    integratePos (density D G E h t r s u a K) τ =
      (heatFactor (holDim E h r) (realDim E t s) (fun i => (u i).1) K (heatRatio τ) : ℂ) *
        integratePos (density D G E h t r s u (G.lift.heatTest (fun _ => 1) a) K)
          (heatTimes τ) := by
  simp only [integratePos, density_time hE u a K _ hτ (heatTimes_pos hτ), heatTimes_div hτ,
    heatTimes_inv_sub hτ, integral_const_mul]

end Graph.Defect.Intrinsic

end HTProof
end
