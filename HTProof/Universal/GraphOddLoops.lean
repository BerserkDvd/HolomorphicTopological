module

public import HTProof.Universal.GraphConverge
public import HTProof.Universal.GraphLoops
public import HTProof.Analysis.LinearChange

/-!
# The weights of graphs with an odd number of loops

Layer U, for statement U6 of `SPEC.md`, section 3. If there is at least one topological direction,
the weight of a graph with an odd number of loops is zero (`Graph.I_odd_loops`), with all
derivatives in the shifts. For the proof one topological coordinate is reflected in all positions.
Every propagator changes its sign (`TopologicalReflection.propagatorAlong_refST`). The integral over
the differentials of the positions changes its sign for every vertex which is integrated
(`TopologicalReflection.fibreMap_ref`). The factors for the derivatives in the shifts do not change
(`TopologicalReflection.zFactor_refG`).

The argument is that of Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, section "Two-Dimensional
Topological B-Twist", and Gaiotto–Kulp–Wu, arXiv:2403.13049, section "A Projective Perspective and a
Non-Renormalization Theorem". For Laman graphs the result is Proposition 3.23 of Wang–Williams,
arXiv:2407.08667v3.
-/

@[expose] public section

namespace HTProof
open Complex MeasureTheory
variable {n m k H T : ℕ}
namespace TopologicalReflection

/-- The sign of the topological direction `b` under the reflection of the direction `b₀`. -/
def refSign (b₀ b : Fin T) : ℝ := if b = b₀ then -1 else 1

/-- The square of the sign `refSign` is one. -/
theorem refSign_mul_self (b₀ b : Fin T) : refSign b₀ b * refSign b₀ b = 1 := by
  unfold refSign
  split <;> norm_num

/-- The product of the signs over the topological directions is minus one. -/
theorem prod_refSign (b₀ : Fin T) : ∏ b, (refSign b₀ b : ℂ) = -1 := by
  have h : ∀ b, (refSign b₀ b : ℂ) = if b = b₀ then (-1 : ℂ) else 1 := fun b => by
    unfold refSign
    split <;> simp
  simp only [h, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The reflection of the topological coordinate `b₀` of spacetime. -/
noncomputable def refS (b₀ : Fin T) : Space H T →L[ℝ] Space H T :=
  (ContinuousLinearMap.id ℝ (Fin H → ℂ)).prodMap
    (ContinuousLinearMap.pi fun b =>
      refSign b₀ b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) b)

theorem refS_apply (b₀ : Fin T) (x : Space H T) :
    refS b₀ x = (x.1, fun b => refSign b₀ b * x.2 b) := rfl

/-- The reflection is an involution. -/
theorem refS_refS (b₀ : Fin T) (x : Space H T) : refS b₀ (refS b₀ x) = x := by
  refine Prod.ext rfl (funext fun b => ?_)
  simp only [refS_apply]
  rw [← mul_assoc, refSign_mul_self, one_mul]

/-- The reflection of the topological coordinate `b₀`, with the Schwinger time fixed. -/
noncomputable def refST (b₀ : Fin T) : SpaceTime H T →L[ℝ] SpaceTime H T :=
  (refS b₀).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem refST_apply (b₀ : Fin T) (q : SpaceTime H T) : refST b₀ q = (refS b₀ q.1, q.2) := rfl

theorem yCoord_refST (b₀ : Fin T) (a : Fin H) (q : SpaceTime H T) :
    yCoord a (refST b₀ q) = yCoord a q := rfl

theorem sCoord_refST (b₀ b : Fin T) (q : SpaceTime H T) :
    sCoord b (refST b₀ q) = (refSign b₀ b : ℂ) * sCoord b q := by
  simp only [sCoord, refST_apply, refS_apply]
  push_cast
  ring

/-- The weight does not change under the reflection. -/
theorem weightAt_refST (b₀ : Fin T) (z : Fin H → ℂ) (q : SpaceTime H T) :
    weightAt z (refST b₀ q) = weightAt z q := by
  have h : ∀ b, sCoord b (refST b₀ q) ^ 2 = sCoord b q ^ 2 := fun b => by
    rw [sCoord_refST, mul_pow, ← Complex.ofReal_pow, pow_two, refSign_mul_self,
      Complex.ofReal_one, one_mul]
  simp only [weightAt, h, yCoord_refST]
  rfl

/-- Scalars come out of an ordered product. -/
theorem prod_ofFn_sign {J : Type*} {k : ℕ} (ε : Fin k → ℂ) (u : Fin k → Grassmann J) :
    (List.ofFn fun i => ε i • u i).prod = (∏ i, ε i) • (List.ofFn u).prod := by
  rw [List.ofFn_eq_map, Grassmann.prod_map_smul', ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    List.prod_ofFn]

section Along

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] [Fintype J]

/-- The differential of the function `s` of a direction along a reflected map. -/
theorem d_sCoord_refST (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (b₀ b : Fin T) (p : E) :
    Form.d F (Form.ofFun fun p => sCoord b (refST b₀ (φ p))) p =
      (refSign b₀ b : ℂ) • Form.d F (Form.ofFun fun p => sCoord b (φ p)) p := by
  by_cases h : b = b₀
  · have hf : (fun p : E => sCoord b (refST b₀ (φ p))) = fun p => -sCoord b (φ p) :=
      funext fun p => by
        rw [sCoord_refST]
        simp [refSign, h]
    rw [hf, Form.d_ofFun_neg]
    simp [refSign, h]
  · have hf : (fun p : E => sCoord b (refST b₀ (φ p))) = fun p => sCoord b (φ p) :=
      funext fun p => by
        rw [sCoord_refST]
        simp [refSign, h]
    rw [hf]
    simp [refSign, h]

/-- The propagator along a map followed by the reflection is minus the propagator along the
map. -/
theorem propagatorAlong_refST (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ)
    (b₀ : Fin T) (p : E) :
    propagatorAlong F ((refST b₀).comp φ) z p = -propagatorAlong F φ z p := by
  simp only [propagatorAlong, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply, formsAlong,
    List.map_ofFn, List.prod_append, Function.comp_def, ContinuousLinearMap.comp_apply,
    weightAt_refST, yCoord_refST, d_sCoord_refST]
  rw [prod_ofFn_sign, prod_refSign, neg_one_smul, mul_neg, mul_neg]

end Along

/-- The factor of a generator of spacetime under the reflection. -/
noncomputable def refFactorS (b₀ : Fin T) (i : Fin H ⊕ₗ Fin T) : ℂ :=
  match ofLex i with
  | Sum.inl _ => 1
  | Sum.inr b => (refSign b₀ b : ℂ)

/-- The derivatives of the frame of spacetime after the reflection. -/
theorem frame_refS (b₀ : Fin T) (Λ : Space H T →ₗ[ℝ] ℂ) (i : Fin H ⊕ₗ Fin T) :
    Λ (refS b₀ ((frame H T).re (Sum.inlₗ i)).1) + I * Λ (refS b₀ ((frame H T).im (Sum.inlₗ i)).1)
      = refFactorS b₀ i
        * (Λ ((frame H T).re (Sum.inlₗ i)).1 + I * Λ ((frame H T).im (Sum.inlₗ i)).1) := by
  revert i
  refine Lex.rec ?_
  rintro (a | b)
  · have h1 (ξ : Fin H → ℂ) : refS b₀ ((ξ, 0) : Space H T) = (ξ, 0) :=
      Prod.ext rfl (funext fun b => by simp [refS_apply])
    change Λ (refS b₀ ((Pi.single a (1 / 2 : ℂ), 0) : Space H T))
        + I * Λ (refS b₀ ((Pi.single a (I / 2 : ℂ), 0) : Space H T))
      = 1 * (Λ ((Pi.single a (1 / 2 : ℂ), 0) : Space H T)
          + I * Λ ((Pi.single a (I / 2 : ℂ), 0) : Space H T))
    rw [h1, h1, one_mul]
  · have h1 : refS b₀ ((0, Pi.single b (1 : ℝ)) : Space H T)
        = refSign b₀ b • ((0, Pi.single b (1 : ℝ)) : Space H T) := by
      refine Prod.ext (by simp [refS_apply]) (funext fun b' => ?_)
      by_cases h : b' = b
      · subst h
        simp [refS_apply]
      · simp [refS_apply, h]
    change Λ (refS b₀ ((0, Pi.single b (1 : ℝ)) : Space H T)) + I * Λ (refS b₀ (0 : Space H T))
      = (refSign b₀ b : ℂ) * (Λ ((0, Pi.single b (1 : ℝ)) : Space H T) + I * Λ (0 : Space H T))
    rw [h1, map_zero, map_zero, map_smul, Complex.real_smul, mul_zero, add_zero, add_zero]

/-- The reflection of the topological coordinate `b₀` of all the positions. -/
noncomputable def refG (b₀ : Fin T) : GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  ((ContinuousLinearMap.pi fun v : Fin n =>
      (refS b₀).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v)).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

theorem refG_apply (b₀ : Fin T) (p : GraphSpace n m H T) :
    refG b₀ p = (fun v => refS b₀ (p.1 v), p.2) := rfl

/-- The reflection of all the positions is an involution. -/
theorem refG_refG (b₀ : Fin T) (p : GraphSpace n m H T) : refG b₀ (refG b₀ p) = p :=
  Prod.ext (funext fun v => refS_refS b₀ (p.1 v)) rfl

theorem refG_single (b₀ : Fin T) (v : Fin n) (ξ : Space H T) :
    refG b₀ ((Pi.single v ξ, 0) : GraphSpace n m H T) = (Pi.single v (refS b₀ ξ), 0) := by
  refine Prod.ext (funext fun w => ?_) rfl
  by_cases h : w = v
  · subst h
    simp [refG_apply]
  · simp [refG_apply, h]

/-- The factor of a generator under the reflection. -/
noncomputable def refFactor (b₀ : Fin T) (j : GraphDir n m H T) : ℂ :=
  match ofLex j with
  | Sum.inl p => refFactorS b₀ (ofLex p).2
  | Sum.inr _ => 1

/-- The vector of the symbol of a derivative composed with the reflection. -/
theorem symVec_comp_refG (b₀ : Fin T) (L : GraphSpace n m H T →L[ℝ] ℂ)
    (j : GraphDir n m H T) :
    (graphFrame n m H T).symVec (L.comp (refG b₀)) j
      = refFactor b₀ j * (graphFrame n m H T).symVec L j := by
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have h := frame_refS b₀ ((L : GraphSpace n m H T →ₗ[ℝ] ℂ)
      ∘ₗ LinearMap.inl ℝ (Fin n → Space H T) (Fin m → ℝ)
      ∘ₗ LinearMap.single ℝ (fun _ : Fin n => Space H T) v) i
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.single_apply,
      ContinuousLinearMap.coe_coe, ← refG_single] at h
    exact h
  · have h1 : refG b₀ ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T) = (0, Pi.single e 1) :=
      Prod.ext (funext fun v => map_zero (refS b₀)) rfl
    change L (refG b₀ ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T))
        + I * L (refG b₀ (0 : GraphSpace n m H T))
      = 1 * (L ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T) + I * L (0 : GraphSpace n m H T))
    rw [h1, map_zero, one_mul]

/-- The propagator along a map which commutes with the reflections, at the reflected
point. -/
theorem propagatorAlong_refG (b₀ : Fin T) (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : φ.comp (refG b₀) = (refST b₀).comp φ) (z : Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : 0 < (φ p).2) :
    propagatorAlong (graphFrame n m H T) φ z (refG b₀ p)
      = -Grassmann.scale (refFactor b₀) (propagatorAlong (graphFrame n m H T) φ z p) := by
  have hM : ∀ L : GraphSpace n m H T →L[ℝ] ℂ, (graphFrame n m H T).symVec (L.comp (refG b₀))
      = LinearMap.mulLeft ℂ (refFactor b₀) ((graphFrame n m H T).symVec L) :=
    fun L => funext fun j => symVec_comp_refG b₀ L j
  have h1 := propagatorAlong_comp_linear (graphFrame n m H T) (graphFrame n m H T) (refG b₀)
    (LinearMap.mulLeft ℂ (refFactor b₀)) hM φ z (p := refG b₀ p) (by
      rw [refG_refG]
      exact hp)
  rw [refG_refG, hφ, propagatorAlong_refST] at h1
  rw [← neg_eq_iff_eq_neg]
  exact h1

theorem anchorPos_ref (b₀ : Fin T) (x : Fin n → Space H T) (v : Fin (n + 1)) :
    anchorPos n H T (fun w => refS b₀ (x w)) v = refS b₀ (anchorPos n H T x v) := by
  refine Fin.lastCases ?_ (fun u => ?_) v
  · rw [anchorPos_last, anchorPos_last, map_zero]
  · rw [anchorPos_castSucc, anchorPos_castSucc]

/-- The edge maps commute with the reflections. -/
theorem anchoredEdgeMap_comp_refG (G : Graph (n + 1) m) (e : Fin m) (b₀ : Fin T) :
    (G.anchoredEdgeMap (H := H) (T := T) e).comp (refG b₀)
      = (refST b₀).comp (G.anchoredEdgeMap e) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
  change anchorPos n H T (fun w => refS b₀ (p.1 w)) (G.src e)
      - anchorPos n H T (fun w => refS b₀ (p.1 w)) (G.tgt e)
    = refS b₀ (anchorPos n H T p.1 (G.src e) - anchorPos n H T p.1 (G.tgt e))
  rw [anchorPos_ref, anchorPos_ref, map_sub]

/-- The plane wave depends only on the holomorphic coordinates, so it does not change. -/
theorem planeWave_refG (lam : Fin n → Fin H → ℂ) (b₀ : Fin T) (p : GraphSpace n m H T) :
    planeWave lam (refG b₀ p) = planeWave lam p := rfl

/-- The factor of the derivatives with respect to the shifts does not change. -/
theorem zFactor_refG (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H) (b₀ : Fin T)
    (p : GraphSpace n m H T) : G.zFactor q (refG b₀ p) = G.zFactor q p := by
  unfold Graph.zFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := DFunLike.congr_fun (anchoredEdgeMap_comp_refG (H := H) G (q i).1 b₀) p
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
  rw [h, yCoord_refST]

/-- The graph integrand at the reflected point is `(-1)^m` times the integrand with the
generators multiplied by their factors. -/
theorem anchoredForm_refG (G : Graph (n + 1) m) (b₀ : Fin T) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    G.anchoredForm lam z (refG b₀ p)
      = (-1 : ℂ) ^ m • Grassmann.scale (refFactor b₀) (G.anchoredForm lam z p) := by
  have hedge : ∀ e, propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e)
        (refG b₀ p)
      = (-1 : ℂ) • Grassmann.scale (refFactor b₀)
          (propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e) p) := fun e => by
    rw [propagatorAlong_refG b₀ _ (anchoredEdgeMap_comp_refG G e b₀) (z e) (hp e),
      neg_one_smul]
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply, List.map_ofFn,
    Function.comp_def, hedge, planeWave_refG]
  rw [Grassmann.prod_ofFn_smul, map_mul, AlgHom.commutes, map_list_prod, List.map_ofFn,
    mul_smul_comm]
  rfl

/-- The product of the factors of the differentials of the positions. -/
theorem prod_refFactor_posList (b₀ : Fin T) :
    ((GraphDir.posList : List (GraphDir n m H T)).map (refFactor b₀)).prod = (-1 : ℂ) ^ n := by
  have hblock : ∀ v : Fin n,
      (((List.ofFn fun a : Fin H => (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
          ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (refFactor b₀)).prod
        = -1 := fun v => by
    have ha : ∀ a : Fin H, refFactor b₀ (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T) = 1 :=
      fun a => rfl
    have hb : ∀ b : Fin T, refFactor b₀ (GraphDir.pos v (Sum.inrₗ b) : GraphDir n m H T)
        = (refSign b₀ b : ℂ) := fun b => rfl
    simp only [List.map_append, List.map_ofFn, List.prod_append, Function.comp_def, ha, hb,
      List.prod_ofFn, Finset.prod_const_one, one_mul, prod_refSign]
  rw [GraphDir.posList, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  have hfun : (List.prod ∘ fun v : Fin n =>
      ((List.ofFn fun a : Fin H => (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
          ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (refFactor b₀))
      = fun _ => (-1 : ℂ) := funext fun v => hblock v
  rw [hfun, List.map_const', List.prod_replicate, List.length_finRange]

/-- Multiplying the generators by their factors does not change the part in the
differentials of the Schwinger times. -/
theorem timePart_ref (b₀ : Fin T) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.scale (refFactor b₀) a) = timePart a := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp
      (Grassmann.scale (refFactor b₀)) = timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    have h1 : LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T))
        (refFactor b₀ * v)
        = LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) v := by
      funext e
      have h2 : refFactor b₀ (GraphDir.time e : GraphDir n m H T) = 1 := rfl
      simp only [LinearMap.funLeft_apply, Pi.mul_apply, h2, one_mul]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.scale_ι, timePart, ExteriorAlgebra.map_apply_ι, h1]
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after the generators are
multiplied by their factors. -/
theorem fibreMap_ref (b₀ : Fin T) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.scale (refFactor b₀) a) = (-1 : ℂ) ^ n • fibreMap n m H T a := by
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_scale, prod_refFactor_posList,
    map_smul, timePart_ref, smul_comm]

/-- The reflection of the topological coordinate `b₀` of all the positions, as a linear
automorphism. -/
noncomputable def refPos (b₀ : Fin T) : (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x v => refS b₀ (x v)
      map_add' := fun x y => funext fun v => map_add (refS b₀) (x v) (y v)
      map_smul' := fun r x => funext fun v => map_smul (refS b₀) r (x v) }
    fun x => funext fun v => refS_refS b₀ (x v)

theorem refPos_apply (b₀ : Fin T) (x : Fin n → Space H T) (v : Fin n) :
    refPos b₀ x v = refS b₀ (x v) := rfl

/-- The reflection has a determinant of modulus one. -/
theorem abs_det_refPos (b₀ : Fin T) :
    |LinearMap.det ((refPos (n := n) (H := H) b₀ : (Fin n → Space H T) ≃ₗ[ℝ] _) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 :=
  abs_det_of_involutive _ fun x => funext fun v => refS_refS b₀ (x v)

end TopologicalReflection

open TopologicalReflection
namespace Graph

/-- Where all Schwinger times are positive, `Graph.omegaD` is `(-1)^(m+n)` times itself. -/
theorem omegaD_reflect (G : Graph (n + 1) m) (b₀ : Fin T) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.omegaD T lam z q t = (-1 : ℂ) ^ (m + n) • G.omegaD T lam z q t := by
  have h3 : (fun x : Fin n → Space H T => G.zFactor q (refPos b₀ x, t)
        • fibreMap n m H T (G.anchoredForm lam z (refPos b₀ x, t)))
      = fun x => (-1 : ℂ) ^ (m + n)
          • (G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t))) := by
    funext x
    have hpt : ((refPos b₀ x, t) : GraphSpace n m H T) = refG b₀ (x, t) := rfl
    rw [hpt, zFactor_refG, anchoredForm_refG G b₀ lam z (p := (x, t)) ht, map_smul,
      fibreMap_ref]
    simp only [smul_smul]
    congr 1
    ring
  have h := Grassmann.integral_comp_linearEquiv volume (refPos (n := n) (H := H) b₀)
    (abs_det_refPos b₀) (fun x : Fin n → Space H T =>
      G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t)))
  rw [h3, Grassmann.integral_const_smul, ← G.omegaD_apply] at h
  exact h.symm

/-- If `m + n` is odd, `Graph.omegaD` vanishes where all Schwinger times are positive, with
at least one topological direction. -/
theorem omegaD_odd (G : Graph (n + 1) m) (hT : 0 < T) (hodd : Odd (m + n))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) : G.omegaD T lam z q t = 0 := by
  have h := omegaD_reflect G ⟨0, hT⟩ lam z q ht
  rw [hodd.neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ℂ) • G.omegaD T lam z q t = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- If `m + n` is odd, `Graph.omega` vanishes where all Schwinger times are positive, with at
least one topological direction. -/
theorem omega_odd (G : Graph (n + 1) m) (hT : 0 < T) (hodd : Odd (m + n))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.omega T lam z t = 0 := by
  rw [← G.omegaD_nil T lam z Fin.elim0]
  exact omegaD_odd G hT hodd lam z _ ht

/-- The weight of a graph with `m + 1` edges on `n + 1` vertices is zero if `m + 1 + n` is
odd, with at least one topological direction. -/
theorem I_odd (G : Graph (n + 1) (m + 1)) (hT : 0 < T) (hodd : Odd (m + 1 + n))
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) : G.I T lam z q = 0 := by
  unfold Graph.I
  refine Finset.sum_eq_zero fun e₀ _ => setIntegral_eq_zero_of_forall_eq_zero fun t' ht' => ?_
  rw [Graph.faceDensity, omegaD_odd G hT hodd lam z q (faceTimes_pos e₀ ht'), mul_zero,
    map_zero]

/-- **The weight of a graph with an odd number of loops is zero**, if there is at least one
topological direction. -/
theorem I_odd_loops (G : Graph (n+1) (m+1)) (hT : 0 < T)
    (ho : Odd (Pairing.loops (n+1) (m+1)))
    (lam : Fin n → Fin H → ℂ) (z : Fin (m+1) → Fin H → ℂ)
    (q : Fin k → Fin (m+1) × Fin H) : G.I T lam z q = 0 := by
  apply G.I_odd hT _ lam z q
  obtain ⟨a,ha⟩ := ho
  unfold Pairing.loops at ha
  exact ⟨a+n, by omega⟩

end Graph
end HTProof
