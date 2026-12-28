module

public import HTProof.Universal.GraphCollisionIntegral
public import HTProof.Universal.GraphShiftWeight

/-!
# The weight of the graph with one edge

Layer U of `SPEC.md`, statement U6. No field appears here.

The graph `Graph.oneEdge` has two vertices and one edge, from the first vertex to the second.
Its form is the plane wave times the mixed propagator, so its weight is the integral of the
heat kernel at time one, which is one by U0(b). The derivatives in the shift follow from U4(b):
`I(λ; z) = exp(-λ · z)` (`Graph.Iz_oneEdge`). In particular the weights are not all zero.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

open Complex MeasureTheory

variable {H T : ℕ}

/-- The graph with two vertices and one edge, from the vertex `0` to the vertex `1`. -/
def oneEdge : Graph 2 1 := ⟨fun _ => 0, fun _ => 1, fun _ => by decide⟩

/-- The generators of the positions of one vertex and of one time, as generators of
spacetime with a time. -/
def edgeDir : GraphDir 1 1 H T → Dir H T := fun j =>
  match ofLex j with
  | Sum.inl q => Sum.inlₗ (ofLex q).2
  | Sum.inr _ => Sum.inrₗ ()

/-- The inverse relabelling. -/
def edgeDirInv : Dir H T → GraphDir 1 1 H T := fun j =>
  match ofLex j with
  | Sum.inl i => Sum.inlₗ (toLex ((0 : Fin 1), i))
  | Sum.inr _ => Sum.inrₗ (0 : Fin 1)

/-- The relabelling after its inverse is the identity. -/
theorem edgeDir_inv (j : Dir H T) : edgeDir (edgeDirInv j) = j := by
  revert j
  refine Lex.rec ?_
  rintro (i | u)
  · rfl
  · rfl

/-- The inverse after the relabelling is the identity. -/
theorem edgeDirInv_dir (j : GraphDir 1 1 H T) : edgeDirInv (edgeDir j) = j := by
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · revert q
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    rfl
  · have he : e = 0 := Subsingleton.elim _ _
    subst he
    rfl

/-- The edge map of the graph, with the second vertex at the origin: the position and the
time of the edge. -/
theorem anchoredEdgeMap_oneEdge (p : GraphSpace 1 1 H T) :
    oneEdge.anchoredEdgeMap (H := H) (T := T) 0 p = (p.1 0, p.2 0) := by
  simp [Graph.anchoredEdgeMap, anchor, oneEdge]

/-- The real part of the frame in a generator of spacetime has no component of time. -/
theorem frame_re_time (i : Fin H ⊕ₗ Fin T) : ((frame H T).re (Sum.inlₗ i)).2 = 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a | b) <;> rfl

/-- The imaginary part of the frame in a generator of spacetime has no component of time. -/
theorem frame_im_time (i : Fin H ⊕ₗ Fin T) : ((frame H T).im (Sum.inlₗ i)).2 = 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a | b) <;> rfl

/-- The edge map carries the real part of the frame of the graph to that of spacetime. -/
theorem edgeMap_re (j : GraphDir 1 1 H T) :
    oneEdge.anchoredEdgeMap (H := H) (T := T) 0 ((graphFrame 1 1 H T).re j)
      = (frame H T).re (edgeDir j) := by
  rw [anchoredEdgeMap_oneEdge]
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · revert q
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    refine Prod.ext ?_ ?_
    · simp [graphFrame, edgeDir]
    · simp [graphFrame, edgeDir, frame_re_time]
  · have he : e = 0 := Subsingleton.elim _ _
    subst he
    simp [graphFrame, edgeDir, frame]
    rfl

/-- The edge map carries the imaginary part of the frame of the graph to that of
spacetime. -/
theorem edgeMap_im (j : GraphDir 1 1 H T) :
    oneEdge.anchoredEdgeMap (H := H) (T := T) 0 ((graphFrame 1 1 H T).im j)
      = (frame H T).im (edgeDir j) := by
  rw [anchoredEdgeMap_oneEdge]
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · revert q
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    refine Prod.ext ?_ ?_
    · simp [graphFrame, edgeDir]
    · simp [graphFrame, edgeDir, frame_im_time]
  · have he : e = 0 := Subsingleton.elim _ _
    subst he
    simp [graphFrame, edgeDir, frame]

/-- The propagator along the edge is the mixed propagator in the relabelled generators. -/
theorem propagatorAlong_oneEdge {p : GraphSpace 1 1 H T} (hp : 0 < p.2 0) :
    propagatorAlong (graphFrame 1 1 H T) (oneEdge.anchoredEdgeMap 0) 0 p
      = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ edgeDir)
          (propagator (H := H) (T := T) (p.1 0, p.2 0)) := by
  have hp' : 0 < ((ContinuousLinearMap.id ℝ (SpaceTime H T))
      (oneEdge.anchoredEdgeMap (H := H) (T := T) 0 p)).2 := by
    rw [anchoredEdgeMap_oneEdge]
    exact hp
  have h := propagatorAlong_comp (graphFrame 1 1 H T) (frame H T) (oneEdge.anchoredEdgeMap 0)
    edgeDir edgeMap_re edgeMap_im (ContinuousLinearMap.id ℝ (SpaceTime H T)) 0 hp'
  rw [ContinuousLinearMap.id_comp] at h
  rw [h, propagatorAlong_id (by rw [anchoredEdgeMap_oneEdge]; exact hp),
    anchoredEdgeMap_oneEdge]

/-- The relabelling of a generator. -/
theorem map_θ (j : Dir H T) :
    ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (edgeDir (H := H) (T := T))) (Grassmann.θ j)
      = Grassmann.θ (edgeDirInv j) := by
  simp only [Grassmann.θ, ExteriorAlgebra.map_apply_ι]
  congr 1
  funext i
  simp only [LinearMap.funLeft_apply, Pi.single_apply]
  by_cases h : i = edgeDirInv j
  · subst h
    simp [edgeDir_inv]
  · have h' : edgeDir i ≠ j := fun hr => h (by rw [← hr, edgeDirInv_dir])
    simp [h, h']

/-- The generators of spacetime, relabelled, are the generators of the positions of the
graph, in the same order. -/
theorem spaceList_map :
    (Dir.spaceList : List (Dir H T)).map edgeDirInv
      = (GraphDir.posList : List (GraphDir 1 1 H T)) := by
  simp [Dir.spaceList, GraphDir.posList, List.finRange_succ, List.map_append, List.map_ofFn,
    Function.comp_def, edgeDirInv, Dir.bar, Dir.real, GraphDir.pos]

/-- The part without `dt` of the mixed propagator, in the relabelled generators. -/
theorem map_propagatorK (q : SpaceTime H T) :
    ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (edgeDir (H := H) (T := T))) (propagatorK q)
      = (propagatorWeight q * ((q.2 : ℂ)⁻¹) ^ H * (((Real.sqrt q.2)⁻¹ : ℝ) : ℂ) ^ T)
        • ((GraphDir.posList : List (GraphDir 1 1 H T)).map Grassmann.θ).prod := by
  rw [propagatorK_eq, map_smul, map_list_prod, List.map_map, ← spaceList_map, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  exact map_θ j

/-- The form of the graph: the plane wave times the mixed propagator in the relabelled
generators. -/
theorem anchoredForm_oneEdge (lam : Fin 1 → Fin H → ℂ) (x : Fin 1 → Space H T)
    (t : Fin 1 → ℝ) (ht : 0 < t 0) :
    oneEdge.anchoredForm (T := T) lam 0 (x, t) = planeWave lam (x, t) •
      ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ edgeDir)
        (propagator (H := H) (T := T) (x 0, t 0)) := by
  have h := propagatorAlong_oneEdge (H := H) (T := T) (p := (x, t)) ht
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [Algebra.smul_def, ← h]
  rfl

/-- The component of degree zero is the top component after the product with the generator,
for one generator. -/
theorem coeff_empty_eq (a : Grassmann (Fin 1)) :
    Grassmann.coeff ∅ a = Grassmann.coeff Finset.univ (Grassmann.θ 0 * a) := by
  have h := Grassmann.coeff_univ_θ_mul_eq (0 : Fin 1) a
  have he : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [he] at h
  simpa using h.symm

/-- The component of degree zero of one is one. -/
theorem coeff_empty_one : Grassmann.coeff ∅ (1 : Grassmann (Fin 1)) = 1 := by
  have h := Grassmann.monomial_eq_prod_θ (∅ : Finset (Fin 1)) (k := 0) rfl
  simp only [List.ofFn_zero, List.prod_nil] at h
  rw [← h]
  simp [Grassmann.coeff]

/-- A multiple of the generator has no component of degree zero. -/
theorem coeff_empty_θ_mul (Y : Grassmann (Fin 1)) :
    Grassmann.coeff ∅ (Grassmann.θ 0 * Y) = 0 := by
  rw [coeff_empty_eq, ← mul_assoc, Grassmann.θ_mul_self, zero_mul, map_zero]

/-- The fibre integral of the form of the graph, in the component without `dt`: the plane
wave times the heat density, with the normalisation `π^(-H)` of the volume. -/
theorem coeff_fibre_oneEdge (lam : Fin 1 → Fin H → ℂ) (x : Fin 1 → Space H T)
    (t : Fin 1 → ℝ) (ht : 0 < t 0) :
    (Grassmann.coeff ∅ ∘ₗ fibreMap 1 1 H T) (oneEdge.anchoredForm (T := T) lam 0 (x, t))
      = ((Real.pi ^ (-(H : ℝ)) : ℝ) : ℂ)
        * (planeWave lam (x, t) * heatDensity (t 0) (x 0)) := by
  have hsplit : propagator (H := H) (T := T) (x 0, t 0)
      = propagatorK (x 0, t 0) + Grassmann.θ Dir.time * propagatorP (x 0, t 0) := by
    simp [propagatorK]
  have htime : edgeDirInv (Dir.time : Dir H T) = (GraphDir.time 0 : GraphDir 1 1 H T) := rfl
  rw [anchoredForm_oneEdge lam x t ht, hsplit, map_add, map_mul, map_propagatorK, map_θ,
    htime, LinearMap.comp_apply, fibreMap_apply, heatDensity_eq]
  simp only [smul_add, map_add, map_smul, Grassmann.berezin_prod_θ _ posList_nodup,
    Grassmann.berezin_θ_mul _ _ (time_notMem_posList (0 : Fin 1)), map_mul, map_one,
    timePart_θ_time, coeff_empty_one, coeff_empty_θ_mul, smul_eq_mul, mul_zero, add_zero,
    mul_one]

/-- The integral of a constant over the cube of no times. -/
theorem integral_timeCube_zero (c : ℂ) : ∫ _t' in timeCube 0, c = c := by
  have hu : timeCube 0 = Set.univ := Set.eq_univ_of_forall fun t' i _ => i.elim0
  rw [hu, Measure.restrict_univ, integral_const]
  simp [Measure.real, volume_pi]

/-- At zero momentum and zero shift the weight is the integral of the heat density at time
one. -/
theorem I_oneEdge_zero (q : Fin 0 → Fin 1 × Fin H) :
    oneEdge.I T (0 : Fin 1 → Fin H → ℂ) 0 q = 1 := by
  have hfd (t' : Fin 0 → ℝ) : oneEdge.faceDensity T (0 : Fin 1 → Fin H → ℂ) 0 q 0 t' = 1 := by
    have he : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    have ht : 0 < faceTimes (0 : Fin 1) t' 0 := by
      rw [faceTimes_same]
      exact one_pos
    have hz (x : Fin 1 → Space H T) : oneEdge.zFactor (T := T) q (x, faceTimes 0 t') = 1 := by
      simp [Graph.zFactor]
    have hpw (x : Fin 1 → Space H T) :
        planeWave (0 : Fin 1 → Fin H → ℂ) (x, faceTimes 0 t') = 1 := by
      simp [planeWave]
    rw [Graph.faceDensity_eq, Graph.coeff_omegaD, he]
    simp only [Fin.val_zero, pow_zero, one_mul, hz, coeff_fibre_oneEdge _ _ _ ht,
      faceTimes_same, hpw]
    rw [integral_const_mul]
    have h1 := heatIntegral_one (H := H) (T := T) one_pos
    rw [heatIntegral] at h1
    have hcv : ∫ x : Fin 1 → Space H T, heatDensity 1 (x 0)
        = ∫ y : Space H T, heatDensity 1 y :=
      (volume_preserving_funUnique (Fin 1) (Space H T)).integral_comp'
        (fun y => heatDensity 1 y)
    rw [hcv]
    simpa using h1
  rw [Graph.I, Fin.sum_univ_one]
  simp only [hfd]
  exact integral_timeCube_zero 1

/-- The zero form is test data. -/
private theorem isTestData_zero {n : ℕ} :
    IsTestData (0 : Form (Fin n.succ → Space H T) (PosDir n.succ H T)) := by
  have h0 : ∀ I, Form.coeff I (0 : Form (Fin n.succ → Space H T) (PosDir n.succ H T))
      = fun _ => 0 := fun I => by
    funext x
    simp [Form.coeff]
  refine ⟨fun I => ?_, fun I k => ⟨0, fun x => ?_⟩, 0, ∅, isCompact_empty, fun x _ => rfl⟩
  · rw [h0]
    exact contDiff_const
  · rw [h0]
    simp [iteratedFDeriv_fun_zero]

/-- At zero shift the weight of a graph with two vertices and one edge does not depend on the
momentum. -/
theorem I_oneEdge_const (hd : 0 < H + T) (G : Graph 2 1) (lam : Fin 1 → Fin H → ℂ)
    (q : Fin 0 → Fin 1 × Fin H) : G.I T lam 0 q = G.I T 0 0 q := by
  obtain ⟨P, hP, he, -, -⟩ := G.u8d_one_edge (b := 0) hd isTestData_zero q (L := 1) one_pos
  have hC : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le)
  have hconst : MvPolynomial.eval (fun i : Fin 1 × Fin H => lam i.1 i.2) P
      = MvPolynomial.eval (fun i : Fin 1 × Fin H => (0 : Fin 1 → Fin H → ℂ) i.1 i.2) P := by
    rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C]
  rw [he lam, hconst, ← he 0]

/-- The weight of the graph with one edge at zero shift is one. -/
theorem I_oneEdge (hd : 0 < H + T) (lam : Fin 1 → Fin H → ℂ) (q : Fin 0 → Fin 1 × Fin H) :
    oneEdge.I T lam 0 q = 1 := by
  rw [I_oneEdge_const hd, I_oneEdge_zero]

/-- A graph with two vertices and one edge from the first vertex is `oneEdge`. -/
theorem eq_oneEdge (G : Graph 2 1) (hs : G.src 0 = 0) : G = oneEdge := by
  have ht : G.tgt 0 = 1 := by
    have hne := G.src_ne_tgt 0
    omega
  cases G with
  | mk src tgt h =>
    simp only [oneEdge, Graph.mk.injEq]
    exact ⟨funext fun e => Subsingleton.elim e 0 ▸ hs, funext fun e => Subsingleton.elim e 0 ▸ ht⟩

/-- The value on constants of the formal series in the shifts is the weight without shifts. -/
theorem Iz_one {n m : ℕ} {G : Graph (n + 1) (m + 1)} (hg : G.Connected) (hl : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) : G.Iz hg hl lam 0 1 = G.I T lam 0 Fin.elim0 := by
  have h := G.Iz_prod_X hg hl lam 0 (k := 0) Fin.elim0
  rwa [Finset.univ_eq_empty, Finset.prod_empty] at h

open MvPolynomial in
/-- **The weight of one edge**, `exp(-λ · z)`: a polynomial in the derivatives with respect to
the shift is evaluated at minus the momentum of the first vertex. -/
theorem Iz_oneEdge (hd : 0 < H + T) (lam : Fin 1 → Fin H → ℂ)
    (R : MvPolynomial (Fin 1 × Fin H) ℂ) :
    oneEdge.Iz (T := T) oneEdge.connected_two (oneEdge.laman_one_edge H T) lam 0 R =
      eval (fun p => -lam 0 p.2) R := by
  have h1 : oneEdge.Iz (T := T) oneEdge.connected_two (oneEdge.laman_one_edge H T) lam 0 1 =
      1 := by rw [Iz_one, I_oneEdge hd]
  induction R using MvPolynomial.induction_on with
  | C c => rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, h1, smul_eval, map_one, smul_eq_mul]
  | add P Q hP hQ => rw [map_add, hP, hQ, map_add]
  | mul_X P i hP =>
    obtain ⟨e, a⟩ := i
    have he : e = 0 := Subsingleton.elim _ _
    subst he
    have hv : oneEdge.vertexShift (Fin.castSucc 0) a = X (0, a) := by
      simp [vertexShift, oneEdge]
    rw [mul_comm, ← hv, oneEdge.Iz_vertexShift, hP, extLam_castSucc, hv, map_mul, eval_X]

end HTProof.Graph
