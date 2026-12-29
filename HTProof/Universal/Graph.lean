module

public import HTProof.Universal.PropagatorAlong

/-!
# Graphs and the graph integrand

Layer U of `SPEC.md`, sections 3.1 and 3.2. No field appears here.

An ordered graph has vertices `Fin n` and edges `Fin m`, each edge with an ordered pair of
distinct endpoints. Its positions and Schwinger times form the space `GraphSpace`. The graph
integrand is the plane wave of the positions times the ordered product over the edges of the
mixed propagators pulled back along the edge maps. It is the integrand of `Ω_Γ(λ, z)` of
`SPEC.md` before the position of the last vertex is fixed and before the positions are
integrated. `Graph.form_closed` shows that it is closed where all Schwinger times are positive;
this is the first step of statement U1.
-/

@[expose] public section

namespace HTProof

open Complex

/-- An ordered graph with `n` vertices and `m` edges. The edge `e` goes from `src e` to
`tgt e`, which are different; several edges may join the same vertices. -/
structure Graph (n m : ℕ) where
  /-- The first endpoint `e(0)` of an edge. -/
  src : Fin m → Fin n
  /-- The second endpoint `e(1)` of an edge. -/
  tgt : Fin m → Fin n
  /-- No edge joins a vertex to itself. -/
  src_ne_tgt : ∀ e, src e ≠ tgt e

/-- Two graphs are equal if their edges have the same endpoints. -/
theorem Graph.ext_ends {n m : ℕ} {F G : Graph n m} (hs : ∀ e, F.src e = G.src e)
    (ht : ∀ e, F.tgt e = G.tgt e) : F = G := by
  cases F
  cases G
  congr 1
  · exact funext hs
  · exact funext ht

/-- The positions of the vertices and the Schwinger times of the edges. -/
abbrev GraphSpace (n m H T : ℕ) : Type := (Fin n → Space H T) × (Fin m → ℝ)

/-- The odd generators of forms on `GraphSpace`: the differentials of the positions, vertex by
vertex and for each vertex the `dx̄^a` then the `dx^ℝ_b`, and then the `dt_e`. -/
abbrev GraphDir (n m H T : ℕ) : Type := (Fin n ×ₗ (Fin H ⊕ₗ Fin T)) ⊕ₗ Fin m

variable {n m H T : ℕ}

/-- The frame of `GraphSpace`: each position differential goes with the derivative of
`HTProof.frame` in the position of its vertex, and `dt_e` with `∂/∂t_e`. -/
noncomputable def graphFrame (n m H T : ℕ) : Frame (GraphSpace n m H T) (GraphDir n m H T) where
  re j := match ofLex j with
    | Sum.inl p => (Pi.single (ofLex p).1 ((frame H T).re (Sum.inlₗ (ofLex p).2)).1, 0)
    | Sum.inr e => (0, Pi.single e 1)
  im j := match ofLex j with
    | Sum.inl p => (Pi.single (ofLex p).1 ((frame H T).im (Sum.inlₗ (ofLex p).2)).1, 0)
    | Sum.inr _ => 0

/-- The holomorphic coordinate `x^a` of the vertex `v`, as a continuous real-linear map. -/
noncomputable def posCoord (v : Fin n) (a : Fin H) : GraphSpace n m H T →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H => ℂ) a).comp
    (ContinuousLinearMap.fst ℝ (Fin H → ℂ) (Fin T → ℝ))).comp
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ)))

@[simp] theorem posCoord_apply (v : Fin n) (a : Fin H) (p : GraphSpace n m H T) :
    posCoord v a p = (p.1 v).1 a := rfl

/-- The derivatives of the frame of spacetime annihilate the holomorphic coordinates. -/
theorem frame_hol_coeff (i : Fin H ⊕ₗ Fin T) (a : Fin H) :
    (((frame H T).re (Sum.inlₗ i)).1.1 a : ℂ) + I * ((frame H T).im (Sum.inlₗ i)).1.1 a = 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a' | b)
  · have h0 : (2⁻¹ : ℂ) + I * (I / 2) = 0 := by linear_combination (1 / 2 : ℂ) * Complex.I_sq
    by_cases h : a = a'
    · simp [frame, h, h0]
    · simp [frame, h]
  · simp [frame]

/-- The derivatives of the frame of `GraphSpace` annihilate the holomorphic coordinates of the
vertices. -/
theorem sym_posCoord (v : Fin n) (a : Fin H) :
    (graphFrame n m H T).sym (posCoord v a) = 0 := by
  unfold Frame.sym
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : posCoord v a ((graphFrame n m H T).re j)
      + I * posCoord v a ((graphFrame n m H T).im j) = 0 := by
    revert j
    refine Lex.rec ?_
    rintro (p | e)
    · revert p
      refine Lex.rec ?_
      rintro ⟨v', i⟩ _
      by_cases h : v = v'
      · subst h
        simpa [graphFrame] using frame_hol_coeff (H := H) (T := T) i a
      · simp [graphFrame, h]
    · intro _
      simp [graphFrame]
  rw [h0, zero_smul]

/-- The map of the edge `e`: the difference of the positions of its endpoints, and its
Schwinger time. -/
noncomputable def Graph.edgeMap (G : Graph n m) (e : Fin m) :
    GraphSpace n m H T →L[ℝ] SpaceTime H T :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.src e)
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.tgt e)).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) e).comp
    (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ)))

@[simp] theorem Graph.edgeMap_apply (G : Graph n m) (e : Fin m) (p : GraphSpace n m H T) :
    G.edgeMap e p = (p.1 (G.src e) - p.1 (G.tgt e), p.2 e) := rfl

/-- The holomorphic coordinates of an edge map are annihilated by the derivatives of the
frame. -/
theorem Graph.edgeMap_hol (G : Graph n m) (e : Fin m) (a : Fin H) :
    (graphFrame n m H T).sym ((cx a).comp (G.edgeMap e)) = 0 := by
  have h : (cx a).comp (G.edgeMap (H := H) (T := T) e)
      = posCoord (G.src e) a - posCoord (G.tgt e) a :=
    ContinuousLinearMap.ext fun p => rfl
  rw [h, Frame.sym_sub, sym_posCoord, sym_posCoord, sub_zero]

/-- The plane wave `exp(∑_v λ_v · x_v)` of the holomorphic coordinates of the vertices. -/
noncomputable def planeWave (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) : ℂ :=
  exp (∑ v, ∑ a, lam v a * (p.1 v).1 a)

/-- The plane wave has vanishing differential. -/
theorem planeWave_logDiff (lam : Fin n → Fin H → ℂ)
    (S : Submodule ℂ (Grassmann (GraphDir n m H T))) (p : GraphSpace n m H T) :
    Form.LogDiffIn (graphFrame n m H T) S (planeWave lam) p := by
  have hu : HasFDerivAt (fun q : GraphSpace n m H T => ∑ v, ∑ a, lam v a * (q.1 v).1 a)
      (∑ v, ∑ a, lam v a • (posCoord v a : GraphSpace n m H T →L[ℝ] ℂ)) p := by
    refine HasFDerivAt.fun_sum fun v _ => HasFDerivAt.fun_sum fun a _ => ?_
    exact (posCoord v a).hasFDerivAt.const_mul (lam v a)
  have hW : HasFDerivAt (planeWave lam)
      (planeWave lam p • ∑ v, ∑ a, lam v a • (posCoord v a : GraphSpace n m H T →L[ℝ] ℂ)) p :=
    hu.cexp
  refine ⟨hW.differentiableAt, 0, S.zero_mem, ?_⟩
  rw [Form.d_ofFun_eq_sym _ hW, Frame.sym_smul, Frame.sym_sum]
  simp only [Frame.sym_sum, Frame.sym_smul, sym_posCoord, smul_zero, Finset.sum_const_zero]

/-- The graph integrand: the plane wave times the ordered product over the edges of the mixed
propagators along the edge maps, with the holomorphic shifts `z`. -/
noncomputable def Graph.form (G : Graph n m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) : Form (GraphSpace n m H T) (GraphDir n m H T) :=
  Form.ofFun (planeWave lam)
    * (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod

/-- The graph integrand is closed where all Schwinger times are positive. -/
theorem Graph.form_closed (G : Graph n m) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    Form.d (graphFrame n m H T) (G.form lam z) p = 0 :=
  prodAlong_closed (graphFrame n m H T) (fun e => G.edgeMap e) z (planeWave lam) hp
    (fun e a => G.edgeMap_hol e a) (fun S => planeWave_logDiff lam S p)

/-- The positions of the first `n` of `n + 1` vertices, with the last vertex at the origin. -/
noncomputable def anchor (n m H T : ℕ) : GraphSpace n m H T →L[ℝ] GraphSpace (n + 1) m H T :=
  ((ContinuousLinearMap.pi fun v : Fin (n + 1) =>
      if h : (v : ℕ) < n then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) ⟨v, h⟩
      else 0).comp (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

/-- The map of the edge `e` of a graph on `n + 1` vertices, on the positions of the first `n`
vertices: the last vertex is at the origin. -/
noncomputable def Graph.anchoredEdgeMap (G : Graph (n + 1) m) (e : Fin m) :
    GraphSpace n m H T →L[ℝ] SpaceTime H T :=
  (G.edgeMap e).comp (anchor n m H T)

/-- The holomorphic coordinates of an anchored edge map are annihilated by the derivatives of
the frame. -/
theorem Graph.anchoredEdgeMap_hol (G : Graph (n + 1) m) (e : Fin m) (a : Fin H) :
    (graphFrame n m H T).sym ((cx a).comp (G.anchoredEdgeMap e)) = 0 := by
  have key : ∀ v : Fin (n + 1), (graphFrame n m H T).sym
      ((if h : (v : ℕ) < n then (posCoord ⟨v, h⟩ a : GraphSpace n m H T →L[ℝ] ℂ) else 0)) = 0 := by
    intro v
    by_cases h : (v : ℕ) < n
    · simp only [h, ↓reduceDIte]
      exact sym_posCoord _ a
    · simp only [h, ↓reduceDIte]
      exact Frame.sym_zero _
  have h : (cx a).comp (G.anchoredEdgeMap (H := H) (T := T) e)
      = (if h : ((G.src e : Fin (n + 1)) : ℕ) < n then
          (posCoord ⟨G.src e, h⟩ a : GraphSpace n m H T →L[ℝ] ℂ) else 0)
        - (if h : ((G.tgt e : Fin (n + 1)) : ℕ) < n then
          (posCoord ⟨G.tgt e, h⟩ a : GraphSpace n m H T →L[ℝ] ℂ) else 0) := by
    refine ContinuousLinearMap.ext fun p => ?_
    by_cases h1 : ((G.src e : Fin (n + 1)) : ℕ) < n <;>
      by_cases h2 : ((G.tgt e : Fin (n + 1)) : ℕ) < n <;>
      simp [Graph.anchoredEdgeMap, anchor, h1, h2]
  rw [h, Frame.sym_sub, key, key, sub_zero]

/-- The graph integrand with the last vertex at the origin: the plane wave of the other
positions times the ordered product over the edges of the mixed propagators. This is the form
`Ω_Γ(λ, z)` of `SPEC.md`, section 3.2, before the positions are integrated. -/
noncomputable def Graph.anchoredForm (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) : Form (GraphSpace n m H T) (GraphDir n m H T) :=
  Form.ofFun (planeWave lam)
    * (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e)).prod

/-- The graph integrand with the last vertex at the origin is closed where all Schwinger times
are positive. -/
theorem Graph.anchoredForm_closed (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    Form.d (graphFrame n m H T) (G.anchoredForm lam z) p = 0 :=
  prodAlong_closed (graphFrame n m H T) (fun e => G.anchoredEdgeMap e) z (planeWave lam) hp
    (fun e a => G.anchoredEdgeMap_hol e a) (fun S => planeWave_logDiff lam S p)

end HTProof
