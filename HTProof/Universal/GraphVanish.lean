module

public import HTProof.Universal.GraphIntegral

/-!
# Statement U3: vanishing

Layer U of `SPEC.md`, section 3.3. No field appears here.

Let `S` be a set of at least two vertices with `τ(Γ[S]) < 0`, and `d = H + T ≥ 1`. Then the
ordered product of the propagators of the edges of the induced graph `Γ[S]` vanishes where the
Schwinger times are positive (`Graph.u3`), and so do the forms `Ω_Γ[a](z)` and `Ω_Γ(λ, z)`
before integration (`Graph.u3_testForm`, `Graph.u3_anchoredForm`).

The propagator of an edge is its weight times `d` one-forms, the differentials of the functions
`y` and `s`. For the edges of `Γ[S]` these one-forms are combinations of the differentials of
the positions of the vertices of `S` relative to one of them and of the Schwinger times of
these edges: a space of dimension `d (|S| - 1) + |Γ[S]₁|`. They are annihilated by the Euler
vector field `2 x̄ ∂/∂x̄ + x^ℝ ∂/∂x^ℝ + 2 t ∂/∂t`, under which `y` and `s` are invariant, and
the differential of a Schwinger time is not. So the `d |Γ[S]₁|` one-forms lie in a space of
dimension at most `d (|S| - 1) + |Γ[S]₁| - 1`, which is smaller than their number exactly when
`τ(Γ[S]) < 0`. Their product then vanishes (`Grassmann.prod_map_ι_eq_zero_of_sublist`).

The condition on all induced subgraphs is in Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, section
"Further Generalizations". For `T = 0` the statement is Proposition 5 of Wang, arXiv:2401.08113, and
in general Proposition 3.15 of Wang–Williams, arXiv:2407.08667v3. The argument is the same.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T : ℕ}

/-- The edges of the induced graph `Γ[S]`, in their order: both endpoints lie in `S`. -/
def Graph.edgeList (G : Graph n m) (S : Finset (Fin n)) : List (Fin m) :=
  (List.finRange m).filter fun e => G.src e ∈ S ∧ G.tgt e ∈ S

theorem Graph.mem_edgeList (G : Graph n m) (S : Finset (Fin n)) (e : Fin m) :
    e ∈ G.edgeList S ↔ G.src e ∈ S ∧ G.tgt e ∈ S := by
  simp [Graph.edgeList]

/-- The number `τ(Γ[S])` of `SPEC.md`, section 3.1, of the induced graph on the vertices `S`:
`d |S| - (d - 1) |Γ[S]₁| - d - 1` with `d = H + T`. -/
def Graph.tau (G : Graph n m) (H T : ℕ) (S : Finset (Fin n)) : ℤ :=
  ((H + T : ℕ) : ℤ) * S.card - (((H + T : ℕ) : ℤ) - 1) * (G.edgeList S).length
    - ((H + T : ℕ) : ℤ) - 1

/-- The vector of the differential of a position coordinate. -/
def posVec (v : Fin n) (i : Fin H ⊕ₗ Fin T) : GraphDir n m H T → ℂ :=
  Pi.single (GraphDir.pos v i) 1

/-- The vector of the differential of a Schwinger time. -/
def timeVec (e : Fin m) : GraphDir n m H T → ℂ :=
  Pi.single (GraphDir.time e) 1

/-- The antiholomorphic coordinate `x̄^a` of the vertex `v`. -/
noncomputable def barCoord (v : Fin n) (a : Fin H) : GraphSpace n m H T →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (posCoord v a)

/-- The topological coordinate `x^ℝ_b` of the vertex `v`, with complex values. -/
noncomputable def realCoord (v : Fin n) (b : Fin T) : GraphSpace n m H T →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) b).comp
    ((ContinuousLinearMap.snd ℝ (Fin H → ℂ) (Fin T → ℝ)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v).comp
        (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ)))))

/-- The Schwinger time of the edge `e`, with complex values. -/
noncomputable def timeCoord (e : Fin m) : GraphSpace n m H T →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) e).comp
    (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ)))

@[simp] theorem barCoord_apply (v : Fin n) (a : Fin H) (p : GraphSpace n m H T) :
    barCoord v a p = (starRingEnd ℂ) ((p.1 v).1 a) := rfl

@[simp] theorem realCoord_apply (v : Fin n) (b : Fin T) (p : GraphSpace n m H T) :
    realCoord v b p = ((p.1 v).2 b : ℂ) := rfl

@[simp] theorem timeCoord_apply (e : Fin m) (p : GraphSpace n m H T) :
    timeCoord e p = (p.2 e : ℂ) := rfl

/-- The derivatives of the frame of spacetime on the antiholomorphic coordinates. -/
theorem frame_bar_coeff (i : Fin H ⊕ₗ Fin T) (a : Fin H) :
    (starRingEnd ℂ) (((frame H T).re (Sum.inlₗ i)).1.1 a)
        + I * (starRingEnd ℂ) (((frame H T).im (Sum.inlₗ i)).1.1 a)
      = if i = Sum.inlₗ a then 1 else 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a' | b)
  · have h1 : (2⁻¹ : ℂ) + I * (-I / 2) = 1 := by linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    by_cases h : a = a'
    · subst h
      simp [frame, Sum.inlₗ, h1, h2]
    · have h' : a' ≠ a := fun h'' => h h''.symm
      simp [frame, Sum.inlₗ, h, h']
  · simp [frame, Sum.inlₗ]

/-- The derivatives of the frame of spacetime on the topological coordinates. -/
theorem frame_real_coeff (i : Fin H ⊕ₗ Fin T) (b : Fin T) :
    ((((frame H T).re (Sum.inlₗ i)).1.2 b : ℝ) : ℂ)
        + I * ((((frame H T).im (Sum.inlₗ i)).1.2 b : ℝ) : ℂ)
      = if i = Sum.inrₗ b then 1 else 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a | b')
  · simp [frame, Sum.inlₗ, Sum.inrₗ]
  · by_cases h : b = b'
    · subst h
      simp [frame, Sum.inlₗ, Sum.inrₗ]
    · have h' : b' ≠ b := fun h'' => h h''.symm
      simp [frame, Sum.inlₗ, Sum.inrₗ, h, h']

/-- The vector of the symbol of the antiholomorphic coordinate `x̄^a` of the vertex `v`. -/
theorem symVec_barCoord (v : Fin n) (a : Fin H) :
    (graphFrame n m H T).symVec (barCoord v a) = posVec v (Sum.inlₗ a) := by
  funext j
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v', i⟩
    by_cases h : v = v'
    · subst h
      simpa [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ, Pi.single_apply]
        using frame_bar_coeff (H := H) (T := T) i a
    · have h' : v' ≠ v := fun h'' => h h''.symm
      simp [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ, h, h']
  · simp [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ]

/-- The vector of the symbol of the topological coordinate `x^ℝ_b` of the vertex `v`. -/
theorem symVec_realCoord (v : Fin n) (b : Fin T) :
    (graphFrame n m H T).symVec (realCoord v b) = posVec v (Sum.inrₗ b) := by
  funext j
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v', i⟩
    by_cases h : v = v'
    · subst h
      simpa [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ, Sum.inrₗ, Pi.single_apply]
        using frame_real_coeff (H := H) (T := T) i b
    · have h' : v' ≠ v := fun h'' => h h''.symm
      simp [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ, Sum.inrₗ, h, h']
  · simp [Frame.symVec, graphFrame, posVec, GraphDir.pos, Sum.inlₗ]

/-- The vector of the symbol of the Schwinger time of the edge `e`. -/
theorem symVec_timeCoord (e : Fin m) :
    (graphFrame n m H T).symVec (timeCoord e : GraphSpace n m H T →L[ℝ] ℂ) = timeVec e := by
  funext j
  revert j
  refine Lex.rec ?_
  rintro (p | e')
  · simp [Frame.symVec, graphFrame, timeVec, GraphDir.time, Sum.inrₗ]
  · by_cases h : e = e'
    · subst h
      simp [Frame.symVec, graphFrame, timeVec, GraphDir.time, Sum.inrₗ]
    · have h' : e' ≠ e := fun h'' => h h''.symm
      simp [Frame.symVec, graphFrame, timeVec, GraphDir.time, Sum.inrₗ, h, h']

theorem Graph.cxbar_comp_edgeMap (G : Graph n m) (e : Fin m) (a : Fin H) :
    (cxbar a).comp (G.edgeMap (H := H) (T := T) e)
      = barCoord (G.src e) a - barCoord (G.tgt e) a := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp

theorem Graph.cr_comp_edgeMap (G : Graph n m) (e : Fin m) (b : Fin T) :
    (cr b).comp (G.edgeMap (H := H) (T := T) e)
      = realCoord (G.src e) b - realCoord (G.tgt e) b := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp

theorem Graph.ct_comp_edgeMap (G : Graph n m) (e : Fin m) :
    (ct : SpaceTime H T →L[ℝ] ℂ).comp (G.edgeMap e) = timeCoord e :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The vector of the differential of `y^a` along the edge `e`. -/
theorem Graph.symVec_yD (G : Graph n m) (e : Fin m) (a : Fin H) (q : GraphSpace n m H T) :
    (graphFrame n m H T).symVec ((yD a (G.edgeMap e q)).comp (G.edgeMap e))
      = (starRingEnd ℂ) ((q.1 (G.src e)).1 a - (q.1 (G.tgt e)).1 a)
          • ((-(((q.2 e : ℝ) : ℂ) ^ 2)⁻¹) • timeVec e)
        + ((q.2 e : ℝ) : ℂ)⁻¹ • (posVec (G.src e) (Sum.inlₗ a) - posVec (G.tgt e) (Sum.inlₗ a)) := by
  rw [yD, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, Frame.symVec_add,
    Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul, G.ct_comp_edgeMap,
    G.cxbar_comp_edgeMap, Frame.symVec_sub, symVec_timeCoord, symVec_barCoord, symVec_barCoord]
  rfl

/-- The vector of the differential of `s^b` along the edge `e`. -/
theorem Graph.symVec_sD (G : Graph n m) (e : Fin m) (b : Fin T) (q : GraphSpace n m H T) :
    (graphFrame n m H T).symVec ((sD b (G.edgeMap e q)).comp (G.edgeMap e))
      = (((q.1 (G.src e)).2 b - (q.1 (G.tgt e)).2 b : ℝ) : ℂ)
          • (((-(1 / (2 * Real.sqrt (q.2 e))) / Real.sqrt (q.2 e) ^ 2 : ℝ) : ℂ) • timeVec e)
        + (((Real.sqrt (q.2 e))⁻¹ : ℝ) : ℂ)
          • (posVec (G.src e) (Sum.inrₗ b) - posVec (G.tgt e) (Sum.inrₗ b)) := by
  rw [sD, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, Frame.symVec_add,
    Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul, G.ct_comp_edgeMap,
    G.cr_comp_edgeMap, Frame.symVec_sub, symVec_timeCoord, symVec_realCoord, symVec_realCoord]
  rfl

/-- The components of the Euler vector field at `q`, for the weights under which `y` and `s`
are invariant: `2 x̄ ∂/∂x̄ + x^ℝ ∂/∂x^ℝ + 2 t ∂/∂t`. -/
noncomputable def eulerCoeff (q : GraphSpace n m H T) : GraphDir n m H T → ℂ := fun j =>
  match ofLex j with
  | Sum.inl p => (match ofLex (ofLex p).2 with
      | Sum.inl a => 2 * (starRingEnd ℂ) ((q.1 (ofLex p).1).1 a)
      | Sum.inr b => ((q.1 (ofLex p).1).2 b : ℂ))
  | Sum.inr e => 2 * ((q.2 e : ℝ) : ℂ)

/-- Contraction of a vector of generators with the Euler vector field at `q`. -/
noncomputable def euler (q : GraphSpace n m H T) : (GraphDir n m H T → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, eulerCoeff q j • (LinearMap.proj j : (GraphDir n m H T → ℂ) →ₗ[ℂ] ℂ)

theorem euler_single (q : GraphSpace n m H T) (j : GraphDir n m H T) (c : ℂ) :
    euler q (Pi.single j c) = eulerCoeff q j * c := by
  simp only [euler, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem euler_posVec_bar (q : GraphSpace n m H T) (v : Fin n) (a : Fin H) :
    euler q (posVec v (Sum.inlₗ a)) = 2 * (starRingEnd ℂ) ((q.1 v).1 a) := by
  rw [posVec, euler_single]
  simp [eulerCoeff, GraphDir.pos, Sum.inlₗ]

theorem euler_posVec_real (q : GraphSpace n m H T) (v : Fin n) (b : Fin T) :
    euler q (posVec v (Sum.inrₗ b)) = ((q.1 v).2 b : ℂ) := by
  rw [posVec, euler_single]
  simp [eulerCoeff, GraphDir.pos, Sum.inlₗ, Sum.inrₗ]

theorem euler_timeVec (q : GraphSpace n m H T) (e : Fin m) :
    euler q (timeVec e) = 2 * ((q.2 e : ℝ) : ℂ) := by
  rw [timeVec, euler_single]
  simp [eulerCoeff, GraphDir.time, Sum.inrₗ]

/-- The Euler vector field annihilates the differential of `y^a` along an edge. -/
theorem Graph.euler_symVec_yD (G : Graph n m) (e : Fin m) (a : Fin H) {q : GraphSpace n m H T}
    (hq : 0 < q.2 e) :
    euler q ((graphFrame n m H T).symVec ((yD a (G.edgeMap e q)).comp (G.edgeMap e))) = 0 := by
  have ht : ((q.2 e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [G.symVec_yD]
  simp only [map_add, map_smul, map_sub, euler_timeVec, euler_posVec_bar, smul_eq_mul]
  field_simp
  ring

/-- The Euler vector field annihilates the differential of `s^b` along an edge. -/
theorem Graph.euler_symVec_sD (G : Graph n m) (e : Fin m) (b : Fin T) {q : GraphSpace n m H T}
    (hq : 0 < q.2 e) :
    euler q ((graphFrame n m H T).symVec ((sD b (G.edgeMap e q)).comp (G.edgeMap e))) = 0 := by
  have hs : Real.sqrt (q.2 e) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hsq : Real.sqrt (q.2 e) ^ 2 = q.2 e := Real.sq_sqrt hq.le
  rw [G.symVec_sD]
  simp only [map_add, map_smul, map_sub, euler_timeVec, euler_posVec_real, smul_eq_mul]
  have key : ((q.1 (G.src e)).2 b - (q.1 (G.tgt e)).2 b)
        * ((-(1 / (2 * Real.sqrt (q.2 e))) / Real.sqrt (q.2 e) ^ 2) * (2 * q.2 e))
      + (Real.sqrt (q.2 e))⁻¹ * ((q.1 (G.src e)).2 b - (q.1 (G.tgt e)).2 b) = 0 := by
    rw [hsq]
    field_simp
    ring
  exact_mod_cast key

/-- The generators of the subspace of the induced graph on `S` with the base vertex `v₀`: the
differentials of the positions of the vertices of `S` relative to `v₀`, and the differentials
of the Schwinger times of the edges of `Γ[S]`. -/
noncomputable def Graph.gens (G : Graph n m) (S : Finset (Fin n)) (v₀ : Fin n) :
    (↥(S.erase v₀) × (Fin H ⊕ₗ Fin T)) ⊕ Fin (G.edgeList S).length → (GraphDir n m H T → ℂ)
  | Sum.inl x => posVec x.1.1 x.2 - posVec v₀ x.2
  | Sum.inr k => timeVec ((G.edgeList S).get k)

/-- The subspace spanned by `Graph.gens`. -/
noncomputable def Graph.subspace (G : Graph n m) (S : Finset (Fin n)) (v₀ : Fin n) :
    Submodule ℂ (GraphDir n m H T → ℂ) :=
  Submodule.span ℂ (Set.range (G.gens (H := H) (T := T) S v₀))

theorem Graph.finrank_subspace_le (G : Graph n m) (S : Finset (Fin n)) {v₀ : Fin n}
    (hv₀ : v₀ ∈ S) :
    Module.finrank ℂ (G.subspace (H := H) (T := T) S v₀)
      ≤ (S.card - 1) * (H + T) + (G.edgeList S).length := by
  refine (finrank_range_le_card (R := ℂ) (G.gens (H := H) (T := T) S v₀)).trans (le_of_eq ?_)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem hv₀,
    Fintype.card_lex, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

theorem Graph.timeVec_mem (G : Graph n m) (S : Finset (Fin n)) (v₀ : Fin n) {e : Fin m}
    (he : e ∈ G.edgeList S) : timeVec e ∈ G.subspace (H := H) (T := T) S v₀ := by
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp he
  refine Submodule.subset_span ⟨Sum.inr k, ?_⟩
  change timeVec ((G.edgeList S).get k) = timeVec e
  rw [hk]

theorem Graph.posVec_sub_mem (G : Graph n m) (S : Finset (Fin n)) (v₀ : Fin n) {v w : Fin n}
    (hv : v ∈ S) (hw : w ∈ S) (i : Fin H ⊕ₗ Fin T) :
    posVec v i - posVec w i ∈ G.subspace (H := H) (T := T) (m := m) S v₀ := by
  have key : ∀ u ∈ S, posVec u i - posVec v₀ i ∈ G.subspace (H := H) (T := T) (m := m) S v₀ := by
    intro u hu
    by_cases h : u = v₀
    · rw [h, sub_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span
        ⟨Sum.inl (⟨u, Finset.mem_erase.mpr ⟨h, hu⟩⟩, i), by simp [Graph.gens]⟩
  have h := Submodule.sub_mem _ (key v hv) (key w hw)
  rwa [sub_sub_sub_cancel_right] at h

/-- The Euler kernel contains the edge forms and the relative time
differentials. The same dimension count applies to both. -/
theorem Graph.euler_subspace_at (G : Graph n m) (S : Finset (Fin n)) {v₀ : Fin n}
    (hv₀ : v₀ ∈ S)
    (hk : 0 < (G.edgeList S).length) (q : GraphSpace n m H T)
    (hq : ∀ e ∈ G.edgeList S, 0 < q.2 e) :
    let W := G.subspace S v₀ ⊓ LinearMap.ker (euler q);
      (∀ e ∈ G.edgeList S, ∀ v ∈ vecsAlong (graphFrame n m H T) (G.edgeMap e) q, v ∈ W) ∧
      (∀ e ∈ G.edgeList S, ∀ f ∈ G.edgeList S,
        (q.2 f : ℂ) • timeVec e - (q.2 e : ℂ) • timeVec f ∈ W) ∧
      Module.finrank ℂ W < (S.card - 1) * (H + T) + (G.edgeList S).length := by
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_length_pos hk
  refine ⟨?_, ?_, ?_⟩
  · intro e he v hv
    have hmem := (G.mem_edgeList S e).mp he
    simp only [vecsAlong, List.mem_append, List.mem_ofFn] at hv
    rcases hv with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨?_, G.euler_symVec_yD e a (hq e he)⟩
      rw [G.symVec_yD]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (G.timeVec_mem S v₀ he)))
        (Submodule.smul_mem _ _ (G.posVec_sub_mem S v₀ hmem.1 hmem.2 _))
    · refine ⟨?_, G.euler_symVec_sD e b (hq e he)⟩
      rw [G.symVec_sD]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (G.timeVec_mem S v₀ he)))
        (Submodule.smul_mem _ _ (G.posVec_sub_mem S v₀ hmem.1 hmem.2 _))
  · intro e he f hf
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ (G.timeVec_mem S v₀ he))
      (Submodule.smul_mem _ _ (G.timeVec_mem S v₀ hf)), ?_⟩
    change euler q ((q.2 f : ℂ) • timeVec e - (q.2 e : ℂ) • timeVec f) = 0
    rw [map_sub, map_smul, map_smul, euler_timeVec, euler_timeVec,
      smul_eq_mul, smul_eq_mul]
    ring
  · have hlt : G.subspace (H := H) (T := T) S v₀ ⊓ LinearMap.ker (euler q)
        < G.subspace S v₀ := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have h1 : timeVec e₀ ∈ G.subspace (H := H) (T := T) S v₀ ⊓ LinearMap.ker (euler q) := by
        rw [h]
        exact G.timeVec_mem S v₀ he₀
      have h2 : euler q (timeVec e₀) = 0 := h1.2
      rw [euler_timeVec] at h2
      have h3 : ((q.2 e₀ : ℝ) : ℂ) = 0 := by simpa using h2
      exact (hq e₀ he₀).ne' (Complex.ofReal_eq_zero.mp h3)
    calc Module.finrank ℂ ↥(G.subspace (H := H) (T := T) S v₀ ⊓ LinearMap.ker (euler q))
        < Module.finrank ℂ ↥(G.subspace (H := H) (T := T) S v₀) :=
          Submodule.finrank_lt_finrank_of_lt hlt
      _ ≤ (S.card - 1) * (H + T) + (G.edgeList S).length := G.finrank_subspace_le S hv₀

theorem Graph.euler_subspace (G : Graph n m) (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (hk : 0 < (G.edgeList S).length) (q : GraphSpace n m H T)
    (hq : ∀ e ∈ G.edgeList S, 0 < q.2 e) :
    ∃ W : Submodule ℂ (GraphDir n m H T → ℂ),
      (∀ e ∈ G.edgeList S, ∀ v ∈ vecsAlong (graphFrame n m H T) (G.edgeMap e) q, v ∈ W) ∧
      (∀ e ∈ G.edgeList S, ∀ f ∈ G.edgeList S,
        (q.2 f : ℂ) • timeVec e - (q.2 e : ℂ) • timeVec f ∈ W) ∧
      Module.finrank ℂ W < (S.card - 1) * (H + T) + (G.edgeList S).length := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ S := Finset.card_pos.mp (by omega)
  exact ⟨_, G.euler_subspace_at S hv₀ hk q hq⟩

/-- **The small subspace of statement U3.** If `τ(Γ[S]) < 0` for a set `S` of at least two
vertices, and `d = H + T ≥ 1`, then at a point where the Schwinger times of the edges of `Γ[S]`
are positive, the vectors of the one-forms of these edges lie in a subspace of dimension
smaller than their number: the differentials of the relative positions and of the Schwinger
times which the Euler vector field annihilates. -/
theorem Graph.exists_small_subspace (G : Graph n m) (hd : 0 < H + T) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (hτ : G.tau H T S < 0) (q : GraphSpace n m H T)
    (hq : ∀ e ∈ G.edgeList S, 0 < q.2 e) :
    ∃ W : Submodule ℂ (GraphDir n m H T → ℂ),
      (∀ e ∈ G.edgeList S, ∀ v ∈ vecsAlong (graphFrame n m H T) (G.edgeMap e) q, v ∈ W)
        ∧ Module.finrank ℂ W < (H + T) * (G.edgeList S).length := by
  -- the counting
  have hτ' : ((H + T : ℕ) : ℤ) * S.card - (((H + T : ℕ) : ℤ) - 1) * (G.edgeList S).length
      - ((H + T : ℕ) : ℤ) - 1 < 0 := hτ
  have hS' : (2 : ℤ) ≤ S.card := by exact_mod_cast hS
  have hd' : (1 : ℤ) ≤ ((H + T : ℕ) : ℤ) := by exact_mod_cast hd
  have hk : 0 < (G.edgeList S).length := by
    by_contra h
    have hk0 : ((G.edgeList S).length : ℤ) = 0 := by
      have : (G.edgeList S).length = 0 := by omega
      exact_mod_cast this
    rw [hk0] at hτ'
    nlinarith [mul_le_mul_of_nonneg_left hS' (by linarith : (0 : ℤ) ≤ ((H + T : ℕ) : ℤ))]
  have hcount : (S.card - 1) * (H + T) + (G.edgeList S).length
      ≤ (H + T) * (G.edgeList S).length := by
    have h2 : 1 ≤ S.card := by omega
    push_cast at hτ'
    zify [h2]
    nlinarith [hτ']
  obtain ⟨W, hW, _, hdim⟩ := G.euler_subspace S hS hk q hq
  exact ⟨W, hW, hdim.trans_le hcount⟩

/-- **Statement U3 of `SPEC.md`.** If `τ(Γ[S]) < 0` for a set `S` of at least two vertices,
and `d = H + T ≥ 1`, the ordered product of the propagators of the edges of the induced graph
`Γ[S]` vanishes where all Schwinger times are positive. -/
theorem Graph.u3 (G : Graph n m) (hd : 0 < H + T) (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (hτ : G.tau H T S < 0) (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    ((G.edgeList S).map fun e =>
      propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod p = 0 := by
  obtain ⟨W, hW, hdim⟩ := G.exists_small_subspace hd S hS hτ p fun e _ => hp e
  exact prod_propagatorAlong_eq_zero (graphFrame n m H T) (fun e => G.edgeMap e) z
    (List.Sublist.refl _) (fun e _ => hp e) W hW hdim

/-- Under the hypotheses of U3, the ordered product of the propagators of all the edges
vanishes. -/
theorem Graph.prod_propagator_eq_zero (G : Graph n m) (hd : 0 < H + T) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (hτ : G.tau H T S < 0) (z : Fin m → Fin H → ℂ)
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod p
      = 0 := by
  obtain ⟨W, hW, hdim⟩ := G.exists_small_subspace hd S hS hτ p fun e _ => hp e
  rw [List.ofFn_eq_map]
  exact prod_propagatorAlong_eq_zero (graphFrame n m H T) (fun e => G.edgeMap e) z
    (l' := G.edgeList S) List.filter_sublist (fun e _ => hp e) W hW hdim

/-- **Statement U3 of `SPEC.md`, for test data.** Under the hypotheses of U3, the form
`Ω_Γ[a](z)` vanishes where all Schwinger times are positive, for every form `a` on the
positions. -/
theorem Graph.u3_testForm (G : Graph n m) (hd : 0 < H + T) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (hτ : G.tau H T S < 0) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    G.testForm a z p = 0 := by
  rw [Graph.testForm, Pi.mul_apply, G.prod_propagator_eq_zero hd S hS hτ z hp, mul_zero]

/-- The generator of forms on the positions of `n + 1` vertices which corresponds to a
generator for the first `n` vertices. -/
def castDir (j : GraphDir n m H T) : GraphDir (n + 1) m H T :=
  match ofLex j with
  | Sum.inl p => GraphDir.pos (Fin.castSucc (ofLex p).1) (ofLex p).2
  | Sum.inr e => GraphDir.time e

/-- The restriction to the configurations with the last vertex at the origin does not change the
differential of a Schwinger time. -/
theorem timeVec_castDir (e : Fin m) :
    LinearMap.funLeft ℂ ℂ castDir (timeVec e : GraphDir (n + 1) m H T → ℂ) =
      (timeVec e : GraphDir n m H T → ℂ) := by
  funext j
  revert j
  refine Lex.rec ?_
  intro j
  cases j <;> simp [timeVec, castDir, GraphDir.time, GraphDir.pos, Pi.single_apply]

/-- The restriction to the configurations with the last vertex at the origin annihilates the
differentials of the position of this vertex, and does not change those of the others. -/
theorem posVec_castDir (v : Fin (n + 1)) (a : Fin H ⊕ₗ Fin T) :
    LinearMap.funLeft ℂ ℂ castDir (posVec v a : GraphDir (n + 1) m H T → ℂ) =
      Fin.lastCases (motive := fun _ : Fin (n + 1) => GraphDir n m H T → ℂ)
        0 (fun i => posVec i a) v := by
  induction v using Fin.lastCases <;> funext j <;> revert j <;> refine Lex.rec ?_ <;>
    rintro (b | e) <;> simp [posVec, castDir, GraphDir.time, GraphDir.pos, Pi.single_apply]
  revert b
  refine Lex.rec ?_
  rintro ⟨v, j⟩
  simp
  split
  · apply ite_eq_left
    assumption
  · apply ite_eq_right
    assumption

theorem anchor_single (v : Fin n) (w : Space H T) :
    anchor n m H T (Pi.single v w, 0) = (Pi.single (Fin.castSucc v) w, 0) := by
  refine Prod.ext (funext fun u => ?_) rfl
  by_cases hu : (u : ℕ) < n
  · by_cases huv : u = Fin.castSucc v
    · subst huv
      simp [anchor]
    · have h1 : (⟨u, hu⟩ : Fin n) ≠ v := fun h => huv (by rw [← h]; rfl)
      simp [anchor, hu, huv, h1]
  · have huv : u ≠ Fin.castSucc v := fun h => hu (by rw [h]; exact v.isLt)
    simp [anchor, hu, huv]

theorem anchor_zero_left (t : Fin m → ℝ) :
    anchor n m H T ((0 : Fin n → Space H T), t) = (0, t) := by
  refine Prod.ext (funext fun u => ?_) rfl
  simp [anchor]

theorem anchor_frame (j : GraphDir n m H T) :
    anchor n m H T ((graphFrame n m H T).re j) = (graphFrame (n + 1) m H T).re (castDir j)
      ∧ anchor n m H T ((graphFrame n m H T).im j)
        = (graphFrame (n + 1) m H T).im (castDir j) := by
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    exact ⟨anchor_single v _, anchor_single v _⟩
  · exact ⟨anchor_zero_left _, map_zero _⟩

/-- The vector of the symbol of a derivative composed with the anchoring map: the components
of the vector for `n + 1` vertices at the generators of the first `n`. -/
theorem symVec_comp_anchor (f' : GraphSpace (n + 1) m H T →L[ℝ] ℂ) :
    (graphFrame n m H T).symVec (f'.comp (anchor n m H T))
      = LinearMap.funLeft ℂ ℂ castDir ((graphFrame (n + 1) m H T).symVec f') := by
  funext j
  simp only [Frame.symVec, ContinuousLinearMap.comp_apply, LinearMap.funLeft_apply,
    (anchor_frame j).1, (anchor_frame j).2]

/-- The vectors of an anchored edge are those of the edge at the anchored point, restricted to
the generators of the first `n` vertices. -/
theorem Graph.vecsAlong_anchored (G : Graph (n + 1) m) (e : Fin m) (p : GraphSpace n m H T) :
    vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) p
      = (vecsAlong (graphFrame (n + 1) m H T) (G.edgeMap e) (anchor n m H T p)).map
          (LinearMap.funLeft ℂ ℂ castDir) := by
  simp only [vecsAlong, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext a
    exact symVec_comp_anchor ((yD a (G.edgeMap e (anchor n m H T p))).comp (G.edgeMap e))
  · congr 1
    funext b
    exact symVec_comp_anchor ((sD b (G.edgeMap e (anchor n m H T p))).comp (G.edgeMap e))

/-- **Statement U3 of `SPEC.md`, for plane-wave data.** Under the hypotheses of U3 for a set
`S` of vertices, which may contain the last vertex, the form `Ω_Γ(λ, z)` before integration
vanishes where all Schwinger times are positive. -/
theorem Graph.u3_anchoredForm (G : Graph (n + 1) m) (hd : 0 < H + T)
    (S : Finset (Fin (n + 1))) (hS : 2 ≤ S.card) (hτ : G.tau H T S < 0)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) : G.anchoredForm lam z p = 0 := by
  obtain ⟨W, hW, hdim⟩ := G.exists_small_subspace hd S hS hτ (anchor n m H T p)
    fun e _ => hp e
  have h := prod_propagatorAlong_eq_zero (graphFrame n m H T) (fun e => G.anchoredEdgeMap e) z
    (l := List.finRange m) (l' := G.edgeList S) List.filter_sublist (p := p) (fun e _ => hp e)
    (W.map (LinearMap.funLeft ℂ ℂ castDir))
    (fun e he v hv => by
      rw [G.vecsAlong_anchored] at hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact Submodule.mem_map_of_mem (hW e he w hw))
    (lt_of_le_of_lt (Submodule.finrank_map_le _ _) hdim)
  rw [Graph.anchoredForm, Pi.mul_apply, List.ofFn_eq_map, h, mul_zero]

end HTProof
