module

public import HTProof.Universal.GraphSymmetry

/-!
# Statement U4(a): permutations of the order of the vertices

Layer U of `SPEC.md`, section 3.3. No field appears here.

Renaming the vertices by a permutation `τ` multiplies `w_Γ[a](z)` and `ω_Γ(λ, z)` by
`sign(τ)^(H+T)` (`Graph.w_permVertices`, `Graph.omega_permVertices`). The integrand of the
renamed graph is the integrand of the graph at the renamed positions, with the differentials
of the positions renamed. The sign comes from Berezin integration over the differentials of
the positions, which is taken vertex by vertex (`Grassmann.berezin_flatMap_perm`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The graph with the vertices renamed: the vertex `v` becomes `τ v`. -/
def Graph.permVertices (G : Graph n m) (τ : Equiv.Perm (Fin n)) : Graph n m where
  src := τ ∘ G.src
  tgt := τ ∘ G.tgt
  src_ne_tgt e := fun h => G.src_ne_tgt e (τ.injective h)

/-- The renaming of the positions: `(x, t) ↦ (x ∘ τ, t)`. -/
noncomputable def permPos (τ : Equiv.Perm (Fin n)) :
    GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  ((ContinuousLinearMap.pi fun v : Fin n =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (τ v)).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

theorem permPos_apply (τ : Equiv.Perm (Fin n)) (p : GraphSpace n m H T) :
    permPos τ p = (fun v => p.1 (τ v), p.2) := rfl

/-- The renaming of the generators: the differentials of the position of `v` become those of
`τ⁻¹ v`, the `dt_e` are fixed. -/
def permDirV (τ : Equiv.Perm (Fin n)) (j : GraphDir n m H T) : GraphDir n m H T :=
  match ofLex j with
  | Sum.inl q => GraphDir.pos (τ.symm (ofLex q).1) (ofLex q).2
  | Sum.inr e => Sum.inrₗ e

theorem permPos_frame (τ : Equiv.Perm (Fin n)) (j : GraphDir n m H T) :
    permPos τ ((graphFrame n m H T).re j) = (graphFrame n m H T).re (permDirV τ j)
      ∧ permPos τ ((graphFrame n m H T).im j) = (graphFrame n m H T).im (permDirV τ j) := by
  have hsingle : ∀ (v : Fin n) (w : Space H T),
      (fun u => (Pi.single v w : Fin n → Space H T) (τ u)) = Pi.single (τ.symm v) w := by
    intro v w
    funext u
    by_cases h : u = τ.symm v
    · subst h
      simp
    · have h' : τ u ≠ v := fun h'' => h (by rw [← h'', Equiv.symm_apply_apply])
      simp [h, h']
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · revert q
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    exact ⟨Prod.ext (hsingle v _) rfl, Prod.ext (hsingle v _) rfl⟩
  · exact ⟨rfl, rfl⟩

theorem Graph.permVertices_edgeMap (G : Graph n m) (τ : Equiv.Perm (Fin n)) (e : Fin m) :
    (G.permVertices τ).edgeMap (H := H) (T := T) e = (G.edgeMap e).comp (permPos τ) :=
  rfl

/-- The differentials of the position of one vertex, in their order. -/
def posBlock (v : Fin n) : List (GraphDir n m H T) :=
  (List.ofFn fun a : Fin H => GraphDir.pos v (Sum.inlₗ a))
    ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)

theorem posBlock_length (v : Fin n) : (posBlock v : List (GraphDir n m H T)).length = H + T := by
  simp [posBlock]

theorem posList_map_permDirV (τ : Equiv.Perm (Fin n)) :
    (GraphDir.posList : List (GraphDir n m H T)).map (permDirV τ)
      = (List.finRange n).flatMap fun v => posBlock (τ.symm v) := by
  simp only [GraphDir.posList, List.map_flatMap, List.map_append, List.map_ofFn]
  rfl

theorem timePart_relabel_permDirV (τ : Equiv.Perm (Fin n)) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.relabel (permDirV τ) a) = timePart a := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.relabel (permDirV τ))
      = timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.relabel, timePart, ExteriorAlgebra.map_apply_ι]
    rfl
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after renaming them: the sign of the
permutation to the power `H + T`. -/
theorem fibreMap_relabel_permDirV (τ : Equiv.Perm (Fin n)) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.relabel (permDirV τ) a)
      = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T) • fibreMap n m H T a := by
  have hpos : (GraphDir.posList : List (GraphDir n m H T))
      = (List.finRange n).flatMap posBlock := rfl
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_relabel, posList_map_permDirV,
    Grassmann.berezin_flatMap_perm (H + T) posBlock posBlock_length τ.symm, ← hpos, map_smul,
    map_smul, timePart_relabel_permDirV, Equiv.Perm.sign_symm, smul_comm]

/-- The integral over the positions is invariant under renaming the vertices. -/
theorem integral_comp_perm {J : Type*} [LinearOrder J] [Fintype J] (τ : Equiv.Perm (Fin n))
    (f : (Fin n → Space H T) → Grassmann J) :
    Grassmann.integral volume (fun x : Fin n → Space H T => f fun v => x (τ v))
      = Grassmann.integral volume f := by
  have hmap : ∀ x : Fin n → Space H T,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space H T) τ.symm x = fun v => x (τ v) :=
    fun x => funext fun v => by
      have h := MeasurableEquiv.piCongrLeft_apply_apply τ.symm (β := fun _ => Space H T) x (τ v)
      rwa [Equiv.symm_apply_apply] at h
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space H T) τ.symm
  have h : ∀ I : Finset J, ∫ x : Fin n → Space H T, Grassmann.coeff I (f fun v => x (τ v))
      = ∫ x : Fin n → Space H T, Grassmann.coeff I (f x) := fun I => by
    have h1 := hmp.integral_comp' (fun y : Fin n → Space H T => Grassmann.coeff I (f y))
    simp only [hmap] at h1
    exact h1
  simp only [Grassmann.integral, h]

/-- The ordered product of the propagators along the maps composed with the renaming of the
positions: the product along the maps at the renamed point, with the generators renamed. -/
theorem prod_propagatorAlong_permPos (φ : Fin m → GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : ∀ e q, (φ e q).2 = q.2 e) (z : Fin m → Fin H → ℂ) (τ : Equiv.Perm (Fin n))
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (List.ofFn fun e => propagatorAlong (graphFrame n m H T)
        ((φ e).comp (permPos τ)) (z e)).prod p
      = Grassmann.relabel (permDirV τ)
          ((List.ofFn fun e => propagatorAlong (graphFrame n m H T) (φ e) (z e)).prod
            (permPos τ p)) := by
  have hpos : ∀ e, 0 < (φ e (permPos τ p)).2 := fun e => by
    rw [hφ]
    exact hp e
  have hfac : (fun g : Form (GraphSpace n m H T) (GraphDir n m H T) => g p) ∘
        (fun e => propagatorAlong (graphFrame n m H T) ((φ e).comp (permPos τ)) (z e))
      = fun e => Grassmann.relabel (permDirV τ)
          (propagatorAlong (graphFrame n m H T) (φ e) (z e) (permPos τ p)) := funext fun e =>
    propagatorAlong_comp _ _ (permPos τ) (permDirV τ) (fun j => (permPos_frame τ j).1)
      (fun j => (permPos_frame τ j).2) _ _ (hpos e)
  rw [Pi.list_prod_apply, List.map_ofFn, hfac, Pi.list_prod_apply, List.map_ofFn,
    map_list_prod, List.map_ofFn]
  rfl

/-- The renaming of the differentials of the positions, as generators of forms on the
positions. -/
def permPosDir (τ : Equiv.Perm (Fin n)) (q : PosDir n H T) : PosDir n H T :=
  toLex (τ.symm (ofLex q).1, (ofLex q).2)

/-- The test form of the graph with renamed vertices: the form at the renamed positions, with
its differentials renamed. -/
noncomputable def permForm (τ : Equiv.Perm (Fin n))
    (a : Form (Fin n → Space H T) (PosDir n H T)) : Form (Fin n → Space H T) (PosDir n H T) :=
  fun x => Grassmann.relabel (permPosDir τ) (a fun v => x (τ v))

theorem posEmbed_relabel (τ : Equiv.Perm (Fin n)) (c : Grassmann (PosDir n H T)) :
    posEmbed (m := m) (Grassmann.relabel (permPosDir τ) c)
      = Grassmann.relabel (permDirV τ) (posEmbed c) := by
  have h : (posEmbed (n := n) (m := m) (H := H) (T := T)).comp
        (Grassmann.relabel (permPosDir τ))
      = (Grassmann.relabel (permDirV τ)).comp posEmbed := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.relabel, posEmbed, ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    revert j
    refine Lex.rec ?_
    rintro (q | e) <;> rfl
  exact DFunLike.congr_fun h c

/-- **Statement U4(a) of `SPEC.md`, permutation of the vertices, for test data.** Renaming the
vertices by `τ` multiplies `w_Γ[a](z)` by `sign(τ)^(H+T)`, where all Schwinger times are
positive. -/
theorem Graph.w_permVertices (G : Graph n m) (τ : Equiv.Perm (Fin n))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) :
    (G.permVertices τ).w (permForm τ a) z t
      = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.w a z t := by
  have hpt : ∀ x : Fin n → Space H T,
      fibreMap n m H T ((G.permVertices τ).testForm (permForm τ a) z (x, t))
        = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
          • fibreMap n m H T (G.testForm a z (fun v => x (τ v), t)) := by
    intro x
    have hprod := prod_propagatorAlong_permPos (fun e => G.edgeMap (H := H) (T := T) e)
      (fun e q => rfl) z τ (p := (x, t)) ht
    have hform : (G.permVertices τ).testForm (permForm τ a) z (x, t)
        = Grassmann.relabel (permDirV τ) (G.testForm a z (permPos τ (x, t))) := by
      simp only [Graph.testForm, Pi.mul_apply]
      rw [map_mul (Grassmann.relabel (permDirV τ)), ← posEmbed_relabel]
      exact congrArg _ hprod
    rw [hform, fibreMap_relabel_permDirV]
    rfl
  rw [Graph.w, fibreIntegral_eq_fibre, Graph.w, fibreIntegral_eq_fibre]
  change Grassmann.integral volume (fun x : Fin n → Space H T =>
      fibreMap n m H T ((G.permVertices τ).testForm (permForm τ a) z (x, t))) = _
  simp only [hpt]
  rw [Grassmann.integral_const_smul, integral_comp_perm τ
    (fun y : Fin n → Space H T => fibreMap n m H T (G.testForm a z (y, t)))]
  rfl

/-- The permutation of `n + 1` vertices which permutes the first `n` and fixes the last. -/
def extendLast (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr τ).trans finSuccEquivLast.symm)

theorem extendLast_castSucc (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    extendLast τ (Fin.castSucc v) = Fin.castSucc (τ v) := by
  simp [extendLast]

theorem extendLast_last (τ : Equiv.Perm (Fin n)) : extendLast τ (Fin.last n) = Fin.last n := by
  simp [extendLast]

theorem anchorPos_extendLast (τ : Equiv.Perm (Fin n)) (x : Fin n → Space H T)
    (v : Fin (n + 1)) :
    anchorPos n H T x (extendLast τ v) = anchorPos n H T (fun u => x (τ u)) v := by
  refine Fin.lastCases ?_ (fun u => ?_) v
  · rw [extendLast_last, anchorPos_last, anchorPos_last]
  · rw [extendLast_castSucc, anchorPos_castSucc, anchorPos_castSucc]

theorem Graph.permVertices_anchoredEdgeMap (G : Graph (n + 1) m) (τ : Equiv.Perm (Fin n))
    (e : Fin m) :
    (G.permVertices (extendLast τ)).anchoredEdgeMap (H := H) (T := T) e
      = (G.anchoredEdgeMap e).comp (permPos τ) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
  change anchorPos n H T p.1 (extendLast τ (G.src e)) - anchorPos n H T p.1 (extendLast τ (G.tgt e))
    = anchorPos n H T (fun u => p.1 (τ u)) (G.src e) - anchorPos n H T (fun u => p.1 (τ u)) (G.tgt e)
  rw [anchorPos_extendLast, anchorPos_extendLast]

theorem planeWave_permPos (lam : Fin n → Fin H → ℂ) (τ : Equiv.Perm (Fin n))
    (p : GraphSpace n m H T) :
    planeWave (fun v => lam (τ.symm v)) p = planeWave lam (permPos τ p) := by
  simp only [planeWave, permPos_apply]
  congr 1
  rw [← Equiv.sum_comp τ]
  simp

/-- Before the integration over the positions: the integrand of the graph with its vertices
other than the last renamed by `τ` is `sign(τ)^(H+T)` times the integrand of the graph at the
permuted positions. -/
theorem Graph.fibreMap_anchoredForm_permVertices (G : Graph (n + 1) m) (τ : Equiv.Perm (Fin n))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x : Fin n → Space H T) :
    fibreMap n m H T
        ((G.permVertices (extendLast τ)).anchoredForm (fun v => lam (τ.symm v)) z (x, t))
      = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • fibreMap n m H T (G.anchoredForm lam z (fun v => x (τ v), t)) := by
  have hprod := prod_propagatorAlong_permPos
    (fun e => G.anchoredEdgeMap (H := H) (T := T) e) (fun e q => rfl) z τ (p := (x, t)) ht
  have hmaps : (fun e => propagatorAlong (graphFrame n m H T)
        ((G.permVertices (extendLast τ)).anchoredEdgeMap e) (z e))
      = fun e => propagatorAlong (graphFrame n m H T)
        ((G.anchoredEdgeMap e).comp (permPos τ)) (z e) := by
    funext e
    rw [G.permVertices_anchoredEdgeMap τ e]
  have hform : (G.permVertices (extendLast τ)).anchoredForm (fun v => lam (τ.symm v)) z (x, t)
      = Grassmann.relabel (permDirV τ) (G.anchoredForm lam z (permPos τ (x, t))) := by
    simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun]
    rw [hmaps, hprod, map_mul (Grassmann.relabel (permDirV τ)), AlgHom.commutes,
      planeWave_permPos]
  rw [hform, fibreMap_relabel_permDirV]
  rfl

/-- **Statement U4(a) of `SPEC.md`, permutation of the vertices, for plane-wave data.**
Renaming the vertices other than the last by `τ`, with their momenta, multiplies `ω_Γ(λ, z)`
by `sign(τ)^(H+T)`, where all Schwinger times are positive. -/
theorem Graph.omega_permVertices (G : Graph (n + 1) m) (T : ℕ) (τ : Equiv.Perm (Fin n))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permVertices (extendLast τ)).omega T (fun v => lam (τ.symm v)) z t
      = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.omega T lam z t := by
  have hpt := fun x : Fin n → Space H T => G.fibreMap_anchoredForm_permVertices τ lam z ht x
  rw [Graph.omega, fibreIntegral_eq_fibre, Graph.omega, fibreIntegral_eq_fibre]
  change Grassmann.integral volume (fun x : Fin n → Space H T =>
      fibreMap n m H T
        ((G.permVertices (extendLast τ)).anchoredForm (fun v => lam (τ.symm v)) z (x, t))) = _
  simp only [hpt]
  rw [Grassmann.integral_const_smul, integral_comp_perm τ
    (fun y : Fin n → Space H T => fibreMap n m H T (G.anchoredForm lam z (y, t)))]
  rfl

end HTProof
