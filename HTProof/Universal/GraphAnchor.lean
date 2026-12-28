module

public import HTProof.Universal.GraphVertexPerm
public import HTProof.Universal.GraphScaling
public import HTProof.Analysis.BerezinSubst
public import HTProof.Analysis.LinearChange

/-!
# Statement U4(a): permutations which move the last vertex

Layer U of `SPEC.md`, section 3.3. No field appears here.

`ω_Γ(λ, z)` is defined with the last vertex at the origin, and that vertex carries the momentum
`-∑_v λ_v` (`extLam`). Exchanging a vertex `u` with the last one moves the origin to `u`. The
change of variables `x_w ↦ x_w - x_u` for `w ≠ u`, `x_u ↦ -x_u` is a linear involution, so it
preserves the measure; it substitutes the differentials of the positions linearly, and Berezin
integration gives the factor `(-1)^(H+T)` (`Graph.omega_swapLast`).

`Graph.omega_permVertices_all`: for every permutation `π` of the `n + 1` vertices,
`ω_{πΓ}(πλ, z) = sign(π)^(H+T) ω_Γ(λ, z)`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The momenta of all the vertices: the last vertex carries minus the sum of the others. -/
noncomputable def extLam (lam : Fin n → Fin H → ℂ) : Fin (n + 1) → Fin H → ℂ :=
  Fin.snoc (α := fun _ => Fin H → ℂ) lam (-∑ w, lam w)

theorem extLam_castSucc (lam : Fin n → Fin H → ℂ) (v : Fin n) :
    extLam lam (Fin.castSucc v) = lam v := by
  simp [extLam]

theorem extLam_last (lam : Fin n → Fin H → ℂ) : extLam lam (Fin.last n) = -∑ w, lam w := by
  simp [extLam]

/-- The momenta of all the vertices add up to zero. -/
theorem sum_extLam (lam : Fin n → Fin H → ℂ) : ∑ v, extLam lam v = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [extLam_castSucc, extLam_last]

/-- The momenta of the vertices other than the last, after renaming the vertices by `π`. -/
noncomputable def permLam (π : Equiv.Perm (Fin (n + 1))) (lam : Fin n → Fin H → ℂ) :
    Fin n → Fin H → ℂ :=
  fun v => extLam lam (π.symm (Fin.castSucc v))

theorem extLam_permLam (π : Equiv.Perm (Fin (n + 1))) (lam : Fin n → Fin H → ℂ) :
    extLam (permLam π lam) = fun v => extLam lam (π.symm v) := by
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · have h := sum_extLam lam
    rw [← Equiv.sum_comp π.symm, Fin.sum_univ_castSucc] at h
    rw [extLam_last]
    exact (eq_neg_of_add_eq_zero_right h).symm
  · rw [extLam_castSucc]
    rfl

theorem permLam_mul (π₁ π₂ : Equiv.Perm (Fin (n + 1))) (lam : Fin n → Fin H → ℂ) :
    permLam (π₁ * π₂) lam = permLam π₁ (permLam π₂ lam) := by
  funext v
  change extLam lam ((π₁ * π₂).symm (Fin.castSucc v))
    = extLam (permLam π₂ lam) (π₁.symm (Fin.castSucc v))
  rw [extLam_permLam]
  rfl

theorem permLam_one (lam : Fin n → Fin H → ℂ) : permLam 1 lam = lam :=
  funext fun v => extLam_castSucc lam v

theorem permLam_extendLast (τ : Equiv.Perm (Fin n)) (lam : Fin n → Fin H → ℂ) :
    permLam (extendLast τ) lam = fun v => lam (τ.symm v) := by
  funext v
  have h : (extendLast τ).symm (Fin.castSucc v) = Fin.castSucc (τ.symm v) := by
    rw [Equiv.symm_apply_eq, extendLast_castSucc, Equiv.apply_symm_apply]
  change extLam lam ((extendLast τ).symm (Fin.castSucc v)) = _
  rw [h, extLam_castSucc]

/-- The exchange of the vertex `u` with the last vertex. -/
def swapLast (u : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (Fin.castSucc u) (Fin.last n)

theorem permLam_swapLast_self (u : Fin n) (lam : Fin n → Fin H → ℂ) :
    permLam (swapLast u) lam u = -∑ w, lam w := by
  change extLam lam ((Equiv.swap (Fin.castSucc u) (Fin.last n)).symm (Fin.castSucc u)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_left, extLam_last]

theorem permLam_swapLast_of_ne (u : Fin n) (lam : Fin n → Fin H → ℂ) {w : Fin n}
    (h : w ≠ u) : permLam (swapLast u) lam w = lam w := by
  have h1 : Fin.castSucc w ≠ Fin.castSucc u := fun h' => h (Fin.castSucc_injective _ h')
  have h2 : Fin.castSucc w ≠ Fin.last n := (Fin.castSucc_lt_last w).ne
  change extLam lam ((Equiv.swap (Fin.castSucc u) (Fin.last n)).symm (Fin.castSucc w)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2, extLam_castSucc]

/-- The change of positions which moves the origin from the last vertex to the vertex `u`:
`x_w ↦ x_w - x_u` for `w ≠ u`, and `x_u ↦ -x_u`, the position of the old last vertex. -/
noncomputable def shearPos (u : Fin n) : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T) where
  toFun x w := if w = u then -x u else x w - x u
  map_add' x y := by
    funext w
    by_cases h : w = u
    · simp only [h, ↓reduceIte, Pi.add_apply, neg_add]
    · simp only [h, ↓reduceIte, Pi.add_apply, add_sub_add_comm]
  map_smul' r x := by
    funext w
    by_cases h : w = u
    · simp only [h, ↓reduceIte, Pi.smul_apply, smul_neg, RingHom.id_apply]
    · simp only [h, ↓reduceIte, Pi.smul_apply, smul_sub, RingHom.id_apply]

theorem shearPos_apply (u : Fin n) (x : Fin n → Space H T) (w : Fin n) :
    shearPos u x w = if w = u then -x u else x w - x u := rfl

/-- The change of origin is an involution. -/
theorem shearPos_shearPos (u : Fin n) (x : Fin n → Space H T) :
    shearPos u (shearPos u x) = x := by
  funext w
  by_cases h : w = u
  · subst h
    simp [shearPos_apply]
  · simp [shearPos_apply, h]

/-- The change of origin on the positions, with the Schwinger times fixed. -/
noncomputable def shearG (u : Fin n) : GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  ((LinearMap.toContinuousLinearMap (shearPos (H := H) (T := T) u)).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

theorem shearG_apply (u : Fin n) (p : GraphSpace n m H T) :
    shearG u p = (shearPos u p.1, p.2) := rfl

/-- After the change of origin and the exchange of `u` with the last vertex, every position is
the old position minus that of `u`. -/
theorem anchorPos_shear (u : Fin n) (x : Fin n → Space H T) (v : Fin (n + 1)) :
    anchorPos n H T (shearPos u x) (swapLast u v) = anchorPos n H T x v - x u := by
  refine Fin.lastCases ?_ (fun w => ?_) v
  · rw [swapLast, Equiv.swap_apply_right, anchorPos_castSucc, anchorPos_last, zero_sub,
      shearPos_apply]
    simp only [↓reduceIte]
  · by_cases h : w = u
    · subst h
      rw [swapLast, Equiv.swap_apply_left, anchorPos_last, anchorPos_castSucc, sub_self]
    · have h1 : Fin.castSucc w ≠ Fin.castSucc u := fun h' => h (Fin.castSucc_injective _ h')
      have h2 : Fin.castSucc w ≠ Fin.last n := (Fin.castSucc_lt_last w).ne
      rw [swapLast, Equiv.swap_apply_of_ne_of_ne h1 h2, anchorPos_castSucc, anchorPos_castSucc,
        shearPos_apply]
      simp only [h, ↓reduceIte]

/-- The edge maps of the graph are those of the graph with `u` and the last vertex exchanged,
after the change of origin. -/
theorem Graph.anchoredEdgeMap_swapLast (G : Graph (n + 1) m) (u : Fin n) (e : Fin m) :
    ((G.permVertices (swapLast u)).anchoredEdgeMap (H := H) (T := T) e).comp (shearG u)
      = G.anchoredEdgeMap e := by
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
  change anchorPos n H T (shearPos u p.1) (swapLast u (G.src e))
      - anchorPos n H T (shearPos u p.1) (swapLast u (G.tgt e))
    = anchorPos n H T p.1 (G.src e) - anchorPos n H T p.1 (G.tgt e)
  rw [anchorPos_shear, anchorPos_shear, sub_sub_sub_cancel_right]

/-- The plane wave with the momenta of the exchanged vertices, after the change of origin. -/
theorem planeWave_shear (u : Fin n) (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) :
    planeWave (permLam (swapLast u) lam) (shearG u p) = planeWave lam p := by
  have key : ∀ a, ∑ w, permLam (swapLast u) lam w a * (shearPos u p.1 w).1 a
      = ∑ w, lam w a * (p.1 w).1 a := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ (fun w => lam w a * (p.1 w).1 a) (Finset.mem_univ u)]
    have h1 : ∑ w ∈ Finset.univ.erase u,
          permLam (swapLast u) lam w a * (shearPos u p.1 w).1 a
        = ∑ w ∈ Finset.univ.erase u, lam w a * (p.1 w).1 a
          - (∑ w ∈ Finset.univ.erase u, lam w a) * (p.1 u).1 a := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwu : w ≠ u := Finset.ne_of_mem_erase hw
      rw [permLam_swapLast_of_ne u lam hwu, shearPos_apply]
      simp only [hwu, ↓reduceIte, Prod.fst_sub, Pi.sub_apply]
      ring
    have h2 : permLam (swapLast u) lam u a
        = -(lam u a + ∑ w ∈ Finset.univ.erase u, lam w a) := by
      rw [permLam_swapLast_self, Pi.neg_apply, Finset.sum_apply,
        Finset.add_sum_erase Finset.univ (fun w => lam w a) (Finset.mem_univ u)]
    rw [h1, h2, shearPos_apply]
    simp only [↓reduceIte, Prod.fst_neg, Pi.neg_apply]
    ring
  have hL := Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin H)))
    (f := fun w a => permLam (swapLast u) lam w a * (shearPos u p.1 w).1 a)
  have hR := Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin H))) (f := fun w a => lam w a * (p.1 w).1 a)
  change exp (∑ w, ∑ a, permLam (swapLast u) lam w a * (shearPos u p.1 w).1 a)
    = exp (∑ w, ∑ a, lam w a * (p.1 w).1 a)
  rw [hL, hR]
  exact congrArg exp (Finset.sum_congr rfl fun a _ => key a)

/-- The factor of a generator under the change of origin: `-1` for the differentials of the
position of `u`. -/
noncomputable def shearKappa (u : Fin n) (j : GraphDir n m H T) : ℂ :=
  match ofLex j with
  | Sum.inl q => if (ofLex q).1 = u then -1 else 1
  | Sum.inr _ => 1

/-- The coefficient with which the differential of the same coordinate of the vertex `w` enters
the component of a generator: `-1` for a differential of the position of `u` and `w ≠ u`. -/
noncomputable def shearAlpha (u : Fin n) (j : GraphDir n m H T) (w : Fin n) : ℂ :=
  match ofLex j with
  | Sum.inl q => if (ofLex q).1 = u ∧ w ≠ u then -1 else 0
  | Sum.inr _ => 0

/-- The differential of the same coordinate at the vertex `w`. -/
def shearTarget (j : GraphDir n m H T) (w : Fin n) : GraphDir n m H T :=
  match ofLex j with
  | Sum.inl q => GraphDir.pos w (ofLex q).2
  | Sum.inr e => GraphDir.time e

/-- The linear substitution of the generators under the change of origin. -/
noncomputable def shearSubst (u : Fin n) :
    (GraphDir n m H T → ℂ) →ₗ[ℂ] (GraphDir n m H T → ℂ) :=
  Grassmann.substMap (shearKappa u) (shearAlpha u) shearTarget

theorem shearPos_single (u v : Fin n) (ξ : Space H T) :
    shearPos u (Pi.single v ξ)
      = if v = u then -∑ w, (Pi.single w ξ : Fin n → Space H T) else Pi.single v ξ := by
  funext w
  by_cases hv : v = u
  · subst hv
    rw [shearPos_apply]
    simp only [↓reduceIte]
    have hsum : (∑ w' : Fin n, (Pi.single w' ξ : Fin n → Space H T)) w = ξ := by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [Pi.neg_apply, hsum]
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  · rw [shearPos_apply]
    simp only [hv, ↓reduceIte]
    by_cases hw : w = u
    · subst hw
      simp [Pi.single_eq_of_ne (Ne.symm hv)]
    · simp [hw, Pi.single_eq_of_ne (Ne.symm hv)]

theorem sum_ite_ne_neg_one (u : Fin n) (f : Fin n → ℂ) :
    ∑ w, (if w ≠ u then (-1 : ℂ) else 0) * f w = -∑ w, f w + f u := by
  have h : ∀ w, (if w ≠ u then (-1 : ℂ) else 0) * f w
      = -f w + (if w = u then f w else 0) := fun w => by
    by_cases hw : w = u <;> simp [hw]
  simp only [h, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The vector of the symbol of a derivative composed with the change of origin. -/
theorem symVec_comp_shearG (u : Fin n) (L : GraphSpace n m H T →L[ℝ] ℂ) :
    (graphFrame n m H T).symVec (L.comp (shearG u))
      = shearSubst u ((graphFrame n m H T).symVec L) := by
  have hdir : ∀ (v : Fin n) (ξ : Space H T),
      L (shearG u ((Pi.single v ξ, 0) : GraphSpace n m H T))
        = if v = u then -∑ w, L ((Pi.single w ξ, 0) : GraphSpace n m H T)
          else L ((Pi.single v ξ, 0) : GraphSpace n m H T) := by
    intro v ξ
    rw [shearG_apply]
    simp only [shearPos_single]
    split_ifs with hv
    · have h : ((-∑ w, (Pi.single w ξ : Fin n → Space H T), (0 : Fin m → ℝ)) :
          GraphSpace n m H T) = -∑ w, ((Pi.single w ξ, 0) : GraphSpace n m H T) := by
        refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [h, map_neg, map_sum]
    · rfl
  funext j
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · revert q
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    change L (shearG u ((Pi.single v ((frame H T).re (Sum.inlₗ i)).1, 0) : GraphSpace n m H T))
        + I * L (shearG u
            ((Pi.single v ((frame H T).im (Sum.inlₗ i)).1, 0) : GraphSpace n m H T))
      = (if v = u then (-1 : ℂ) else 1)
          * (L ((Pi.single v ((frame H T).re (Sum.inlₗ i)).1, 0) : GraphSpace n m H T)
            + I * L ((Pi.single v ((frame H T).im (Sum.inlₗ i)).1, 0) : GraphSpace n m H T))
        + ∑ w, (if v = u ∧ w ≠ u then (-1 : ℂ) else 0)
          * (L ((Pi.single w ((frame H T).re (Sum.inlₗ i)).1, 0) : GraphSpace n m H T)
            + I * L ((Pi.single w ((frame H T).im (Sum.inlₗ i)).1, 0) : GraphSpace n m H T))
    rw [hdir, hdir]
    by_cases hv : v = u
    · simp only [hv, ↓reduceIte, true_and]
      rw [sum_ite_ne_neg_one, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp only [hv, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
  · have h1 : shearG u ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T) = (0, Pi.single e 1) := by
      rw [shearG_apply]
      exact Prod.ext (map_zero _) rfl
    change L (shearG u ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T))
        + I * L (shearG u (0 : GraphSpace n m H T))
      = (1 : ℂ) * (L ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T)
            + I * L (0 : GraphSpace n m H T))
        + ∑ w : Fin n, (0 : ℂ) * (L ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T)
            + I * L (0 : GraphSpace n m H T))
    rw [h1, map_zero]
    simp

/-- The graph integrand is the integrand of the graph with `u` and the last vertex exchanged,
at the point after the change of origin, with the generators substituted. -/
theorem Graph.anchoredForm_swapLast (G : Graph (n + 1) m) (u : Fin n)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    G.anchoredForm lam z p
      = ExteriorAlgebra.map (shearSubst u)
          ((G.permVertices (swapLast u)).anchoredForm (permLam (swapLast u) lam) z
            (shearG u p)) := by
  have hedge : ∀ e, propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e) p
      = ExteriorAlgebra.map (shearSubst u)
          (propagatorAlong (graphFrame n m H T)
            ((G.permVertices (swapLast u)).anchoredEdgeMap e) (z e) (shearG u p)) := fun e => by
    have h := propagatorAlong_comp_linear (graphFrame n m H T) (graphFrame n m H T) (shearG u)
      (shearSubst u) (symVec_comp_shearG u)
      ((G.permVertices (swapLast u)).anchoredEdgeMap e) (z e) (p := p) (hp e)
    rwa [G.anchoredEdgeMap_swapLast u e] at h
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply, List.map_ofFn,
    Function.comp_def, hedge, planeWave_shear]
  rw [map_mul, AlgHom.commutes, map_list_prod, List.map_ofFn]
  rfl

/-- The product of the factors of the differentials of the positions. -/
theorem prod_shearKappa_posList (u : Fin n) :
    ((GraphDir.posList : List (GraphDir n m H T)).map (shearKappa u)).prod
      = (-1 : ℂ) ^ (H + T) := by
  have hblock : ∀ v : Fin n, ((posBlock v : List (GraphDir n m H T)).map (shearKappa u)).prod
      = (if v = u then (-1 : ℂ) else 1) ^ (H + T) := fun v => by
    rw [list_prod_map_eq_pow (shearKappa u) (if v = u then (-1 : ℂ) else 1) (posBlock v) ?_,
      posBlock_length]
    intro j hj
    simp only [posBlock, List.mem_append, List.mem_ofFn] at hj
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := hj <;> rfl
  have hpos : (GraphDir.posList : List (GraphDir n m H T))
      = (List.finRange n).flatMap posBlock := rfl
  rw [hpos, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  have hfun : (List.prod ∘ fun v : Fin n =>
      (posBlock v : List (GraphDir n m H T)).map (shearKappa u))
      = fun v => (if v = u then (-1 : ℂ) else 1) ^ (H + T) := funext hblock
  rw [hfun, ← Fin.prod_univ_def, Finset.prod_pow,
    Finset.prod_ite_eq' Finset.univ u (fun _ => (-1 : ℂ))]
  simp

/-- The substitution of the generators does not change the part in the differentials of the
Schwinger times. -/
theorem timePart_shearSubst (u : Fin n) (a : Grassmann (GraphDir n m H T)) :
    timePart (ExteriorAlgebra.map (shearSubst u) a) = timePart a := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp
        (ExteriorAlgebra.map (shearSubst u)) = timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    have h1 : LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) (shearSubst u v)
        = LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) v := by
      funext e
      change (1 : ℂ) * v (GraphDir.time e) + ∑ w : Fin n, (0 : ℂ) * v (GraphDir.time e)
        = v (GraphDir.time e)
      simp
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, timePart,
      ExteriorAlgebra.map_apply_ι, h1]
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after the substitution of the
generators: the sign `(-1)^(H+T)`. -/
theorem fibreMap_shearSubst (u : Fin n) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (ExteriorAlgebra.map (shearSubst u) a)
      = (-1 : ℂ) ^ (H + T) • fibreMap n m H T a := by
  have hα : ∀ (j : GraphDir n m H T) (w : Fin n), shearAlpha u j w ≠ 0 →
      ∀ w', shearAlpha u (shearTarget j w) w' = 0 := by
    refine Lex.rec ?_
    rintro (q | e)
    · revert q
      refine Lex.rec ?_
      rintro ⟨v, i⟩ w hw w'
      have hwu : w ≠ u := fun h => hw (by
        change (if v = u ∧ w ≠ u then (-1 : ℂ) else 0) = 0
        simp [h])
      change (if w = u ∧ w' ≠ u then (-1 : ℂ) else 0) = 0
      simp [hwu]
    · intro w hw
      exact absurd rfl hw
  have hl : ∀ j ∈ (GraphDir.posList : List (GraphDir n m H T)), ∀ w,
      shearAlpha u j w ≠ 0 → shearTarget j w ∈ (GraphDir.posList : List (GraphDir n m H T)) := by
    refine Lex.rec ?_
    rintro (q | e)
    · revert q
      refine Lex.rec ?_
      rintro ⟨v, i⟩ _ w _
      exact pos_mem_posList w i
    · intro _ w hw
      exact absurd rfl hw
  have hb := Grassmann.berezin_substMap (shearKappa u) (shearAlpha u) shearTarget hα
    (GraphDir.posList : List (GraphDir n m H T)) hl a
  have hb' : Grassmann.berezin GraphDir.posList (ExteriorAlgebra.map (shearSubst u) a)
      = (-1 : ℂ) ^ (H + T)
        • ExteriorAlgebra.map (shearSubst u) (Grassmann.berezin GraphDir.posList a) := by
    rw [← prod_shearKappa_posList (m := m) u]
    exact hb
  rw [fibreMap_apply, fibreMap_apply, hb', map_smul, timePart_shearSubst, smul_comm]

/-- The change of origin, as a linear automorphism. -/
noncomputable def shearPosEquiv (u : Fin n) : (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T) :=
  LinearEquiv.ofInvolutive (shearPos u) (shearPos_shearPos u)

/-- **Exchanging a vertex with the last vertex** multiplies `ω_Γ(λ, z)` by `(-1)^(H+T)`, where
all Schwinger times are positive. The new last vertex is `u`, and the old last vertex carries
the momentum `-∑_v λ_v`. -/
theorem Graph.omega_swapLast (G : Graph (n + 1) m) (T : ℕ) (u : Fin n)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permVertices (swapLast u)).omega T (permLam (swapLast u) lam) z t
      = (-1 : ℂ) ^ (H + T) • G.omega T lam z t := by
  have h1 : ∀ (G' : Graph (n + 1) m) (lam' : Fin n → Fin H → ℂ), G'.omega T lam' z t
      = Grassmann.integral volume fun x : Fin n → Space H T =>
          fibreMap n m H T (G'.anchoredForm lam' z (x, t)) := fun G' lam' => by
    rw [Graph.omega, fibreIntegral_eq_fibre]
    rfl
  have hdet : |LinearMap.det ((shearPosEquiv (H := H) (T := T) u :
      (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 :=
    abs_det_of_involutive (shearPos u) (shearPos_shearPos u)
  have h3 : (fun x : Fin n → Space H T => fibreMap n m H T (G.anchoredForm lam z (x, t)))
      = fun x => (-1 : ℂ) ^ (H + T) • fibreMap n m H T
          ((G.permVertices (swapLast u)).anchoredForm (permLam (swapLast u) lam) z
            (shearPosEquiv u x, t)) := by
    funext x
    rw [G.anchoredForm_swapLast u lam z (p := (x, t)) ht, fibreMap_shearSubst]
    rfl
  have hkey : G.omega T lam z t = (-1 : ℂ) ^ (H + T)
      • (G.permVertices (swapLast u)).omega T (permLam (swapLast u) lam) z t := by
    rw [h1 G lam, h3, Grassmann.integral_const_smul,
      Grassmann.integral_comp_linearEquiv volume (shearPosEquiv u) hdet
        (fun y : Fin n → Space H T => fibreMap n m H T
          ((G.permVertices (swapLast u)).anchoredForm (permLam (swapLast u) lam) z (y, t))),
      h1]
  rw [hkey, smul_smul, ← mul_pow]
  simp

theorem Graph.permVertices_mul (G : Graph n m) (π₁ π₂ : Equiv.Perm (Fin n)) :
    G.permVertices (π₁ * π₂) = (G.permVertices π₂).permVertices π₁ := rfl

theorem Graph.permVertices_one (G : Graph n m) : G.permVertices 1 = G := rfl

theorem swap_castSucc_eq (a b : Fin n) :
    Equiv.swap (Fin.castSucc a) (Fin.castSucc b) = extendLast (Equiv.swap a b) := by
  refine Equiv.ext fun v => ?_
  refine Fin.lastCases ?_ (fun w => ?_) v
  · rw [extendLast_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
      (Fin.castSucc_lt_last b).ne']
  · rw [extendLast_castSucc, (Fin.castSucc_injective n).swap_apply]

/-- **Statement U4(a) of `SPEC.md`, permutation of the vertices, for plane-wave data.**
Renaming the `n + 1` vertices by any permutation `π`, with their momenta, multiplies
`ω_Γ(λ, z)` by `sign(π)^(H+T)`, where all Schwinger times are positive. The momentum of the
last vertex is `-∑_v λ_v`. -/
theorem Graph.omega_permVertices_all (T : ℕ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (π : Equiv.Perm (Fin (n + 1))) :
    ∀ (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ),
      (G.permVertices π).omega T (permLam π lam) z t
        = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.omega T lam z t := by
  have hswap : ∀ x y : Fin (n + 1), x ≠ y →
      ∀ (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ),
        (G.permVertices (Equiv.swap x y)).omega T (permLam (Equiv.swap x y) lam) z t
          = (-1 : ℂ) ^ (H + T) • G.omega T lam z t := by
    intro x y
    refine Fin.lastCases ?_ (fun a => ?_) x
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · intro h
        exact absurd rfl h
      · intro _ G lam
        rw [Equiv.swap_comm]
        exact G.omega_swapLast T b lam z ht
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · intro _ G lam
        exact G.omega_swapLast T a lam z ht
      · intro hab G lam
        have hab' : a ≠ b := fun h => hab (by rw [h])
        rw [swap_castSucc_eq, permLam_extendLast,
          G.omega_permVertices T (Equiv.swap a b) lam z ht, Equiv.Perm.sign_swap hab']
        simp
  refine Equiv.Perm.swap_induction_on π ?_ ?_
  · intro G lam
    rw [Graph.permVertices_one, permLam_one, Equiv.Perm.sign_one]
    simp
  · intro f x y hxy ih G lam
    rw [Graph.permVertices_mul, permLam_mul, hswap x y hxy, ih, smul_smul,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ← mul_pow]
    congr 2
    simp

end HTProof
