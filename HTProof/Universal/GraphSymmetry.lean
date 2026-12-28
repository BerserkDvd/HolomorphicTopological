module

public import HTProof.Universal.GraphProjective
public import HTProof.Analysis.Scaling

/-!
# Statement U4: symmetries

Layer U of `SPEC.md`, section 3.3. No field appears here.

* Reversing an edge and changing the sign of its shift multiplies the forms `ω_Γ(λ, z)` and
  `w_Γ[a](z)` by `(-1)^(H+T)` (`Graph.omega_reverse`, `Graph.w_reverse`).
* A permutation `σ` of the order of the edges multiplies them by `sign(σ)^(H+T)`, with the
  Schwinger times and their differentials relabelled (`Graph.omega_permEdges`,
  `Graph.w_permEdges`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The reflection of spacetime, with the Schwinger time fixed. -/
noncomputable def negSpace : SpaceTime H T →L[ℝ] SpaceTime H T :=
  (-(ContinuousLinearMap.fst ℝ (Space H T) ℝ)).prod (ContinuousLinearMap.snd ℝ (Space H T) ℝ)

@[simp] theorem negSpace_apply (q : SpaceTime H T) : negSpace q = (-q.1, q.2) := rfl

theorem yCoord_negSpace (a : Fin H) (q : SpaceTime H T) :
    yCoord a (negSpace q) = -yCoord a q := by
  simp [yCoord, neg_div]

theorem sCoord_negSpace (b : Fin T) (q : SpaceTime H T) :
    sCoord b (negSpace q) = -sCoord b q := by
  simp [sCoord, neg_div]

/-- The weight is invariant under the reflection together with the change of sign of the
shift. -/
theorem weightAt_negSpace (z : Fin H → ℂ) (q : SpaceTime H T) :
    weightAt (-z) (negSpace q) = weightAt z q := by
  have h1 : ∀ a, ((negSpace q).1.1 a + (-z) a) * yCoord a (negSpace q)
      = (q.1.1 a + z a) * yCoord a q := fun a => by
    rw [yCoord_negSpace]
    simp only [negSpace_apply, Prod.fst_neg, Pi.neg_apply]
    ring
  simp only [weightAt, h1, sCoord_negSpace, neg_sq]

section Along

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] [Fintype J]

/-- The one-forms of the propagator along a reflected map are the negatives. -/
theorem formsAlong_negSpace (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) :
    formsAlong F (negSpace.comp φ) = (formsAlong F φ).map Neg.neg := by
  simp only [formsAlong, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext a
    simp only [Function.comp, ContinuousLinearMap.comp_apply, yCoord_negSpace]
    exact Form.d_ofFun_neg F _
  · congr 1
    funext b
    simp only [Function.comp, ContinuousLinearMap.comp_apply, sCoord_negSpace]
    exact Form.d_ofFun_neg F _

theorem formsAlong_length (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) :
    (formsAlong F φ).length = H + T := by
  simp [formsAlong]

/-- The propagator along a reflected map with the opposite shift is `(-1)^(H+T)` times the
propagator. -/
theorem propagatorAlong_negSpace (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ) :
    propagatorAlong F (negSpace.comp φ) (-z) = (-1 : ℂ) ^ (H + T) • propagatorAlong F φ z := by
  have hw : (fun p => weightAt (-z) ((negSpace.comp φ) p)) = fun p => weightAt z (φ p) :=
    funext fun p => weightAt_negSpace z (φ p)
  unfold propagatorAlong
  rw [hw, formsAlong_negSpace, List.prod_map_neg, formsAlong_length]
  funext p
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Pi.smul_apply]
  rcases Nat.even_or_odd (H + T) with h | h <;> simp [h.neg_one_pow]

/-- The ordered product of the propagators along a family of maps, when one map is reflected
and its shift changes sign. -/
theorem prod_propagatorAlong_negSpace (F : Frame E J) {m : ℕ}
    (φ φ' : Fin m → E →L[ℝ] SpaceTime H T) (z z' : Fin m → Fin H → ℂ) (e₀ : Fin m)
    (hφ₀ : φ' e₀ = negSpace.comp (φ e₀)) (hz₀ : z' e₀ = -z e₀)
    (hφ : ∀ e, e ≠ e₀ → φ' e = φ e) (hz : ∀ e, e ≠ e₀ → z' e = z e) :
    (List.ofFn fun e => propagatorAlong F (φ' e) (z' e)).prod
      = fun p => (-1 : ℂ) ^ (H + T)
          • (List.ofFn fun e => propagatorAlong F (φ e) (z e)).prod p := by
  have hfac : (fun e => propagatorAlong F (φ' e) (z' e))
      = fun e => Form.ofFun (fun _ : E => if e = e₀ then (-1 : ℂ) ^ (H + T) else 1)
          * propagatorAlong F (φ e) (z e) := by
    funext e
    by_cases he : e = e₀
    · subst he
      rw [hφ₀, hz₀, propagatorAlong_negSpace]
      funext p
      simp [Form.ofFun, Algebra.smul_def]
    · rw [hφ e he, hz e he]
      funext p
      simp [Form.ofFun, he]
  rw [hfac, Form.prod_ofFn_ofFun_mul]
  funext p
  simp [Form.ofFun, Algebra.smul_def]

end Along

/-- A constant factor comes out of the integral over the positions. -/
theorem fibreIntegral_const_smul (c : ℂ) (ω : Form (GraphSpace n m H T) (GraphDir n m H T)) :
    fibreIntegral (fun p => c • ω p) = fun t => c • fibreIntegral ω t := by
  funext t
  simp only [fibreIntegral, map_smul]
  rw [Grassmann.integral_const_smul, smul_comm]

/-- The graph with the edge `e₀` reversed. -/
def Graph.reverse (G : Graph n m) (e₀ : Fin m) : Graph n m where
  src := Function.update G.src e₀ (G.tgt e₀)
  tgt := Function.update G.tgt e₀ (G.src e₀)
  src_ne_tgt e := by
    by_cases h : e = e₀
    · subst h
      simpa using (G.src_ne_tgt e).symm
    · simpa [h] using G.src_ne_tgt e

theorem Graph.reverse_edgeMap_self (G : Graph n m) (e₀ : Fin m) :
    (G.reverse e₀).edgeMap (H := H) (T := T) e₀ = negSpace.comp (G.edgeMap e₀) := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp [Graph.reverse]

theorem Graph.reverse_edgeMap_of_ne (G : Graph n m) {e e₀ : Fin m} (h : e ≠ e₀) :
    (G.reverse e₀).edgeMap (H := H) (T := T) e = G.edgeMap e := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp [Graph.reverse, h]

/-- **Statement U4(a) of `SPEC.md`, reversal of an edge, for test data.** Reversing the edge
`e₀` and changing the sign of its shift multiplies `w_Γ[a](z)` by `(-1)^(H+T)`. -/
theorem Graph.w_reverse (G : Graph n m) (e₀ : Fin m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (z : Fin m → Fin H → ℂ) :
    (G.reverse e₀).w a (Function.update z e₀ (-z e₀))
      = fun t => (-1 : ℂ) ^ (H + T) • G.w a z t := by
  have hprod := prod_propagatorAlong_negSpace (graphFrame n m H T)
    (fun e => G.edgeMap (H := H) (T := T) e) (fun e => (G.reverse e₀).edgeMap e) z
    (Function.update z e₀ (-z e₀)) e₀ (G.reverse_edgeMap_self e₀) (by simp)
    (fun e he => G.reverse_edgeMap_of_ne he) (fun e he => by simp [he])
  have hform : (G.reverse e₀).testForm a (Function.update z e₀ (-z e₀))
      = fun p => (-1 : ℂ) ^ (H + T) • G.testForm a z p := by
    funext p
    simp only [Graph.testForm, Pi.mul_apply, hprod, mul_smul_comm]
  rw [Graph.w, hform, fibreIntegral_const_smul]
  rfl

/-- **Statement U4(a) of `SPEC.md`, reversal of an edge, for plane-wave data.** Reversing the
edge `e₀` and changing the sign of its shift multiplies `ω_Γ(λ, z)` by `(-1)^(H+T)`. -/
theorem Graph.omega_reverse (G : Graph (n + 1) m) (T : ℕ) (e₀ : Fin m)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) :
    (G.reverse e₀).omega T lam (Function.update z e₀ (-z e₀))
      = fun t => (-1 : ℂ) ^ (H + T) • G.omega T lam z t := by
  have hprod := prod_propagatorAlong_negSpace (graphFrame n m H T)
    (fun e => G.anchoredEdgeMap (H := H) (T := T) e) (fun e => (G.reverse e₀).anchoredEdgeMap e)
    z (Function.update z e₀ (-z e₀)) e₀
    (by
      change ((G.reverse e₀).edgeMap e₀).comp (anchor n m H T) = _
      rw [G.reverse_edgeMap_self e₀]
      rfl)
    (by simp)
    (fun e he => by
      change ((G.reverse e₀).edgeMap e).comp (anchor n m H T) = _
      rw [G.reverse_edgeMap_of_ne he]
      rfl)
    (fun e he => by simp [he])
  have hform : (G.reverse e₀).anchoredForm (T := T) lam (Function.update z e₀ (-z e₀))
      = fun p => (-1 : ℂ) ^ (H + T) • G.anchoredForm lam z p := by
    funext p
    simp only [Graph.anchoredForm, Pi.mul_apply, hprod, mul_smul_comm]
  rw [Graph.omega, hform, fibreIntegral_const_smul]
  rfl

/-- The graph with the order of the edges permuted: the edge `e` of the new graph is the edge
`σ e` of the old one. -/
def Graph.permEdges (G : Graph n m) (σ : Equiv.Perm (Fin m)) : Graph n m where
  src := G.src ∘ σ
  tgt := G.tgt ∘ σ
  src_ne_tgt e := G.src_ne_tgt (σ e)

/-- The relabelling of the Schwinger times: `(x, t) ↦ (x, t ∘ σ⁻¹)`. -/
noncomputable def permTimes (σ : Equiv.Perm (Fin m)) :
    GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ)).prod
    ((ContinuousLinearMap.pi fun e : Fin m =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (σ.symm e)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ)))

theorem permTimes_apply (σ : Equiv.Perm (Fin m)) (p : GraphSpace n m H T) :
    permTimes σ p = (p.1, fun e => p.2 (σ.symm e)) := rfl

/-- The relabelling of the generators: `dt_e ↦ dt_(σ e)`, the differentials of the positions
are fixed. -/
def permDir (σ : Equiv.Perm (Fin m)) (j : GraphDir n m H T) : GraphDir n m H T :=
  match ofLex j with
  | Sum.inl q => Sum.inlₗ q
  | Sum.inr e => Sum.inrₗ (σ e)

theorem permTimes_frame (σ : Equiv.Perm (Fin m)) (j : GraphDir n m H T) :
    permTimes σ ((graphFrame n m H T).re j) = (graphFrame n m H T).re (permDir σ j)
      ∧ permTimes σ ((graphFrame n m H T).im j) = (graphFrame n m H T).im (permDir σ j) := by
  revert j
  refine Lex.rec ?_
  rintro (q | e)
  · exact ⟨rfl, rfl⟩
  · refine ⟨Prod.ext rfl (funext fun e' => ?_), rfl⟩
    simp [graphFrame, permTimes_apply, permDir, Pi.single_apply, Equiv.symm_apply_eq, Sum.inrₗ]

/-- The ordered product of the propagators along a permuted family of maps: the sign of the
permutation to the power `H + T`, times the product in the original order at the point with
relabelled Schwinger times, with the generators relabelled. -/
theorem prod_propagatorAlong_perm (φ : Fin m → GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : ∀ e q, (φ e q).2 = q.2 e) (z : Fin m → Fin H → ℂ) (σ : Equiv.Perm (Fin m))
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (List.ofFn fun e => propagatorAlong (graphFrame n m H T)
        ((φ (σ e)).comp (permTimes σ)) (z (σ e))).prod p
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel (permDir σ)
            ((List.ofFn fun e => propagatorAlong (graphFrame n m H T) (φ e) (z e)).prod
              (permTimes σ p)) := by
  have hpos : ∀ e, 0 < (φ e (permTimes σ p)).2 := fun e => by
    rw [hφ]
    exact hp _
  let b : Fin m → Grassmann (GraphDir n m H T) := fun e =>
    propagatorAlong (graphFrame n m H T) (φ e) (z e) (permTimes σ p)
  have hfac : (fun g : Form (GraphSpace n m H T) (GraphDir n m H T) => g p) ∘
        (fun e => propagatorAlong (graphFrame n m H T) ((φ (σ e)).comp (permTimes σ)) (z (σ e)))
      = fun e => Grassmann.relabel (permDir σ) (b (σ e)) := funext fun e =>
    propagatorAlong_comp _ _ (permTimes σ) (permDir σ) (fun j => (permTimes_frame σ j).1)
      (fun j => (permTimes_frame σ j).2) _ _ (hpos (σ e))
  have hcomm : ∀ e f, b e * b f = (-1 : ℂ) ^ (H + T) • (b f * b e) := fun e f =>
    propagatorAlong_mul_comm _ _ _ _ _ (hpos e) (hpos f)
  have hR : (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (φ e) (z e)).prod
      (permTimes σ p) = (List.ofFn b).prod := by
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  have h1 : (List.ofFn fun e => Grassmann.relabel (permDir σ) (b (σ e))).prod
      = Grassmann.relabel (permDir σ) ((List.ofFn (b ∘ σ)).prod) := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [Pi.list_prod_apply, List.map_ofFn, hfac, hR, h1, prod_ofFn_comp_perm (H + T) σ b hcomm,
    map_smul]

theorem Graph.permEdges_edgeMap (G : Graph n m) (σ : Equiv.Perm (Fin m)) (e : Fin m) :
    (G.permEdges σ).edgeMap (H := H) (T := T) e = (G.edgeMap (σ e)).comp (permTimes σ) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
  simp [Graph.permEdges, permTimes_apply]

theorem Graph.permEdges_anchoredEdgeMap (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (e : Fin m) :
    (G.permEdges σ).anchoredEdgeMap (H := H) (T := T) e
      = (G.anchoredEdgeMap (σ e)).comp (permTimes σ) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
  simp [Graph.anchoredEdgeMap, anchor, Graph.permEdges, permTimes_apply]

theorem timePart_relabel_permDir (σ : Equiv.Perm (Fin m)) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.relabel (permDir σ) a) = Grassmann.relabel σ (timePart a) := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.relabel (permDir σ))
      = (Grassmann.relabel (⇑σ)).comp timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.relabel, timePart, ExteriorAlgebra.map_apply_ι]
    rfl
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions commutes with the relabelling of
the differentials of the Schwinger times. -/
theorem fibreMap_relabel_permDir (σ : Equiv.Perm (Fin m)) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.relabel (permDir σ) a)
      = Grassmann.relabel σ (fibreMap n m H T a) := by
  have hl : (GraphDir.posList : List (GraphDir n m H T)).map (permDir σ)
      = GraphDir.posList := by
    conv_rhs => rw [← List.map_id (GraphDir.posList : List (GraphDir n m H T))]
    refine List.map_congr_left fun j hj => ?_
    simp only [GraphDir.posList, List.mem_flatMap, List.mem_append, List.mem_ofFn] at hj
    obtain ⟨v, -, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩ := hj <;> rfl
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_relabel, hl, timePart_relabel_permDir,
    map_smul]

/-- The relabelling of the differentials of the Schwinger times fixes a form in the
differentials of the positions. -/
theorem relabel_permDir_posEmbed (σ : Equiv.Perm (Fin m)) (c : Grassmann (PosDir n H T)) :
    Grassmann.relabel (permDir σ) (posEmbed (m := m) c) = posEmbed c := by
  have h : (Grassmann.relabel (permDir (n := n) (H := H) (T := T) σ)).comp (posEmbed (m := m))
      = posEmbed := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.relabel, posEmbed, ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    revert j
    refine Lex.rec ?_
    rintro (q | e) <;> rfl
  exact DFunLike.congr_fun h c

/-- Before the integration over the positions: the integrand of the graph with its edges
reordered by `σ`, at the times `t`, is `sign(σ)^(H+T)` times the integrand of the graph at the
times `t ∘ σ⁻¹`, with `dt_(σ e)` renamed `dt_e`. -/
theorem Graph.fibreMap_anchoredForm_permEdges (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x : Fin n → Space H T) :
    fibreMap n m H T ((G.permEdges σ).anchoredForm lam (z ∘ σ) (x, t))
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel σ
            (fibreMap n m H T (G.anchoredForm lam z (x, fun e => t (σ.symm e)))) := by
  have hprod := prod_propagatorAlong_perm (fun e => G.anchoredEdgeMap (H := H) (T := T) e)
    (fun e q => rfl) z σ (p := (x, t)) ht
  have hmaps : (fun e => propagatorAlong (graphFrame n m H T)
        ((G.permEdges σ).anchoredEdgeMap e) ((z ∘ σ) e))
      = fun e => propagatorAlong (graphFrame n m H T)
        ((G.anchoredEdgeMap (σ e)).comp (permTimes σ)) (z (σ e)) := by
    funext e
    rw [G.permEdges_anchoredEdgeMap σ e]
    rfl
  have hform : (G.permEdges σ).anchoredForm lam (z ∘ σ) (x, t)
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel (permDir σ) (G.anchoredForm lam z (permTimes σ (x, t))) := by
    simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun]
    rw [hmaps, hprod, mul_smul_comm, map_mul, AlgHom.commutes]
    rfl
  rw [hform, map_smul, fibreMap_relabel_permDir]
  rfl

/-- **Statement U4(a) of `SPEC.md`, permutation of the edges, for plane-wave data.** For a
connected graph, a permutation `σ` of the order of the edges multiplies `ω_Γ(λ, z)` by
`sign(σ)^(H+T)`: the form of the permuted graph at the times `t` is that factor times the form
of the graph at the times `t ∘ σ⁻¹`, with `dt_(σ e)` renamed `dt_e`. -/
theorem Graph.omega_permEdges (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (σ : Equiv.Perm (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permEdges σ).omega T lam (z ∘ σ) t
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel σ (G.omega T lam z fun e => t (σ.symm e)) := by
  have ht' : ∀ e, 0 < t (σ.symm e) := fun e => ht _
  have hpt := fun x : Fin n → Space H T => G.fibreMap_anchoredForm_permEdges σ lam z ht x
  have hint : ∀ K, Integrable (fun x : Fin n → Space H T => Grassmann.coeff K
      (fibreMap n m H T (G.anchoredForm lam z (x, fun e => t (σ.symm e))))) volume := fun K =>
    (FibreDominated.linear (G.anchoredForm_dominated hG lam z ht')
      (Grassmann.coeff K ∘ₗ fibreMap n m H T)).integrable
  have hlin := Grassmann.integral_linear volume (Grassmann.relabel (⇑σ)).toLinearMap
    (fun x : Fin n → Space H T =>
      fibreMap n m H T (G.anchoredForm lam z (x, fun e => t (σ.symm e)))) hint
  simp only [AlgHom.toLinearMap_apply] at hlin
  rw [Graph.omega, fibreIntegral_eq_fibre, Graph.omega, fibreIntegral_eq_fibre]
  change Grassmann.integral volume (fun x : Fin n → Space H T =>
      fibreMap n m H T ((G.permEdges σ).anchoredForm lam (z ∘ σ) (x, t))) = _
  simp only [hpt]
  rw [Grassmann.integral_const_smul, hlin]
  rfl

/-- **Statement U4(a) of `SPEC.md`, permutation of the edges, for test data.** For a connected
graph and a test form, a permutation `σ` of the order of the edges multiplies `w_Γ[a](z)` by
`sign(σ)^(H+T)`, with the Schwinger times and their differentials relabelled as in
`Graph.omega_permEdges`. -/
theorem Graph.w_permEdges (G : Graph n m) (hG : G.Connected) (σ : Equiv.Perm (Fin m))
    {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permEdges σ).w a (z ∘ σ) t
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel σ (G.w a z fun e => t (σ.symm e)) := by
  have ht' : ∀ e, 0 < t (σ.symm e) := fun e => ht _
  have hpt : ∀ x : Fin n → Space H T,
      fibreMap n m H T ((G.permEdges σ).testForm a (z ∘ σ) (x, t))
        = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
          • Grassmann.relabel σ
              (fibreMap n m H T (G.testForm a z (x, fun e => t (σ.symm e)))) := by
    intro x
    have hprod := prod_propagatorAlong_perm (fun e => G.edgeMap (H := H) (T := T) e)
      (fun e q => rfl) z σ (p := (x, t)) ht
    have hmaps : (fun e => propagatorAlong (graphFrame n m H T)
          ((G.permEdges σ).edgeMap e) ((z ∘ σ) e))
        = fun e => propagatorAlong (graphFrame n m H T)
          ((G.edgeMap (σ e)).comp (permTimes σ)) (z (σ e)) := by
      funext e
      rw [G.permEdges_edgeMap σ e]
      rfl
    have hform : (G.permEdges σ).testForm a (z ∘ σ) (x, t)
        = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
          • Grassmann.relabel (permDir σ) (G.testForm a z (permTimes σ (x, t))) := by
      simp only [Graph.testForm, Pi.mul_apply]
      rw [hmaps, hprod, mul_smul_comm, map_mul (Grassmann.relabel (permDir σ)),
        relabel_permDir_posEmbed]
      rfl
    rw [hform, map_smul, fibreMap_relabel_permDir]
    rfl
  have hint : ∀ K, Integrable (fun x : Fin n → Space H T => Grassmann.coeff K
      (fibreMap n m H T (G.testForm a z (x, fun e => t (σ.symm e))))) volume := fun K =>
    (FibreDominated.linear (G.testForm_dominated hG ha z ht')
      (Grassmann.coeff K ∘ₗ fibreMap n m H T)).integrable
  have hlin := Grassmann.integral_linear volume (Grassmann.relabel (⇑σ)).toLinearMap
    (fun x : Fin n → Space H T =>
      fibreMap n m H T (G.testForm a z (x, fun e => t (σ.symm e)))) hint
  simp only [AlgHom.toLinearMap_apply] at hlin
  rw [Graph.w, fibreIntegral_eq_fibre, Graph.w, fibreIntegral_eq_fibre]
  change Grassmann.integral volume (fun x : Fin n → Space H T =>
      fibreMap n m H T ((G.permEdges σ).testForm a (z ∘ σ) (x, t))) = _
  simp only [hpt]
  rw [Grassmann.integral_const_smul, hlin]
  rfl

end HTProof
