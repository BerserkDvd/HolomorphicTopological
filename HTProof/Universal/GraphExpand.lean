module

public import HTProof.Universal.GraphLocalize
public import HTProof.Analysis.ListExpand

/-!
# The graph integrand as a sum over the slots which carry a `dt`

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

A slot is an edge with a coordinate, holomorphic or topological. Its one-form (`dy^a` or `ds^b`
along the edge) has the vector `slotScale • posE + slotCoeff • dt_e`: a multiple of the
differential of the position along the edge, and a multiple of `dt_e` whose coefficient is
`-y^a / t_e` or `-s^b / (2 t_e)`.

* `Graph.apply_prod_slotVec`: a linear functional of the ordered product of all the one-forms
  is the sum, over the sets `D` of slots which contribute their `dt`, of the product of the
  coefficients times a constant `Graph.slotConst`.
* `Graph.slotConst_eq_zero_of_card`: for the functional "coefficient of `dt_K` after
  integration over the differentials of the positions", the constant vanishes unless each edge
  of `K` has exactly one slot in `D` and the other edges none.
* `Graph.slotConst_eq_zero_of_subspace`: the constant vanishes if more slots outside `D` have
  their position differentials in a subspace than its dimension.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T : ℕ}

/-- A slot: an edge and a coordinate, holomorphic or topological. -/
abbrev Slot (m H T : ℕ) : Type := Fin m × (Fin H ⊕ Fin T)

/-- The coordinates in their order: the holomorphic ones, then the topological ones. -/
def compList (H T : ℕ) : List (Fin H ⊕ Fin T) :=
  (List.finRange H).map Sum.inl ++ (List.finRange T).map Sum.inr

theorem compList_nodup : (compList H T).Nodup := by
  refine List.Nodup.append ((List.nodup_finRange H).map Sum.inl_injective)
    ((List.nodup_finRange T).map Sum.inr_injective) ?_
  intro c h1 h2
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h1
  obtain ⟨b, -, hb⟩ := List.mem_map.mp h2
  cases hb

theorem mem_compList (c : Fin H ⊕ Fin T) : c ∈ compList H T := by
  cases c <;> simp [compList]

/-- The slots in the order of the one-forms of the graph integrand: edge by edge, and for each
edge the `dy^a` and then the `ds^b`. -/
def slotList (m H T : ℕ) : List (Slot m H T) :=
  (List.finRange m).flatMap fun e => (compList H T).map (Prod.mk e)

theorem slotList_nodup : (slotList m H T).Nodup :=
  (List.nodup_finRange m).product compList_nodup

theorem mem_slotList (i : Slot m H T) : i ∈ slotList m H T :=
  List.mem_flatMap.mpr ⟨i.1, List.mem_finRange _, List.mem_map.mpr ⟨i.2, mem_compList _, rfl⟩⟩

theorem slotList_toFinset : (slotList m H T).toFinset = Finset.univ := by
  ext i
  simp [mem_slotList]

/-- The vector of the differential of the position along the edge `e`, in the coordinate
`c`. -/
noncomputable def Graph.posE (G : Graph (n + 1) m) (e : Fin m) (c : Fin H ⊕ Fin T) :
    GraphDir n m H T → ℂ :=
  ∑ v, (G.incidence e v : ℂ) • posVec v (toLex c)

/-- The factor of the differential of the position in the one-form of a slot: `1 / t` for
`dy`, `1 / √t` for `ds`. -/
noncomputable def slotScale (i : Slot m H T) (t : Fin m → ℝ) : ℂ :=
  match i.2 with
  | Sum.inl _ => ((t i.1 : ℝ) : ℂ)⁻¹
  | Sum.inr _ => (((Real.sqrt (t i.1))⁻¹ : ℝ) : ℂ)

/-- The coefficient of `dt` in the one-form of a slot: `-y / t` for `dy`, `-s / (2 t)` for
`ds`. -/
noncomputable def Graph.slotCoeff (G : Graph (n + 1) m) (i : Slot m H T)
    (p : GraphSpace n m H T) : ℂ :=
  match i.2 with
  | Sum.inl a => -(yCoord a (G.anchoredEdgeMap i.1 p)) / ((p.2 i.1 : ℝ) : ℂ)
  | Sum.inr b => -(sCoord b (G.anchoredEdgeMap i.1 p)) / (2 * ((p.2 i.1 : ℝ) : ℂ))

/-- The vector of the one-form of a slot. -/
noncomputable def Graph.slotVec (G : Graph (n + 1) m) (i : Slot m H T)
    (p : GraphSpace n m H T) : GraphDir n m H T → ℂ :=
  slotScale i p.2 • G.posE i.1 i.2 + G.slotCoeff i p • timeVec i.1

theorem Graph.cxbar_comp_anchoredEdgeMap (G : Graph (n + 1) m) (e : Fin m) (a : Fin H) :
    (cxbar a).comp (G.anchoredEdgeMap (H := H) (T := T) e)
      = ∑ v, (G.incidence e v : ℂ) • barCoord v a := by
  refine ContinuousLinearMap.ext fun p => ?_
  have h : (G.anchoredEdgeMap e p).1.1 a = ∑ w, (G.incidence e w : ℂ) * (p.1 w).1 a :=
    G.anchoredEdgeMap_hol_eq_sum e a p.1 p.2
  simp only [ContinuousLinearMap.comp_apply, cxbar_apply, h, map_sum, map_mul,
    Complex.conj_ofReal, sum_apply, smul_apply,
    barCoord_apply, smul_eq_mul]

theorem Graph.cr_comp_anchoredEdgeMap (G : Graph (n + 1) m) (e : Fin m) (b : Fin T) :
    (cr b).comp (G.anchoredEdgeMap (H := H) (T := T) e)
      = ∑ v, (G.incidence e v : ℂ) • realCoord v b := by
  refine ContinuousLinearMap.ext fun p => ?_
  have h : (G.anchoredEdgeMap e p).1.2 b = ∑ w, G.incidence e w * (p.1 w).2 b := by
    rw [G.anchoredEdgeMap_fst, G.anchoredDiff_eq_sum]
    simp [Prod.snd_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.comp_apply, cr_apply, h, Complex.ofReal_sum,
    Complex.ofReal_mul, sum_apply, smul_apply,
    realCoord_apply, smul_eq_mul]

theorem Graph.ct_comp_anchoredEdgeMap (G : Graph (n + 1) m) (e : Fin m) :
    (ct : SpaceTime H T →L[ℝ] ℂ).comp (G.anchoredEdgeMap e) = timeCoord e :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The vector of the differential of `y^a` along an edge is the vector of its slot. -/
theorem Graph.symVec_yD_anchored (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (p : GraphSpace n m H T) :
    (graphFrame n m H T).symVec ((yD a (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e))
      = G.slotVec (e, Sum.inl a) p := by
  rw [yD, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, Frame.symVec_add,
    Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul, G.ct_comp_anchoredEdgeMap,
    G.cxbar_comp_anchoredEdgeMap, Frame.symVec_sum, symVec_timeCoord]
  simp only [Frame.symVec_smul, symVec_barCoord]
  rw [Graph.slotVec, add_comm, smul_smul]
  congr 1
  congr 1
  simp only [Graph.slotCoeff, yCoord]
  change (starRingEnd ℂ) ((G.anchoredEdgeMap e p).1.1 a) * -(((p.2 e : ℝ) : ℂ) ^ 2)⁻¹
    = -((starRingEnd ℂ) ((G.anchoredEdgeMap e p).1.1 a) / ((p.2 e : ℝ) : ℂ))
      / ((p.2 e : ℝ) : ℂ)
  ring

/-- The vector of the differential of `s^b` along an edge is the vector of its slot, where the
Schwinger time is positive. -/
theorem Graph.symVec_sD_anchored (G : Graph (n + 1) m) (e : Fin m) (b : Fin T)
    {p : GraphSpace n m H T} (hp : 0 < p.2 e) :
    (graphFrame n m H T).symVec ((sD b (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e))
      = G.slotVec (e, Sum.inr b) p := by
  rw [sD, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, Frame.symVec_add,
    Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul, G.ct_comp_anchoredEdgeMap,
    G.cr_comp_anchoredEdgeMap, Frame.symVec_sum, symVec_timeCoord]
  simp only [Frame.symVec_smul, symVec_realCoord]
  rw [Graph.slotVec, add_comm, smul_smul]
  congr 1
  congr 1
  have hs : Real.sqrt (p.2 e) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt (p.2 e) ^ 2 = p.2 e := Real.sq_sqrt hp.le
  have hreal : (G.anchoredEdgeMap e p).1.2 b
        * (-(1 / (2 * Real.sqrt (p.2 e))) / Real.sqrt (p.2 e) ^ 2)
      = -((G.anchoredEdgeMap e p).1.2 b / Real.sqrt (p.2 e)) / (2 * p.2 e) := by
    rw [hsq]
    field_simp
  simp only [Graph.slotCoeff, sCoord]
  change (((G.anchoredEdgeMap e p).1.2 b : ℝ) : ℂ)
      * (((-(1 / (2 * Real.sqrt (p.2 e))) / Real.sqrt (p.2 e) ^ 2 : ℝ)) : ℂ)
    = -(((G.anchoredEdgeMap e p).1.2 b / Real.sqrt (p.2 e) : ℝ) : ℂ)
      / (2 * ((p.2 e : ℝ) : ℂ))
  rw [← Complex.ofReal_mul, hreal]
  push_cast
  ring

/-- The vectors of all the one-forms of the graph integrand, slot by slot. -/
theorem Graph.vecs_eq_map_slotVec (G : Graph (n + 1) m) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    ((List.finRange m).flatMap fun e =>
        vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) p)
      = (slotList m H T).map fun i => G.slotVec i p := by
  rw [slotList, List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  simp only [vecsAlong, compList, List.map_append, List.map_map, List.ofFn_eq_map]
  congr 1
  · exact List.map_congr_left fun a _ => G.symVec_yD_anchored e a p
  · exact List.map_congr_left fun b _ => G.symVec_sD_anchored e b (hp e)

/-- The constant of a set `D` of slots: the functional on the ordered product of the vectors
`dt_e` for the slots of `D` and of the position differentials for the other slots. -/
noncomputable def Graph.slotConst (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (D : Finset (Slot m H T)) : ℂ :=
  l (((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ
    (if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2)).prod)

/-- **The expansion over the slots which carry a `dt`.** A linear functional of the ordered
product of the vectors of all the slots is the sum over the sets `D` of slots of the product of
the coefficients of `dt` on `D` and of the factors of the position differentials off `D`, times
the constant of `D`. -/
theorem Graph.apply_prod_slotVec (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (p : GraphSpace n m H T) :
    l (((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (G.slotVec i p)).prod)
      = ∑ D : Finset (Slot m H T),
          (∏ i, if i ∈ D then G.slotCoeff i p else slotScale i p.2) * G.slotConst l D := by
  classical
  have hι : ∀ i : Slot m H T, ExteriorAlgebra.ι ℂ (G.slotVec i p)
      = slotScale i p.2 • ExteriorAlgebra.ι ℂ (G.posE i.1 i.2)
        + G.slotCoeff i p • ExteriorAlgebra.ι ℂ (timeVec i.1 : GraphDir n m H T → ℂ) :=
    fun i => by rw [Graph.slotVec, map_add, map_smul, map_smul]
  simp only [hι]
  rw [prod_map_add_eq_sum (slotList m H T) slotList_nodup, slotList_toFinset,
    Finset.powerset_univ, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have hterm : ((slotList m H T).map fun i =>
        if i ∈ D then G.slotCoeff i p
            • ExteriorAlgebra.ι ℂ (timeVec i.1 : GraphDir n m H T → ℂ)
          else slotScale i p.2 • ExteriorAlgebra.ι ℂ (G.posE i.1 i.2))
      = (slotList m H T).map fun i => (if i ∈ D then G.slotCoeff i p else slotScale i p.2)
          • ExteriorAlgebra.ι ℂ
            (if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2) := by
    refine List.map_congr_left fun i _ => ?_
    split_ifs <;> rfl
  rw [hterm, prod_map_smul, map_smul, smul_eq_mul, Graph.slotConst,
    ← List.prod_toFinset _ slotList_nodup, slotList_toFinset]

theorem Graph.posE_time (G : Graph (n + 1) m) (e e' : Fin m) (c : Fin H ⊕ Fin T) :
    G.posE e c (GraphDir.time e' : GraphDir n m H T) = 0 := by
  simp [Graph.posE, posVec, GraphDir.pos, GraphDir.time, Sum.inlₗ, Sum.inrₗ, Finset.sum_apply]

/-- The part in the differentials of the Schwinger times after a scaling of the generators. -/
theorem timePart_scale_gen (κ : GraphDir n m H T → ℂ) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.scale κ a)
      = Grassmann.scale (fun e : Fin m => κ (GraphDir.time e)) (timePart a) := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.scale κ)
      = (Grassmann.scale fun e : Fin m => κ (GraphDir.time e)).comp timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.scale_ι, timePart, ExteriorAlgebra.map_apply_ι]
    rfl
  exact DFunLike.congr_fun h a

/-- **Each edge of `K` gives exactly one `dt`.** The constant of `D`, for the coefficient of
`dt_K` after integration over the differentials of the positions, vanishes unless the number
of slots of `D` on each edge `e` is one if `e ∈ K` and zero otherwise. -/
theorem Graph.slotConst_eq_zero_of_card (G : Graph (n + 1) m) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) (e : Fin m)
    (h : (D.filter fun i => i.1 = e).card ≠ if e ∈ K then 1 else 0) :
    G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D = 0 := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : GraphDir n m H T → ℂ,
      κ = fun j => if j = GraphDir.time e then 2 else 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Slot m H T → (GraphDir n m H T → ℂ), u = fun i =>
      if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Grassmann (GraphDir n m H T),
      η = ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (u i)).prod := ⟨_, rfl⟩
  have hconst : G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D
      = (Grassmann.coeff K ∘ₗ fibreMap n m H T) η := by
    rw [Graph.slotConst, hη, hu]
  -- the scaling multiplies the product by `2 ^ N`
  have htime : ∀ e' : Fin m, (GraphDir.time e' : GraphDir n m H T) = GraphDir.time e ↔ e' = e :=
    fun e' => by simp [GraphDir.time, Sum.inrₗ]
  have hκu : ∀ i : Slot m H T, κ * u i = (if i ∈ D ∧ i.1 = e then (2 : ℂ) else 1) • u i := by
    intro i
    funext j
    rw [hκ, hu]
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ D
    · simp only [hi, ↓reduceIte, true_and, timeVec, Pi.single_apply]
      by_cases hj : j = GraphDir.time i.1
      · subst hj
        simp only [htime, ↓reduceIte]
      · simp [hj]
    · simp only [hi, ↓reduceIte, false_and, one_mul]
      by_cases hj : j = GraphDir.time e
      · rw [hj, G.posE_time]
        simp
      · simp [hj]
  have hscale : Grassmann.scale κ η
      = (2 : ℂ) ^ (D.filter fun i => i.1 = e).card • η := by
    have h1 : η = (((slotList m H T).map u).map (ExteriorAlgebra.ι ℂ)).prod := by
      rw [hη, List.map_map]
      rfl
    have h3 : Grassmann.scale κ η = ((slotList m H T).map fun i =>
        (if i ∈ D ∧ i.1 = e then (2 : ℂ) else 1) • ExteriorAlgebra.ι ℂ (u i)).prod := by
      rw [h1, Grassmann.scale_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, hκu, map_smul]
    have hfilt : (Finset.univ.filter fun i : Slot m H T => i ∈ D ∧ i.1 = e)
        = D.filter fun i => i.1 = e := by
      ext i
      simp
    rw [h3, prod_map_smul, ← hη, ← List.prod_toFinset _ slotList_nodup, slotList_toFinset,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt]
  -- the functional multiplies the scaled element by `2` or `1`
  have hpos : ((GraphDir.posList : List (GraphDir n m H T)).map κ).prod = 1 := by
    rw [list_prod_map_eq_pow κ 1 GraphDir.posList, one_pow]
    intro j hj
    rw [hκ]
    have hne : j ≠ GraphDir.time e := fun h => time_notMem_posList e (h ▸ hj)
    simp [hne]
  have hfun : (Grassmann.coeff K ∘ₗ fibreMap n m H T) (Grassmann.scale κ η)
      = (if e ∈ K then (2 : ℂ) else 1) * (Grassmann.coeff K ∘ₗ fibreMap n m H T) η := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, fibreMap_apply, fibreMap_apply,
      Grassmann.berezin_scale, hpos, one_smul, timePart_scale_gen, map_smul, map_smul,
      Grassmann.coeff_scale, smul_eq_mul, smul_eq_mul]
    have hprod : ∏ e' ∈ K, κ (GraphDir.time e') = if e ∈ K then (2 : ℂ) else 1 := by
      rw [hκ]
      simp only [htime]
      rw [Finset.prod_ite_eq']
    rw [hprod]
    ring
  rw [hscale, map_smul, smul_eq_mul] at hfun
  rw [hconst]
  by_contra hne
  have hpow : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card = if e ∈ K then (2 : ℂ) else 1 :=
    mul_right_cancel₀ hne hfun
  apply h
  by_cases heK : e ∈ K
  · simp only [heK, ↓reduceIte] at hpow ⊢
    have h2 : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card = (2 : ℂ) ^ 1 := by
      rw [hpow, pow_one]
    have h3 : (2 : ℕ) ^ (D.filter fun i => i.1 = e).card = 2 ^ 1 := by exact_mod_cast h2
    exact Nat.pow_right_injective (le_refl 2) h3
  · simp only [heK, ↓reduceIte] at hpow ⊢
    have h2 : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card = (2 : ℂ) ^ 0 := by
      rw [hpow, pow_zero]
    have h3 : (2 : ℕ) ^ (D.filter fun i => i.1 = e).card = 2 ^ 0 := by exact_mod_cast h2
    exact Nat.pow_right_injective (le_refl 2) h3

/-- **Too many position differentials in a subspace.** The constant of `D` vanishes if the
position differentials of the slots of a set `Q` lie in a subspace whose dimension is less than
the number of slots of `Q` outside `D`. -/
theorem Graph.slotConst_eq_zero_of_subspace (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (D : Finset (Slot m H T))
    (W : Submodule ℂ (GraphDir n m H T → ℂ)) (Q : Finset (Slot m H T))
    (hQ : ∀ i ∈ Q, G.posE i.1 i.2 ∈ W) (hdim : Module.finrank ℂ W < (Q \ D).card) :
    G.slotConst l D = 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : Slot m H T → (GraphDir n m H T → ℂ), u = fun i =>
      if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2 := ⟨_, rfl⟩
  have hsub : (((slotList m H T).filter fun i => i ∈ Q \ D).map u).Sublist
      ((slotList m H T).map u) := List.filter_sublist.map u
  have hlen : (((slotList m H T).filter fun i => i ∈ Q \ D).map u).length = (Q \ D).card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup (slotList_nodup.filter _)]
    congr 1
    ext i
    simp [mem_slotList]
  have hW : ∀ v ∈ ((slotList m H T).filter fun i => i ∈ Q \ D).map u, v ∈ W := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hi' : i ∈ Q \ D := by simpa using (List.mem_filter.mp hi).2
    have hiQ := (Finset.mem_sdiff.mp hi').1
    have hiD := (Finset.mem_sdiff.mp hi').2
    rw [hu]
    simp only [hiD, ↓reduceIte]
    exact hQ i hiQ
  have hzero := Grassmann.prod_map_ι_eq_zero_of_sublist hsub W hW (by rw [hlen]; exact hdim)
  have hmap : ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (u i))
      = ((slotList m H T).map u).map (ExteriorAlgebra.ι ℂ) := by
    rw [List.map_map]
    rfl
  have hconst : G.slotConst l D
      = l (((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (u i)).prod) := by
    rw [Graph.slotConst, hu]
  rw [hconst, hmap, hzero, map_zero]

end HTProof
