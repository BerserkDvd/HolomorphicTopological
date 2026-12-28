module

public import HTProof.Universal.GraphSplitMoment
public import HTProof.Analysis.GrassmannExt

/-!
# The Berezin integral of a split graph

Layer U of `SPEC.md`, section 3.3; a step towards statement U7. No field appears here.

For a splitting of a graph, the differentials of the positions and of the Schwinger times of
the induced graph and of the quotient graph are differentials of the graph
(`Graph.Split.dirIn`, `Graph.Split.dirOut`).

* `coeff_fibreMap_scale`: the functional "coefficient of `dt_K` after integration over the
  differentials of the positions" is homogeneous under the scalings of the generators.
* `Graph.Split.koszul`: the Koszul sign of a splitting and a set `K` of edges: integrate the
  differentials of the positions of the graph, in their order, out of the ordered product
  (inner positions)(inner `dt` of `K`)(outer positions)(outer `dt` of `K`), and take the
  coefficient of `dt_K`.
* `Graph.Split.coeff_fibreMap_ext_mul_ext`: the functional of the graph on a product of an
  element of the induced graph and one of the quotient graph is the Koszul sign times the
  product of their functionals.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m M s r a b H T : ℕ}

namespace GraphDir

theorem pos_inj {v v' : Fin n} {i i' : Fin H ⊕ₗ Fin T} :
    (pos v i : GraphDir n m H T) = pos v' i' ↔ v = v' ∧ i = i' := by
  simp [pos, Sum.inlₗ]

theorem time_inj {e e' : Fin m} : (time e : GraphDir n m H T) = time e' ↔ e = e' := by
  simp [time, Sum.inrₗ]

theorem pos_ne_time (v : Fin n) (i : Fin H ⊕ₗ Fin T) (e : Fin m) :
    (pos v i : GraphDir n m H T) ≠ time e := by
  simp [pos, time, Sum.inlₗ, Sum.inrₗ]

/-- A generator is the differential of a position or of a Schwinger time. -/
theorem cases (j : GraphDir n m H T) : (∃ v i, j = pos v i) ∨ ∃ e, j = time e := by
  rcases h : ofLex j with q | e
  · exact Or.inl ⟨(ofLex q).1, (ofLex q).2, (toLex_ofLex j).symm.trans (congrArg toLex h)⟩
  · exact Or.inr ⟨e, (toLex_ofLex j).symm.trans (congrArg toLex h)⟩

theorem pos_mem_posList (v : Fin n) (i : Fin H ⊕ₗ Fin T) :
    (pos v i : GraphDir n m H T) ∈ posList := by
  simp only [posList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
    List.mem_ofFn]
  refine ⟨v, ?_⟩
  rcases h : ofLex i with a | b
  · exact Or.inl ⟨a, congrArg (pos v) ((congrArg toLex h).symm.trans (toLex_ofLex i))⟩
  · exact Or.inr ⟨b, congrArg (pos v) ((congrArg toLex h).symm.trans (toLex_ofLex i))⟩

/-- The generators which the functional "coefficient of `dt_K` after integration over the
differentials of the positions" sees: the differentials of the positions and the `dt_e` with
`e ∈ K`. -/
def fibreSet (K : Finset (Fin m)) : Finset (GraphDir n m H T) :=
  (posList : List (GraphDir n m H T)).toFinset ∪ K.image time

theorem pos_mem_fibreSet (K : Finset (Fin m)) (v : Fin n) (i : Fin H ⊕ₗ Fin T) :
    (pos v i : GraphDir n m H T) ∈ fibreSet K :=
  Finset.mem_union_left _ (List.mem_toFinset.mpr (pos_mem_posList v i))

theorem time_mem_fibreSet (K : Finset (Fin m)) (e : Fin m) :
    (time e : GraphDir n m H T) ∈ fibreSet K ↔ e ∈ K := by
  simp only [fibreSet, Finset.mem_union, List.mem_toFinset, Finset.mem_image, time_inj,
    exists_eq_right]
  exact or_iff_right (time_notMem_posList e)

end GraphDir

/-- **The functional of the graph is homogeneous under the scalings of the generators.** -/
theorem coeff_fibreMap_scale (K : Finset (Fin m)) (κ : GraphDir n m H T → ℂ)
    (η : Grassmann (GraphDir n m H T)) :
    (Grassmann.coeff K ∘ₗ fibreMap n m H T) (Grassmann.scale κ η)
      = (∏ j ∈ GraphDir.fibreSet K, κ j) * (Grassmann.coeff K ∘ₗ fibreMap n m H T) η := by
  have hdisj : Disjoint (GraphDir.posList : List (GraphDir n m H T)).toFinset
      (K.image GraphDir.time) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hj'
    exact time_notMem_posList e (List.mem_toFinset.mp hj)
  rw [GraphDir.fibreSet, Finset.prod_union hdisj, List.prod_toFinset _ posList_nodup,
    Finset.prod_image fun x _ y _ h => GraphDir.time_inj.mp h]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, fibreMap_apply, fibreMap_apply,
    Grassmann.berezin_scale]
  simp only [map_smul, timePart_scale_gen, Grassmann.coeff_scale, smul_eq_mul]
  ring

/-- The reference element of a set `K` of edges: the ordered product of the differentials of
the positions times the monomial of the `dt_e` with `e ∈ K`. -/
noncomputable def refElt (n : ℕ) {m : ℕ} (H T : ℕ) (K : Finset (Fin m)) :
    Grassmann (GraphDir n m H T) :=
  ((GraphDir.posList : List (GraphDir n m H T)).map Grassmann.θ).prod
    * Grassmann.ext GraphDir.time (Grassmann.monomial K)

namespace Grassmann

variable {J J₁ : Type*}

/-- Contraction with a generator outside the image kills an extended element. -/
theorem contract_ext_of_notMem (f : J₁ → J) {i : J} (hi : ∀ j, f j ≠ i) (x : Grassmann J₁) :
    contract i (ext f x) = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact CliffordAlgebra.contractLeft_algebraMap _ _ c
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul x v hx =>
    have e1 : ext f (ExteriorAlgebra.ι ℂ v * x)
        = ExteriorAlgebra.ι ℂ (extLin f v) * ext f x := by
      rw [map_mul (ext f), ext_ι]
    change contract i (ext f (ExteriorAlgebra.ι ℂ v * x)) = 0
    rw [e1, contract_ι_mul, hx, extLin_apply_of_notMem f v hi, zero_smul, mul_zero, sub_zero]

end Grassmann

theorem timePart_ext_time (x : Grassmann (Fin m)) :
    timePart (Grassmann.ext (GraphDir.time : Fin m → GraphDir n m H T) x) = x := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.ext GraphDir.time)
      = AlgHom.id ℂ (Grassmann (Fin m)) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.ext_ι, timePart, ExteriorAlgebra.map_apply_ι, AlgHom.id_apply]
    congr 1
    funext e
    exact Grassmann.extLin_apply (fun x y h => GraphDir.time_inj.mp h) v e
  exact DFunLike.congr_fun h x

/-- The functional of the graph on the reference element is the normalization of the
integral. -/
theorem coeff_fibreMap_refElt (K : Finset (Fin m)) :
    (Grassmann.coeff K ∘ₗ fibreMap n m H T) (refElt n H T K)
      = ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hber : Grassmann.berezin (GraphDir.posList : List (GraphDir n m H T)) (refElt n H T K)
      = Grassmann.ext GraphDir.time (Grassmann.monomial K) := by
    refine Grassmann.berezin_prod_θ_mul _ posList_nodup _ fun i hi => ?_
    exact Grassmann.contract_ext_of_notMem _ (fun e he => time_notMem_posList e (he ▸ hi)) _
  rw [LinearMap.comp_apply, fibreMap_apply, hber, timePart_ext_time, map_smul, smul_eq_mul]
  simp [Grassmann.coeff]

/-- The slots of the edges which satisfy a condition, in their order. -/
theorem filter_slotList (p : Fin m → Bool) :
    ((slotList m H T).filter fun i => p i.1)
      = ((List.finRange m).filter p).flatMap fun e => (compList H T).map (Prod.mk e) := by
  rw [slotList, List.filter_flatMap]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, ih]
    by_cases he : p e = true
    · rw [List.filter_cons_of_pos he, List.flatMap_cons]
      congr 1
      refine List.filter_eq_self.mpr fun i hi => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
      exact he
    · rw [List.filter_cons_of_neg he]
      have h0 : ((compList H T).map (Prod.mk e)).filter (fun i : Slot m H T => p i.1) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
          exact he
      rw [h0, List.nil_append]

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

/-- A differential of the induced graph as a differential of the graph. -/
def dirIn (j : GraphDir s a H T) : GraphDir n M H T :=
  match ofLex j with
  | Sum.inl q => GraphDir.pos (S.vin (ofLex q).1) (ofLex q).2
  | Sum.inr e => GraphDir.time (S.ein e)

/-- A differential of the quotient graph as a differential of the graph. -/
def dirOut (j : GraphDir r b H T) : GraphDir n M H T :=
  match ofLex j with
  | Sum.inl q => GraphDir.pos (S.vout (ofLex q).1) (ofLex q).2
  | Sum.inr e => GraphDir.time (S.eout e)

theorem dirIn_pos (v : Fin s) (i : Fin H ⊕ₗ Fin T) :
    S.dirIn (GraphDir.pos v i : GraphDir s a H T) = GraphDir.pos (S.vin v) i := rfl

theorem dirIn_time (e : Fin a) :
    S.dirIn (GraphDir.time e : GraphDir s a H T) = GraphDir.time (S.ein e) := rfl

theorem dirOut_pos (v : Fin r) (i : Fin H ⊕ₗ Fin T) :
    S.dirOut (GraphDir.pos v i : GraphDir r b H T) = GraphDir.pos (S.vout v) i := rfl

theorem dirOut_time (e : Fin b) :
    S.dirOut (GraphDir.time e : GraphDir r b H T) = GraphDir.time (S.eout e) := rfl

theorem vin_injective : Function.Injective S.vin :=
  S.vert.symm.injective.comp Sum.inl_injective

theorem vout_injective : Function.Injective S.vout :=
  S.vert.symm.injective.comp Sum.inr_injective

theorem ein_injective : Function.Injective S.ein :=
  S.edge.symm.injective.comp Sum.inl_injective

theorem eout_injective : Function.Injective S.eout :=
  S.edge.symm.injective.comp Sum.inr_injective

theorem vin_ne_vout (i : Fin s) (j : Fin r) : S.vin i ≠ S.vout j := fun h =>
  Sum.inl_ne_inr (S.vert.symm.injective h)

theorem ein_ne_eout (i : Fin a) (j : Fin b) : S.ein i ≠ S.eout j := fun h =>
  Sum.inl_ne_inr (S.edge.symm.injective h)

theorem dirIn_injective : Function.Injective (S.dirIn (H := H) (T := T)) := by
  intro j j' h
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases GraphDir.cases j' with ⟨v', i', rfl⟩ | ⟨e', rfl⟩
  · rw [dirIn_pos, dirIn_pos, GraphDir.pos_inj] at h
    rw [S.vin_injective h.1, h.2]
  · rw [dirIn_pos, dirIn_time] at h
    exact absurd h (GraphDir.pos_ne_time _ _ _)
  · rw [dirIn_pos, dirIn_time] at h
    exact absurd h.symm (GraphDir.pos_ne_time _ _ _)
  · rw [dirIn_time, dirIn_time, GraphDir.time_inj] at h
    rw [S.ein_injective h]

theorem dirOut_injective : Function.Injective (S.dirOut (H := H) (T := T)) := by
  intro j j' h
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases GraphDir.cases j' with ⟨v', i', rfl⟩ | ⟨e', rfl⟩
  · rw [dirOut_pos, dirOut_pos, GraphDir.pos_inj] at h
    rw [S.vout_injective h.1, h.2]
  · rw [dirOut_pos, dirOut_time] at h
    exact absurd h (GraphDir.pos_ne_time _ _ _)
  · rw [dirOut_pos, dirOut_time] at h
    exact absurd h.symm (GraphDir.pos_ne_time _ _ _)
  · rw [dirOut_time, dirOut_time, GraphDir.time_inj] at h
    rw [S.eout_injective h]

theorem dirIn_ne_dirOut (j : GraphDir s a H T) (j' : GraphDir r b H T) :
    S.dirIn j ≠ S.dirOut j' := by
  intro h
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases GraphDir.cases j' with ⟨v', i', rfl⟩ | ⟨e', rfl⟩
  · rw [dirIn_pos, dirOut_pos, GraphDir.pos_inj] at h
    exact S.vin_ne_vout v v' h.1
  · rw [dirIn_pos, dirOut_time] at h
    exact GraphDir.pos_ne_time _ _ _ h
  · rw [dirIn_time, dirOut_pos] at h
    exact GraphDir.pos_ne_time _ _ _ h.symm
  · rw [dirIn_time, dirOut_time, GraphDir.time_inj] at h
    exact S.ein_ne_eout e e' h

/-- The inner edges of a set of edges. -/
def inK (K : Finset (Fin M)) : Finset (Fin a) := Finset.univ.filter fun i => S.ein i ∈ K

/-- The outer edges of a set of edges. -/
def outK (K : Finset (Fin M)) : Finset (Fin b) := Finset.univ.filter fun j => S.eout j ∈ K

theorem mem_fibreSet_inK (K : Finset (Fin M)) (j : GraphDir s a H T) :
    j ∈ GraphDir.fibreSet (S.inK K) ↔ S.dirIn j ∈ GraphDir.fibreSet K := by
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩
  · rw [dirIn_pos]
    exact iff_of_true (GraphDir.pos_mem_fibreSet _ v i) (GraphDir.pos_mem_fibreSet _ _ i)
  · rw [dirIn_time, GraphDir.time_mem_fibreSet, GraphDir.time_mem_fibreSet, inK,
      Finset.mem_filter]
    simp

theorem mem_fibreSet_outK (K : Finset (Fin M)) (j : GraphDir r b H T) :
    j ∈ GraphDir.fibreSet (S.outK K) ↔ S.dirOut j ∈ GraphDir.fibreSet K := by
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩
  · rw [dirOut_pos]
    exact iff_of_true (GraphDir.pos_mem_fibreSet _ v i) (GraphDir.pos_mem_fibreSet _ _ i)
  · rw [dirOut_time, GraphDir.time_mem_fibreSet, GraphDir.time_mem_fibreSet, outK,
      Finset.mem_filter]
    simp

/-- **The Koszul sign of a splitting and a set of edges.** Integrate the differentials of the
positions of the graph, in their order, out of the ordered product of the inner positions, the
inner `dt` of `K`, the outer positions and the outer `dt` of `K`; then take the coefficient of
`dt_K`. -/
noncomputable def koszul (H T : ℕ) (K : Finset (Fin M)) : ℂ :=
  Grassmann.coeff K (timePart (Grassmann.berezin
    (GraphDir.posList : List (GraphDir n M H T))
    (Grassmann.ext S.dirIn (refElt s H T (S.inK K))
      * Grassmann.ext S.dirOut (refElt r H T (S.outK K)))))

/-- **The functional of the graph on a product.** The coefficient of `dt_K` after integration
over the differentials of the positions, on a product of an element in the differentials of
the induced graph and one in those of the quotient graph, is the Koszul sign times the product
of the functionals of the two graphs. -/
theorem coeff_fibreMap_ext_mul_ext (K : Finset (Fin M)) (x : Grassmann (GraphDir s a H T))
    (y : Grassmann (GraphDir r b H T)) :
    (Grassmann.coeff K ∘ₗ fibreMap n M H T)
        (Grassmann.ext S.dirIn x * Grassmann.ext S.dirOut y)
      = S.koszul H T K * ((Grassmann.coeff (S.inK K) ∘ₗ fibreMap s a H T) x
        * (Grassmann.coeff (S.outK K) ∘ₗ fibreMap r b H T) y) := by
  have key := Grassmann.apply_ext_mul_ext (S.dirIn_injective (H := H) (T := T))
    (S.dirOut_injective (H := H) (T := T)) S.dirIn_ne_dirOut
    (Grassmann.coeff K ∘ₗ fibreMap n M H T) (GraphDir.fibreSet K)
    (fun κ _ η => coeff_fibreMap_scale K κ η)
    (Grassmann.coeff (S.inK K) ∘ₗ fibreMap s a H T) (GraphDir.fibreSet (S.inK K))
    (fun κ _ η => coeff_fibreMap_scale (S.inK K) κ η) (S.mem_fibreSet_inK K)
    (Grassmann.coeff (S.outK K) ∘ₗ fibreMap r b H T) (GraphDir.fibreSet (S.outK K))
    (fun κ _ η => coeff_fibreMap_scale (S.outK K) κ η) (S.mem_fibreSet_outK K)
    x (refElt s H T (S.inK K)) y (refElt r H T (S.outK K))
  rw [coeff_fibreMap_refElt, coeff_fibreMap_refElt] at key
  have hπ : ((Real.pi ^ (-((H * s : ℕ) : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-((H * r : ℕ) : ℝ)) : ℝ) : ℂ)
      = ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, ← S.card_vert]
    congr 2
    push_cast
    ring
  have hπ0 : ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hk : (Grassmann.coeff K ∘ₗ fibreMap n M H T)
      (Grassmann.ext S.dirIn (refElt s H T (S.inK K))
        * Grassmann.ext S.dirOut (refElt r H T (S.outK K)))
      = ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) * S.koszul H T K := by
    rw [LinearMap.comp_apply, fibreMap_apply, map_smul, smul_eq_mul, koszul]
  rw [hπ, hk] at key
  refine mul_right_cancel₀ hπ0 ?_
  rw [key]
  ring

theorem extLin_dirIn_timeVec (e : Fin a) :
    Grassmann.extLin S.dirIn (timeVec e : GraphDir s a H T → ℂ) = timeVec (S.ein e) :=
  Grassmann.extLin_single S.dirIn_injective _ 1

theorem extLin_dirIn_posVec (v : Fin s) (i : Fin H ⊕ₗ Fin T) :
    Grassmann.extLin S.dirIn (posVec v i : GraphDir s a H T → ℂ) = posVec (S.vin v) i :=
  Grassmann.extLin_single S.dirIn_injective _ 1

theorem extLin_dirOut_timeVec (e : Fin b) :
    Grassmann.extLin S.dirOut (timeVec e : GraphDir r b H T → ℂ) = timeVec (S.eout e) :=
  Grassmann.extLin_single S.dirOut_injective _ 1

theorem extLin_dirOut_posVec (v : Fin r) (i : Fin H ⊕ₗ Fin T) :
    Grassmann.extLin S.dirOut (posVec v i : GraphDir r b H T → ℂ) = posVec (S.vout v) i :=
  Grassmann.extLin_single S.dirOut_injective _ 1

/-- The position differential along an inner edge is that of the induced graph. -/
theorem extLin_dirIn_posE (e : Fin a) (c : Fin H ⊕ Fin T) :
    Grassmann.extLin S.dirIn (S.inner.posE e c : GraphDir s a H T → ℂ)
      = G.posE (S.ein e) c := by
  rw [Graph.posE, Graph.posE, map_sum, S.sum_vert]
  have h0 : ∑ j, (G.incidence (S.ein e) (S.vout j) : ℂ)
      • (posVec (S.vout j) (toLex c) : GraphDir n M H T → ℂ) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [S.incidence_ein_vout]
      simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, S.extLin_dirIn_posVec, S.incidence_ein_vin]

/-- The part of the position differential along an outer edge in the differentials of the
positions of the inner vertices. -/
noncomputable def corr (j : Fin b) (c : Fin H ⊕ Fin T) : GraphDir n M H T → ℂ :=
  ∑ i, (G.incidence (S.eout j) (S.vin i) : ℂ) • posVec (S.vin i) (toLex c)

/-- The position differential along an outer edge is that of the quotient graph plus a
combination of the differentials of the positions of the inner vertices. -/
theorem posE_eout (j : Fin b) (c : Fin H ⊕ Fin T) :
    (G.posE (S.eout j) c : GraphDir n M H T → ℂ)
      = Grassmann.extLin S.dirOut (S.outer.posE j c) + S.corr j c := by
  rw [Graph.posE, Graph.posE, map_sum, S.sum_vert, add_comm, corr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, S.extLin_dirOut_posVec, S.incidence_eout_vout]

/-- The span of the differentials of the positions of the inner vertices. -/
noncomputable def innerSpan (H T : ℕ) : Submodule ℂ (GraphDir n M H T → ℂ) :=
  Submodule.span ℂ (Set.range fun q : Fin s × (Fin H ⊕ₗ Fin T) =>
    (posVec (S.vin q.1) q.2 : GraphDir n M H T → ℂ))

theorem finrank_innerSpan_le : Module.finrank ℂ (S.innerSpan H T) ≤ (H + T) * s := by
  refine (finrank_range_le_card (R := ℂ) _).trans (le_of_eq ?_)
  simp [mul_comm]

theorem posVec_vin_mem (i : Fin s) (c : Fin H ⊕ₗ Fin T) :
    (posVec (S.vin i) c : GraphDir n M H T → ℂ) ∈ S.innerSpan H T :=
  Submodule.subset_span ⟨(i, c), rfl⟩

theorem posE_ein_mem (e : Fin a) (c : Fin H ⊕ Fin T) :
    (G.posE (S.ein e) c : GraphDir n M H T → ℂ) ∈ S.innerSpan H T := by
  rw [← S.extLin_dirIn_posE, Graph.posE, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, S.extLin_dirIn_posVec]
  exact Submodule.smul_mem _ _ (S.posVec_vin_mem i _)

theorem corr_mem (j : Fin b) (c : Fin H ⊕ Fin T) : S.corr j c ∈ S.innerSpan H T :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (S.posVec_vin_mem i _)

theorem edge_ein (i : Fin a) : S.edge (S.ein i) = Sum.inl i := by simp [ein]

theorem edge_eout (j : Fin b) : S.edge (S.eout j) = Sum.inr j := by simp [eout]

/-- If the inner edges keep their order, the inner edges of the graph in their order are the
edges of the induced graph in their order. -/
theorem filter_finRange_inner (hein : StrictMono S.ein) :
    ((List.finRange M).filter fun e => decide ((S.edge e).isLeft = true))
      = (List.finRange a).map S.ein := by
  refine ((List.sortedLT_finRange M).pairwise.filter _).sortedLT.eq_of_mem_iff
    ((List.sortedLT_finRange a).pairwise.map S.ein fun _ _ h => hein h).sortedLT fun e => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  constructor
  · intro h
    rcases he : S.edge e with i | j
    · exact ⟨i, by rw [ein, ← he, Equiv.symm_apply_apply]⟩
    · rw [he] at h
      exact absurd h (by simp)
  · rintro ⟨i, rfl⟩
    rw [S.edge_ein]
    rfl

theorem filter_finRange_outer (heout : StrictMono S.eout) :
    ((List.finRange M).filter fun e => decide (¬(S.edge e).isLeft = true))
      = (List.finRange b).map S.eout := by
  refine ((List.sortedLT_finRange M).pairwise.filter _).sortedLT.eq_of_mem_iff
    ((List.sortedLT_finRange b).pairwise.map S.eout fun _ _ h => heout h).sortedLT fun e => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  constructor
  · intro h
    rcases he : S.edge e with i | j
    · rw [he] at h
      exact absurd rfl h
    · exact ⟨j, by rw [eout, ← he, Equiv.symm_apply_apply]⟩
  · rintro ⟨j, rfl⟩
    rw [S.edge_eout]
    simp

theorem filter_slotList_inner (hein : StrictMono S.ein) :
    ((slotList M H T).filter fun i => decide ((S.edge i.1).isLeft = true))
      = (slotList a H T).map fun k => ((S.ein k.1, k.2) : Slot M H T) := by
  refine (filter_slotList (H := H) (T := T)
    (fun e : Fin M => decide ((S.edge e).isLeft = true))).trans ?_
  rw [S.filter_finRange_inner hein, List.flatMap_map, slotList, List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem filter_slotList_outer (heout : StrictMono S.eout) :
    ((slotList M H T).filter fun i => decide (¬(S.edge i.1).isLeft = true))
      = (slotList b H T).map fun k => ((S.eout k.1, k.2) : Slot M H T) := by
  refine (filter_slotList (H := H) (T := T)
    (fun e : Fin M => decide (¬(S.edge e).isLeft = true))).trans ?_
  rw [S.filter_finRange_outer heout, List.flatMap_map, slotList, List.map_flatMap]
  simp only [List.map_map]
  rfl

/-- The number of pairs of a slot of an outer edge followed, in the order of the slots, by a
slot of an inner edge. -/
def slotInv (H T : ℕ) : ℕ :=
  Grassmann.invCount (fun i : Slot M H T => (S.edge i.1).isLeft = true) (slotList M H T)

/-- **The constant of a set of slots factorizes.** Let the inner and the outer edges keep
their orders, and let at least `(H + T) s` slots of inner edges be outside `D`. Then the
constant of `D` for the graph is the product of the constants of the induced graph and of the
quotient graph, times the Koszul sign of the splitting and the sign of the shuffle of the
slots. -/
theorem slotConst_split (hein : StrictMono S.ein) (heout : StrictMono S.eout)
    (K : Finset (Fin M)) (D : Finset (Slot M H T))
    (hsat : (H + T) * s ≤ (Finset.univ \ S.inR D).card) :
    G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n M H T) D
      = (-1 : ℂ) ^ S.slotInv H T * S.koszul H T K
        * (S.inner.slotConst (Grassmann.coeff (S.inK K) ∘ₗ fibreMap s a H T) (S.inR D)
          * S.outer.slotConst (Grassmann.coeff (S.outK K) ∘ₗ fibreMap r b H T) (S.outR D)) := by
  classical
  obtain ⟨uin, huin⟩ : ∃ uin : Slot a H T → (GraphDir s a H T → ℂ), uin = fun k =>
      if k ∈ S.inR D then (timeVec k.1 : GraphDir s a H T → ℂ) else S.inner.posE k.1 k.2 :=
    ⟨_, rfl⟩
  obtain ⟨uout, huout⟩ : ∃ uout : Slot b H T → (GraphDir r b H T → ℂ), uout = fun k =>
      if k ∈ S.outR D then (timeVec k.1 : GraphDir r b H T → ℂ) else S.outer.posE k.1 k.2 :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Slot M H T → (GraphDir n M H T → ℂ), A = fun i =>
      Sum.elim (fun i' => Grassmann.extLin S.dirIn (uin (i', i.2)))
        (fun j' => Grassmann.extLin S.dirOut (uout (j', i.2))) (S.edge i.1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Slot M H T → (GraphDir n M H T → ℂ), B = fun i =>
      Sum.elim (fun _ => 0) (fun j' => if i ∈ D then 0 else S.corr j' i.2) (S.edge i.1) :=
    ⟨_, rfl⟩
  have hAin : ∀ k : Slot a H T, A (S.ein k.1, k.2) = Grassmann.extLin S.dirIn (uin k) := by
    intro k
    rw [hA]
    simp only [S.edge_ein, Sum.elim_inl]
  have hAout : ∀ k : Slot b H T, A (S.eout k.1, k.2) = Grassmann.extLin S.dirOut (uout k) := by
    intro k
    rw [hA]
    simp only [S.edge_eout, Sum.elim_inr]
  have hBin : ∀ k : Slot a H T, B (S.ein k.1, k.2) = 0 := by
    intro k
    rw [hB]
    simp only [S.edge_ein, Sum.elim_inl]
  have hBout : ∀ k : Slot b H T, B (S.eout k.1, k.2)
      = if (S.eout k.1, k.2) ∈ D then 0 else S.corr k.1 k.2 := by
    intro k
    rw [hB]
    simp only [S.edge_eout, Sum.elim_inr]
  -- the vectors of the slots of the graph
  have hw : ∀ i : Slot M H T,
      (if i ∈ D then (timeVec i.1 : GraphDir n M H T → ℂ) else G.posE i.1 i.2)
        = A i + B i := by
    rintro ⟨e, c⟩
    rcases he : S.edge e with i' | j'
    · have hee : e = S.ein i' := by rw [ein, ← he, Equiv.symm_apply_apply]
      subst hee
      rw [hAin (i', c), hBin (i', c), add_zero, huin]
      by_cases hD : (S.ein i', c) ∈ D
      · have hD' : (i', c) ∈ S.inR D := by simp [inR, hD]
        simp only [hD, hD', ↓reduceIte]
        exact (S.extLin_dirIn_timeVec i').symm
      · have hD' : (i', c) ∉ S.inR D := by simp [inR, hD]
        simp only [hD, hD', ↓reduceIte]
        exact (S.extLin_dirIn_posE i' c).symm
    · have hee : e = S.eout j' := by rw [eout, ← he, Equiv.symm_apply_apply]
      subst hee
      rw [hAout (j', c), hBout (j', c), huout]
      by_cases hD : (S.eout j', c) ∈ D
      · have hD' : (j', c) ∈ S.outR D := by simp [outR, hD]
        simp only [hD, hD', ↓reduceIte, add_zero]
        exact (S.extLin_dirOut_timeVec j').symm
      · have hD' : (j', c) ∉ S.outR D := by simp [outR, hD]
        simp only [hD, hD', ↓reduceIte]
        exact S.posE_eout j' c
  -- the outer position differentials may be replaced by those of the quotient graph
  have hinj : Function.Injective fun k : Slot a H T => ((S.ein k.1, k.2) : Slot M H T) := by
    intro k k' h
    have h1 := S.ein_injective (congrArg Prod.fst h)
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 h2
  have hstep1 : ((slotList M H T).map fun i => ExteriorAlgebra.ι ℂ (A i + B i)).prod
      = ((slotList M H T).map fun i => ExteriorAlgebra.ι ℂ (A i)).prod := by
    refine Grassmann.prod_map_ι_add_of_mem (slotList M H T) slotList_nodup A B
      (S.innerSpan H T) ((Finset.univ \ S.inR D).map ⟨_, hinj⟩)
      (fun i _ => mem_slotList i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      have hk' : k ∉ S.inR D := (Finset.mem_sdiff.mp hk).2
      change A (S.ein k.1, k.2) ∈ S.innerSpan H T
      rw [hAin k, huin]
      simp only [hk', ↓reduceIte]
      rw [S.extLin_dirIn_posE]
      exact S.posE_ein_mem k.1 k.2
    · intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
      exact hBin k
    · rintro ⟨e, c⟩
      rcases he : S.edge e with i' | j'
      · have hee : e = S.ein i' := by rw [ein, ← he, Equiv.symm_apply_apply]
        subst hee
        rw [hBin (i', c)]
        exact Submodule.zero_mem _
      · have hee : e = S.eout j' := by rw [eout, ← he, Equiv.symm_apply_apply]
        subst hee
        rw [hBout (j', c)]
        split_ifs
        · exact Submodule.zero_mem _
        · exact S.corr_mem j' c
    · rw [Finset.card_map]
      exact S.finrank_innerSpan_le.trans hsat
  -- the shuffle of the slots
  have hstep2 := Grassmann.prod_map_ι_shuffle
    (fun i : Slot M H T => (S.edge i.1).isLeft = true) A (slotList M H T)
  have hPin : (((slotList a H T).map fun k => ((S.ein k.1, k.2) : Slot M H T)).map
        fun i => ExteriorAlgebra.ι ℂ (A i)).prod
      = Grassmann.ext S.dirIn (((slotList a H T).map
        fun k => ExteriorAlgebra.ι ℂ (uin k)).prod) := by
    rw [Grassmann.ext_prod_map_ι, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, hAin k]
  have hPout : (((slotList b H T).map fun k => ((S.eout k.1, k.2) : Slot M H T)).map
        fun i => ExteriorAlgebra.ι ℂ (A i)).prod
      = Grassmann.ext S.dirOut (((slotList b H T).map
        fun k => ExteriorAlgebra.ι ℂ (uout k)).prod) := by
    rw [Grassmann.ext_prod_map_ι, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, hAout k]
  rw [Graph.slotConst]
  simp only [hw]
  rw [hstep1, hstep2, S.filter_slotList_inner hein, S.filter_slotList_outer heout, hPin, hPout,
    map_smul, smul_eq_mul, S.coeff_fibreMap_ext_mul_ext K, Graph.slotConst, Graph.slotConst,
    huin, huout, slotInv]
  ring

end Graph.Split

end HTProof
