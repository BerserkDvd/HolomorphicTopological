module

public import HTProof.Universal.GraphSplitBerezin

/-!
# Rescaling the differentials of a shrinking subgraph

Layer U of `SPEC.md`, section 3.3; a step towards statement U7. No field appears here.

For a splitting of a graph, rescale the differentials of the induced graph: `dx̄` and `dt` by
`ε²`, `dx^ℝ` by `ε` (`Graph.Split.blowScale`). The functional of the graph is homogeneous under
this rescaling, with weight `ε^((2 H + T) s) (ε²)^|K ∩ inner|`. It turns the constant of a set
of slots into a constant `Graph.Split.blowConst` which is continuous in `ε` and which at
`ε = 0` is the product of the constants of the induced graph and of the quotient graph, up to
sign.

* `Graph.Split.prod_blowScale`: the weight of the rescaling.
* `Graph.Split.blowScale_mul_slotConst`: the constant of the graph in terms of `blowConst`.
* `Graph.Split.continuous_blowConst`: continuity in `ε`.
* `Graph.Split.blowConst_zero`: the value at `ε = 0`.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m M s r a b H T : ℕ}

/-- The factor of a coordinate under the rescaling: `ε²` for a holomorphic coordinate, `ε` for
a topological one. -/
def epow (ε : ℂ) (c : Fin H ⊕ Fin T) : ℂ := Sum.elim (fun _ => ε ^ 2) (fun _ => ε) c

/-- The factors of the generators of a graph under the rescaling: `ε²` for `dx̄` and `dt`, `ε`
for `dx^ℝ`. -/
def scaleIn (ε : ℂ) (j : GraphDir n m H T) : ℂ :=
  match ofLex j with
  | Sum.inl q => epow ε (ofLex (ofLex q).2)
  | Sum.inr _ => ε ^ 2

theorem scaleIn_pos (ε : ℂ) (v : Fin n) (c : Fin H ⊕ Fin T) :
    scaleIn ε (GraphDir.pos v (toLex c) : GraphDir n m H T) = epow ε c := rfl

theorem scaleIn_time (ε : ℂ) (e : Fin m) :
    scaleIn ε (GraphDir.time e : GraphDir n m H T) = ε ^ 2 := rfl

theorem scaleIn_mul_timeVec (ε : ℂ) (e : Fin m) :
    scaleIn ε * (timeVec e : GraphDir n m H T → ℂ) = ε ^ 2 • timeVec e := by
  rw [timeVec, Grassmann.mul_single, scaleIn_time]

theorem scaleIn_mul_posVec (ε : ℂ) (v : Fin n) (c : Fin H ⊕ Fin T) :
    scaleIn ε * (posVec v (toLex c) : GraphDir n m H T → ℂ) = epow ε c • posVec v (toLex c) := by
  rw [posVec, Grassmann.mul_single, scaleIn_pos]

theorem Graph.scaleIn_mul_posE (G : Graph (n + 1) m) (ε : ℂ) (e : Fin m) (c : Fin H ⊕ Fin T) :
    scaleIn ε * (G.posE e c : GraphDir n m H T → ℂ) = epow ε c • G.posE e c := by
  rw [Graph.posE, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_smul_comm, scaleIn_mul_posVec, smul_comm]

/-- The product of the factors over the differentials of the positions. -/
theorem prod_map_scaleIn_posList (ε : ℂ) :
    ((GraphDir.posList : List (GraphDir n m H T)).map (scaleIn ε)).prod
      = ((ε ^ 2) ^ H * ε ^ T) ^ n := by
  have hblock : ∀ v : Fin n,
      (((List.ofFn fun a : Fin H => (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
        ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (scaleIn ε)).prod
        = (ε ^ 2) ^ H * ε ^ T := by
    intro v
    rw [List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
      List.prod_ofFn]
    have h1 : ∀ a : Fin H, ((scaleIn ε) ∘ fun a : Fin H =>
        (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T)) a = ε ^ 2 := fun _ => rfl
    have h2 : ∀ b : Fin T, ((scaleIn ε) ∘ fun b : Fin T =>
        (GraphDir.pos v (Sum.inrₗ b) : GraphDir n m H T)) b = ε := fun _ => rfl
    simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgen : ∀ l : List (Fin n),
      ((l.flatMap fun v => (List.ofFn fun a : Fin H =>
          (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
        ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (scaleIn ε)).prod
        = ((ε ^ 2) ^ H * ε ^ T) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, hblock v, ih, List.length_cons]
      exact (pow_succ' _ l.length).symm
  rw [GraphDir.posList, hgen, List.length_finRange]

/-- The product of the factors over the generators which the functional sees. -/
theorem prod_scaleIn_fibreSet (ε : ℂ) (K : Finset (Fin m)) :
    ∏ j ∈ (GraphDir.fibreSet K : Finset (GraphDir n m H T)), scaleIn ε j
      = ((ε ^ 2) ^ H * ε ^ T) ^ n * (ε ^ 2) ^ K.card := by
  have hdisj : Disjoint (GraphDir.posList : List (GraphDir n m H T)).toFinset
      (K.image GraphDir.time) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hj'
    exact time_notMem_posList e (List.mem_toFinset.mp hj)
  rw [GraphDir.fibreSet, Finset.prod_union hdisj, List.prod_toFinset _ posList_nodup,
    Finset.prod_image fun x _ y _ h => GraphDir.time_inj.mp h, prod_map_scaleIn_posList]
  simp only [scaleIn_time, Finset.prod_const]

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

/-- **The rescaling of the generators of the graph**: those of the induced graph are rescaled,
the others are fixed. -/
noncomputable def blowScale (ε : ℂ) : GraphDir n M H T → ℂ :=
  Function.extend S.dirIn (scaleIn ε) (1 : GraphDir n M H T → ℂ)

theorem blowScale_comp_dirIn (ε : ℂ) :
    (S.blowScale ε : GraphDir n M H T → ℂ) ∘ S.dirIn = scaleIn ε :=
  funext fun j => S.dirIn_injective.extend_apply (scaleIn ε) 1 j

theorem blowScale_comp_dirOut (ε : ℂ) :
    (S.blowScale ε : GraphDir n M H T → ℂ) ∘ S.dirOut = 1 :=
  funext fun j => Function.extend_apply' (scaleIn ε) (1 : GraphDir n M H T → ℂ) (S.dirOut j)
    fun ⟨i, hi⟩ => S.dirIn_ne_dirOut i j hi

/-- **The weight of the rescaling.** -/
theorem prod_blowScale (ε : ℂ) (K : Finset (Fin M)) :
    ∏ j ∈ (GraphDir.fibreSet K : Finset (GraphDir n M H T)), S.blowScale ε j
      = ((ε ^ 2) ^ H * ε ^ T) ^ s * (ε ^ 2) ^ (S.inK K).card := by
  rw [blowScale, Grassmann.prod_extend_one S.dirIn_injective (scaleIn ε) _ _
    (S.mem_fibreSet_inK K), prod_scaleIn_fibreSet]

theorem blowScale_mul_extLin_dirIn (ε : ℂ) (w : GraphDir s a H T → ℂ) :
    S.blowScale ε * Grassmann.extLin S.dirIn w = Grassmann.extLin S.dirIn (scaleIn ε * w) := by
  rw [Grassmann.mul_extLin S.dirIn_injective, S.blowScale_comp_dirIn]

theorem blowScale_mul_extLin_dirOut (ε : ℂ) (w : GraphDir r b H T → ℂ) :
    S.blowScale ε * Grassmann.extLin S.dirOut w = Grassmann.extLin S.dirOut w := by
  rw [Grassmann.mul_extLin S.dirOut_injective, S.blowScale_comp_dirOut, one_mul]

theorem blowScale_mul_corr (ε : ℂ) (j : Fin b) (c : Fin H ⊕ Fin T) :
    S.blowScale ε * (S.corr j c : GraphDir n M H T → ℂ) = epow ε c • S.corr j c := by
  rw [corr, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, ← S.extLin_dirIn_posVec, S.blowScale_mul_extLin_dirIn, scaleIn_mul_posVec,
    map_smul, smul_comm]

/-- The vectors of the slots after the rescaling, without their factors: `dt` for a slot of
`D`, the position differential for an inner slot, and for an outer slot the position
differential of the quotient graph plus `ε²` or `ε` times its part in the inner positions. -/
noncomputable def blowVec (D : Finset (Slot M H T)) (ε : ℂ) (i : Slot M H T) :
    GraphDir n M H T → ℂ :=
  Sum.elim
    (fun i' => Grassmann.extLin S.dirIn
      (if (i', i.2) ∈ S.inR D then (timeVec i' : GraphDir s a H T → ℂ)
        else S.inner.posE i' i.2))
    (fun j' => Grassmann.extLin S.dirOut
        (if (j', i.2) ∈ S.outR D then (timeVec j' : GraphDir r b H T → ℂ)
          else S.outer.posE j' i.2)
      + epow ε i.2 • (if i ∈ D then 0 else S.corr j' i.2))
    (S.edge i.1)

/-- The factor of the vector of a slot under the rescaling. -/
noncomputable def slotW (D : Finset (Slot M H T)) (ε : ℂ) (i : Slot M H T) : ℂ :=
  Sum.elim (fun _ => if i ∈ D then ε ^ 2 else epow ε i.2) (fun _ => 1) (S.edge i.1)

theorem mem_inR_iff {C : Type*} [Fintype C] [DecidableEq C] (R : Finset (Fin M × C))
    (k : Fin a × C) : k ∈ S.inR R ↔ (S.ein k.1, k.2) ∈ R := by
  simp [inR]

theorem mem_outR_iff {C : Type*} [Fintype C] [DecidableEq C] (R : Finset (Fin M × C))
    (k : Fin b × C) : k ∈ S.outR R ↔ (S.eout k.1, k.2) ∈ R := by
  simp [outR]

/-- A statement about all the slots, checked on the inner and on the outer slots. -/
theorem forall_slot {P : Slot M H T → Prop} (hin : ∀ k : Slot a H T, P (S.ein k.1, k.2))
    (hout : ∀ k : Slot b H T, P (S.eout k.1, k.2)) (i : Slot M H T) : P i := by
  obtain ⟨e, c⟩ := i
  rcases he : S.edge e with i' | j'
  · have hee : e = S.ein i' := by rw [ein, ← he, Equiv.symm_apply_apply]
    subst hee
    exact hin (i', c)
  · have hee : e = S.eout j' := by rw [eout, ← he, Equiv.symm_apply_apply]
    subst hee
    exact hout (j', c)

/-- The rescaling of the vector of a slot. -/
theorem blowScale_mul_vec (D : Finset (Slot M H T)) (ε : ℂ) (i : Slot M H T) :
    S.blowScale ε * (if i ∈ D then (timeVec i.1 : GraphDir n M H T → ℂ) else G.posE i.1 i.2)
      = S.slotW D ε i • S.blowVec D ε i := by
  refine S.forall_slot (P := fun i => S.blowScale ε
      * (if i ∈ D then (timeVec i.1 : GraphDir n M H T → ℂ) else G.posE i.1 i.2)
      = S.slotW D ε i • S.blowVec D ε i) (fun k => ?_) (fun k => ?_) i
  · simp only [blowVec, slotW, S.edge_ein, Sum.elim_inl, S.mem_inR_iff]
    by_cases hD : (S.ein k.1, k.2) ∈ D
    · simp only [hD, ↓reduceIte]
      rw [← S.extLin_dirIn_timeVec, S.blowScale_mul_extLin_dirIn, scaleIn_mul_timeVec, map_smul]
    · simp only [hD, ↓reduceIte]
      rw [← S.extLin_dirIn_posE, S.blowScale_mul_extLin_dirIn, Graph.scaleIn_mul_posE, map_smul]
  · simp only [blowVec, slotW, S.edge_eout, Sum.elim_inr, S.mem_outR_iff, one_smul]
    by_cases hD : (S.eout k.1, k.2) ∈ D
    · simp only [hD, ↓reduceIte, smul_zero, add_zero]
      rw [← S.extLin_dirOut_timeVec, S.blowScale_mul_extLin_dirOut]
    · simp only [hD, ↓reduceIte]
      rw [S.posE_eout, mul_add, S.blowScale_mul_extLin_dirOut, S.blowScale_mul_corr]

/-- The constant of a set of slots after the rescaling. -/
noncomputable def blowConst (K : Finset (Fin M)) (D : Finset (Slot M H T)) (ε : ℂ) : ℂ :=
  (Grassmann.coeff K ∘ₗ fibreMap n M H T)
    (((slotList M H T).map fun i => ExteriorAlgebra.ι ℂ (S.blowVec D ε i)).prod)

/-- **The constant of a set of slots and the rescaling.** -/
theorem blowScale_mul_slotConst (K : Finset (Fin M)) (D : Finset (Slot M H T)) (ε : ℂ) :
    (((ε ^ 2) ^ H * ε ^ T) ^ s * (ε ^ 2) ^ (S.inK K).card)
        * G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n M H T) D
      = (∏ i, S.slotW D ε i) * S.blowConst K D ε := by
  classical
  obtain ⟨vec, hvec⟩ : ∃ vec : Slot M H T → (GraphDir n M H T → ℂ), vec = fun i =>
      if i ∈ D then (timeVec i.1 : GraphDir n M H T → ℂ) else G.posE i.1 i.2 := ⟨_, rfl⟩
  have hconst : G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n M H T) D
      = (Grassmann.coeff K ∘ₗ fibreMap n M H T)
        ((((slotList M H T).map vec).map (ExteriorAlgebra.ι ℂ)).prod) := by
    rw [Graph.slotConst, hvec, List.map_map]
    rfl
  have hscale : Grassmann.scale (S.blowScale ε)
        ((((slotList M H T).map vec).map (ExteriorAlgebra.ι ℂ)).prod)
      = (∏ i, S.slotW D ε i)
        • ((slotList M H T).map fun i => ExteriorAlgebra.ι ℂ (S.blowVec D ε i)).prod := by
    rw [Grassmann.scale_prod, List.map_map, List.map_map]
    have h1 : ((slotList M H T).map
          (((ExteriorAlgebra.ι ℂ : (GraphDir n M H T → ℂ) →ₗ[ℂ] _) ∘ fun v => S.blowScale ε * v)
            ∘ vec))
        = (slotList M H T).map fun i => S.slotW D ε i
          • ExteriorAlgebra.ι ℂ (S.blowVec D ε i) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, hvec]
      rw [S.blowScale_mul_vec, map_smul]
    rw [h1, prod_map_smul, ← List.prod_toFinset _ slotList_nodup, slotList_toFinset]
  have h := coeff_fibreMap_scale K (S.blowScale ε)
    ((((slotList M H T).map vec).map (ExteriorAlgebra.ι ℂ)).prod)
  rw [hscale, map_smul, smul_eq_mul, S.prod_blowScale] at h
  rw [hconst, blowConst]
  exact h.symm

/-- The constant after the rescaling is continuous in `ε`. -/
theorem continuous_blowConst (K : Finset (Fin M)) (D : Finset (Slot M H T)) :
    Continuous fun ε : ℂ => S.blowConst K D ε := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Slot M H T → (GraphDir n M H T → ℂ), B = fun i =>
      Sum.elim (fun _ => 0) (fun j' => if i ∈ D then 0 else S.corr j' i.2) (S.edge i.1) :=
    ⟨_, rfl⟩
  have hvec : ∀ (ε : ℂ) (i : Slot M H T),
      S.blowVec D ε i = S.blowVec D 0 i + epow ε i.2 • B i := by
    intro ε i
    refine S.forall_slot (P := fun i => S.blowVec D ε i
      = S.blowVec D 0 i + epow ε i.2 • B i) (fun k => ?_) (fun k => ?_) i
    · simp only [blowVec, hB, S.edge_ein, Sum.elim_inl, smul_zero, add_zero]
    · simp only [blowVec, hB, S.edge_eout, Sum.elim_inr]
      have h0 : epow (0 : ℂ) k.2 = 0 := by
        rcases k.2 with c | c <;> simp [epow]
      rw [h0, zero_smul, add_zero]
  have hexp : ∀ ε : ℂ, S.blowConst K D ε
      = ∑ X ∈ (slotList M H T).toFinset.powerset, (∏ i ∈ X, epow ε i.2)
        * (Grassmann.coeff K ∘ₗ fibreMap n M H T)
          (((slotList M H T).map fun i => if i ∈ X then ExteriorAlgebra.ι ℂ (B i)
            else ExteriorAlgebra.ι ℂ (S.blowVec D 0 i)).prod) := by
    intro ε
    rw [blowConst]
    simp only [hvec ε]
    exact Grassmann.apply_prod_map_ι_add_smul _ _ slotList_nodup _ _ _
  have hepow : ∀ c : Fin H ⊕ Fin T, Continuous fun ε : ℂ => epow ε c := by
    intro c
    rcases c with c | c
    · exact continuous_pow 2
    · exact continuous_id
  simp only [hexp]
  exact continuous_finsetSum _ fun X _ =>
    (continuous_finsetProd _ fun i _ => hepow i.2).mul continuous_const

/-- **The constant at `ε = 0`** is the product of the constants of the induced graph and of
the quotient graph, times the Koszul sign of the splitting and the sign of the shuffle of the
slots, if the inner and the outer edges keep their orders. -/
theorem blowConst_zero (hein : StrictMono S.ein) (heout : StrictMono S.eout)
    (K : Finset (Fin M)) (D : Finset (Slot M H T)) :
    S.blowConst K D 0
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
  have hAin : ∀ k : Slot a H T,
      S.blowVec D 0 (S.ein k.1, k.2) = Grassmann.extLin S.dirIn (uin k) := by
    intro k
    simp only [blowVec, S.edge_ein, Sum.elim_inl, huin]
  have hAout : ∀ k : Slot b H T,
      S.blowVec D 0 (S.eout k.1, k.2) = Grassmann.extLin S.dirOut (uout k) := by
    intro k
    have h0 : epow (0 : ℂ) k.2 = 0 := by
      rcases k.2 with c | c <;> simp [epow]
    simp only [blowVec, S.edge_eout, Sum.elim_inr, huout, h0, zero_smul, add_zero]
  have hstep2 := Grassmann.prod_map_ι_shuffle
    (fun i : Slot M H T => (S.edge i.1).isLeft = true) (S.blowVec D 0) (slotList M H T)
  have hPin : (((slotList a H T).map fun k => ((S.ein k.1, k.2) : Slot M H T)).map
        fun i => ExteriorAlgebra.ι ℂ (S.blowVec D 0 i)).prod
      = Grassmann.ext S.dirIn (((slotList a H T).map
        fun k => ExteriorAlgebra.ι ℂ (uin k)).prod) := by
    rw [Grassmann.ext_prod_map_ι, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, hAin k]
  have hPout : (((slotList b H T).map fun k => ((S.eout k.1, k.2) : Slot M H T)).map
        fun i => ExteriorAlgebra.ι ℂ (S.blowVec D 0 i)).prod
      = Grassmann.ext S.dirOut (((slotList b H T).map
        fun k => ExteriorAlgebra.ι ℂ (uout k)).prod) := by
    rw [Grassmann.ext_prod_map_ι, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, hAout k]
  rw [blowConst, hstep2, S.filter_slotList_inner hein, S.filter_slotList_outer heout, hPin,
    hPout, map_smul, smul_eq_mul, S.coeff_fibreMap_ext_mul_ext K, Graph.slotConst,
    Graph.slotConst, huin, huout, slotInv]
  ring

end Graph.Split

end HTProof
