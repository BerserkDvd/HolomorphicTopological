module

public import HTProof.Universal.IntrinsicWeightSign
public import HTProof.Universal.IntrinsicPolynomial
public import HTProof.Universal.DefectRootBulk

/-!
# The volume of the common position at the last vertex

Layer U, for section 7 of `SPEC.md`. A tight graph which meets the defect sees only the top
tangential degree of the test form, and this volume form can be put at any vertex, also at a bulk
vertex (`local_volume`). Here it is put at the last vertex, which has the origin as its position in
the plane-wave integrals.

Against the volume at the last vertex, a form in the positions of all vertices takes the value of
its restriction to the last vertex at the origin, times `rootFactor n h t = (-1)^((h+t) n) π^(-h)`
(`functional_last`). The sign moves the volume, which stands in front, past the positions of the
other `n` vertices. The power of `π` is the normalization of the volume of one position.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory
open scoped Classical

variable {n m k h t r s : ℕ}

section Scalar

theorem scalarTrace_root (v : Fin n) : scalarTrace n h t r s (rootVolume v h t r s) = 1 := by
  rw [scalarTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rootVolume, tangentPull_push]
  simp [coeff]

theorem scalar_scalarize (a : Probe n h t r s) (v : Fin n) : (a.scalarize v).scalar = a.scalar := by
  funext x
  change scalarTrace n h t r s (a.scalar x • rootVolume v h t r s) = _
  rw [map_smul, scalarTrace_root, smul_eq_mul, mul_one]

/-- The volume of a probe can be put at any vertex, also at a bulk vertex. -/
theorem local_volume {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
    (u : Fin k → Fin m × Fin (h+r)) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) (a : Probe n h t r s) (v : Fin n) :
    localValue D G E u a = localValue D G E u (a.scalarize v) := by
  obtain ⟨w, hw⟩ := hd
  rw [local_scalar u hg hw hu had hc a, local_scalar u hg hw hu had hc (a.scalarize v)]
  congr 1
  unfold Probe.scalarize
  congr 1
  funext x
  exact congrArg (fun f => f x • rootVolume w h t r s) (scalar_scalarize a v).symm

end Scalar

section Last

/-- The differentials of the tangential position of the last vertex. -/
def lastSet (n h t : ℕ) : Finset (PosDir (n+1) h t) :=
  Finset.univ.map ⟨fullTip (Fin.last n) h t, fullTip_inj _⟩

/-- The integral of the volume at the last vertex: a sign and the normalization of the volume of one
position on the defect. -/
def rootFactor (n h t : ℕ) : ℂ := (-1) ^ ((h + t) * n) * vertexFactor h

theorem split_vector (v : GraphDir (n+1) m h t → ℂ) :
    v = extLin Collision.rel (v ∘ Collision.rel) +
      extLin Collision.root (v ∘ Collision.root) := by
  funext j
  rw [Pi.add_apply]
  rcases GraphDir.cases j with ⟨w, c, rfl⟩ | ⟨e, rfl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) w
    · have hj : (pos (Fin.last n) c : GraphDir (n+1) m h t) = Collision.root (pos 0 c) := rfl
      rw [hj, extLin_apply Collision.root_injective, extLin_apply_of_notMem _ _ fun i hi =>
        Collision.disjoint _ _ hi.symm, zero_add]
      rfl
    · rw [← Collision.rel_pos, extLin_apply Collision.rel_injective,
        extLin_apply_of_notMem _ _ fun i hi => Collision.disjoint _ _ hi, add_zero]
      rfl
  · rw [← Collision.rel_time, extLin_apply Collision.rel_injective,
      extLin_apply_of_notMem _ _ fun i hi => Collision.disjoint _ _ hi, add_zero]
    rfl

/-- The volume at the last vertex kills the differentials of its position. -/
theorem volume_mul (x : Grassmann (GraphDir (n+1) m h t)) :
    Grassmann.ext Collision.root (monomial Finset.univ) * x =
      Grassmann.ext Collision.root (monomial Finset.univ) *
        Grassmann.ext Collision.rel (relabel Collision.rel x) := by
  let W : Grassmann (GraphDir (n+1) m h t) := Grassmann.ext Collision.root (monomial Finset.univ)
  have hW : HasParity (Finset.univ : Finset (GraphDir 1 0 h t)).card W :=
    HasParity.map (dilate_monomial (-1) Finset.univ) _
  have h0 (u : GraphDir 1 0 h t → ℂ) : ExteriorAlgebra.ι ℂ u * monomial Finset.univ = 0 := by
    rw [← (Pi.basisFun ℂ (GraphDir 1 0 h t)).sum_repr u, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_mul_assoc, Pi.basisFun_apply, monomial_sorted]
    have hz := ι_mul_prod_map_ι_eq_zero (Pi.single i (1 : ℂ))
      ((Finset.univ : Finset (GraphDir 1 0 h t)).sort.map fun j => Pi.single j (1 : ℂ))
      (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    rw [List.map_map] at hz
    exact (congrArg (_ • ·) hz).trans (smul_zero _)
  have h1 (v : GraphDir (n+1) m h t → ℂ) : W * ExteriorAlgebra.ι ℂ v =
      ExteriorAlgebra.ι ℂ (extLin Collision.rel (v ∘ Collision.rel)) * involute W := by
    have h2 : ExteriorAlgebra.ι ℂ (extLin Collision.root (v ∘ Collision.root)) * involute W =
        0 := by
      rw [hW.involute_eq, mul_smul_comm, ← Grassmann.ext_ι, ← map_mul, h0, map_zero, smul_zero]
    have h3 : W * ExteriorAlgebra.ι ℂ v = ExteriorAlgebra.ι ℂ v * involute W := by
      rw [ι_mul, involute_sq]
    rw [h3]
    conv_lhs => rw [split_vector v]
    rw [map_add, add_mul, h2, add_zero]
  change W * x = W * _
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, mul_add, mul_add, hx, hy]
  | ι_mul x v hx =>
    change W * (ExteriorAlgebra.ι ℂ v * x) = W * Grassmann.ext Collision.rel (relabel Collision.rel
      (ExteriorAlgebra.ι ℂ v * x))
    rw [map_mul, map_mul, relabel_ι, Grassmann.ext_ι, ← mul_assoc, ← mul_assoc, h1, h1, mul_assoc,
      mul_assoc, hW.involute_eq, smul_mul_assoc, smul_mul_assoc, hx,
      show extLin Collision.rel (v ∘ Collision.rel) ∘ Collision.rel = v ∘ Collision.rel from
        funext fun j => extLin_apply Collision.rel_injective _ j]

theorem fullTip_mono (v : Fin n) : StrictMono (fullTip v h t) :=
  fun _ _ hij => Prod.Lex.right _ hij

theorem posEmbed_eq_ext :
    (posEmbed : Grassmann (PosDir n h t) →ₐ[ℂ] Grassmann (GraphDir n m h t)) =
      Grassmann.ext fun i => Sum.inlₗ i := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
  exact (posEmbed_θ i).trans (ext_θ (f := fun i : PosDir n h t => (Sum.inlₗ i : GraphDir n m h t))
    (fun _ _ hij => Sum.inl.inj (toLex.injective hij)) i).symm

theorem posEmbed_lastSet : posEmbed (monomial (lastSet n h t)) =
    Grassmann.ext (Collision.root (m := m)) (monomial Finset.univ) := by
  have hi : Function.Injective fun i : PosDir (n+1) h t =>
      (Sum.inlₗ i : GraphDir (n+1) m h t) := fun _ _ hij => Sum.inl.inj (toLex.injective hij)
  have hu : (Finset.univ : Finset (GraphDir 1 0 h t)) =
      Finset.univ.map ⟨singleDir h t, (singleDir h t).injective⟩ := by
    ext j
    rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩
    · rw [Subsingleton.elim v 0]
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Fin.elim0 e
  rw [lastSet, monomial_map _ (fullTip_mono _), hu, monomial_map ⟨singleDir h t, _⟩
    (fun _ _ he => Sum.Lex.inl (Prod.Lex.right _ he)), posEmbed_eq_ext]
  refine (ext_ext (Function.Embedding.injective _) hi _).trans (Eq.trans ?_
    (ext_ext (Function.Embedding.injective _) Collision.root_injective _).symm)
  exact congrArg (fun f : Fin h ⊕ₗ Fin t → GraphDir (n+1) m h t =>
    Grassmann.ext f (monomial Finset.univ)) (funext fun i => rfl)

/-- **The volume at the last vertex.** Against it, a form in the positions of all vertices takes the
value of its restriction to the last vertex at the origin. -/
theorem functional_last (K : Finset (Fin m)) (x : Grassmann (GraphDir (n+1) m h t)) :
    testFunctional K (lastSet n h t) x = rootFactor n h t *
      (coeff K ∘ₗ fibreMap n m h t) (relabel Collision.rel x) := by
  have hv : (coeff ∅ ∘ₗ fibreMap 1 0 h t) (monomial Finset.univ) = vertexFactor h := by
    rw [LinearMap.comp_apply, show (∅ : Finset (Fin 0)) = Finset.univ from
      Finset.univ_eq_empty.symm, full_coeff]
    simp [coeff, vertexFactor]
  have hs : (-1 : ℂ) ^ ((h + t) * ((h + t) * n)) = (-1) ^ ((h + t) * n) :=
    neg_one_pow_congr (by simp only [Nat.even_mul]; tauto)
  rw [testFunctional, LinearMap.comp_apply, LinearMap.mulLeft_apply, posEmbed_lastSet, volume_mul,
    Collision.coeff_root_mul_rel, hv, hs, rootFactor, mul_assoc]

theorem slotConst_last (G : Graph (n+1) m) (K : Finset (Fin m)) (S : Finset (Slot m h t)) :
    G.lift.slotConst (testFunctional K (lastSet n h t)) S =
      rootFactor n h t * G.slotConst (coeff K ∘ₗ fibreMap n m h t) S := by
  rw [slotConst, functional_last, slotConst, map_list_prod, List.map_map]
  refine congrArg (fun l => rootFactor n h t * (coeff K ∘ₗ fibreMap n m h t) (List.prod l))
    (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, relabel_ι]
  congr 1
  funext j
  by_cases hi : i ∈ S
  · simp only [Function.comp_apply, hi, ↓reduceIte, Collision.timeVec_rel]
  · simp only [Function.comp_apply, hi, ↓reduceIte, Collision.posE_rel]

end Last

section Anchored

theorem slotVec_last (G : Graph (n+1) m) (x : Positions n h t) (τ : Times m) (i : Slot m h t) :
    G.lift.slotVec i (anchorPos n h t x, τ) ∘ Collision.rel = G.slotVec i (x, τ) := by
  have he : G.lift.anchoredEdgeMap i.1 (anchorPos n h t x, τ) = G.anchoredEdgeMap i.1 (x, τ) := by
    rw [G.lift_anchoredEdgeMap]
    rfl
  have hc : G.lift.slotCoeff i (anchorPos n h t x, τ) = G.slotCoeff i (x, τ) := by
    simp only [slotCoeff, he]
  funext j
  simp only [Function.comp_apply, slotVec, Pi.add_apply, Pi.smul_apply, hc, Collision.posE_rel,
    Collision.timeVec_rel]

/-- With the last vertex at the origin, the form of the graph in the positions of all vertices is
the one in the positions of the others. -/
theorem relabel_anchored (G : Graph (n+1) m) (x : Positions n h t) {τ : Times m}
    (hτ : ∀ e, 0 < τ e) : relabel Collision.rel (G.lift.anchoredForm 0 0 (anchorPos n h t x, τ)) =
      G.anchoredForm 0 0 (x, τ) := by
  have he (e : Fin m) : G.lift.anchoredEdgeMap e (anchorPos n h t x, τ) =
      G.anchoredEdgeMap e (x, τ) := by
    rw [G.lift_anchoredEdgeMap]
    rfl
  rw [G.lift.anchoredForm_apply 0 0 (p := (anchorPos n h t x, τ)) hτ,
    G.anchoredForm_apply 0 0 (p := (x, τ)) hτ, G.lift.vecs_eq_map_slotVec
      (p := (anchorPos n h t x, τ)) hτ, G.vecs_eq_map_slotVec (p := (x, τ)) hτ, map_smul,
    map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  · simp only [he, planeWave, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, relabel_ι]
    exact congrArg _ (slotVec_last G x τ i)

theorem zFactor_last (G : Graph (n+1) m) (q : Fin k → Fin m × Fin h) (x : Positions n h t)
    (τ : Times m) : G.lift.zFactor q (anchorPos n h t x, τ) = G.zFactor q (x, τ) := by
  have he (e : Fin m) : G.lift.anchoredEdgeMap e (anchorPos n h t x, τ) =
      G.anchoredEdgeMap e (x, τ) := by
    rw [G.lift_anchoredEdgeMap]
    rfl
  simp only [zFactor, he]

end Anchored

end HTProof.Graph.Defect.Intrinsic
end
