module

public import HTProof.Universal.GraphCollisionDirections
public import HTProof.Universal.GraphCollisionOrder
public import HTProof.Universal.GraphCollisionPerm

/-!
# Restoring the vertex order in a restricted jet

Layer U, statement U8(d). Commuting holomorphic derivatives through
a permutation identifies the jets before any odd coefficients are
integrated. The section of the contraction uses the last inner vertex.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Grassmann

variable {n m s a H T r : ℕ}

theorem wirt_reorder (π : Equiv.Perm (Fin n)) {f : (Fin n → Space H T) → ℂ}
    (hf : BoundedDerivs f) (v : Fin n) (i : Fin H) :
    wirt v i (fun x => f (x ∘ π)) = fun x => wirt (π.symm v) i f (x ∘ π) := by
  let A : (Fin n → Space H T) →L[ℝ] (Fin n → Space H T) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (π j)
  have hv (p : Space H T) : A (Pi.single v p) = Pi.single (π.symm v) p := by
    funext j
    change (Pi.single v p : Fin n → Space H T) (π j) = _
    simp only [Pi.single_apply, ← π.eq_symm_apply]
  funext x
  change wirt v i (f ∘ A) x = wirt (π.symm v) i f (A x)
  rw [wirt, wirt, fderiv_comp x ((hf.1.differentiable (by simp)) (A x))
    (A.differentiableAt), A.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hv]

theorem wirtWord_reorder (π : Equiv.Perm (Fin (n + 1))) {f : (Fin (n + 1) → Space H T) → ℂ}
    (hf : BoundedDerivs f) (l : List (Fin n × Fin H)) :
    wirtWord l (fun x => f (x ∘ π)) =
      fun x => positionWord (l.map fun i => (π.symm i.1.castSucc,i.2)) f (x ∘ π) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hd : BoundedDerivs (wirt (π.symm i.1.castSucc) i.2 f) := by
      rw [wirt_eq]
      exact hf.frameDeriv _ _
    simp only [wirtWord, positionWord, List.map_cons, List.foldl_cons, wirt_reorder π hf]
    exact ih hd

theorem bounded_pull_coeff {f : Form (Fin n → Space H T) (PosDir n H T)}
    (hf : IsTestData f) (ρ : Fin n → Fin r) (J : Finset (PosDir r H T)) :
    BoundedDerivs (fun x => coeff J (partialPull ρ (f x))) := by
  have he : (fun x => coeff J (partialPull ρ (f x))) = fun x =>
      ∑ I, coeff J (partialPull ρ (monomial I)) * Form.coeff I f x := by
    funext x
    conv_lhs => rw [Form.eq_sum_coeff f x]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun I _ => mul_comm _ _
  rw [he]
  exact BoundedDerivs.sum _ _ fun I _ =>
    (show BoundedDerivs (Form.coeff I f) from ⟨hf.1 I,hf.2.1 I⟩).const_mul _

namespace Graph

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)

theorem vertexOrder_section (hC : C.Nonempty) (v : Fin (Cᶜ.card + 1)) :
    vertexOrder C hc (sectionVertex C (C.max' hC) v) =
      (G.collisionSplit C hc he).quotVertex v := by
  induction v using Fin.lastCases with
  | last =>
    rw [Split.quotVertex_last, sectionVertex, Fin.lastCases_last]
    change orderVertex C hc _ = _
    rw [orderVertex, dite_eq_left (C.max'_mem hC)]
    have h : (C.orderIsoOfFin hc).symm ⟨C.max' hC, C.max'_mem hC⟩ = Fin.last s := by
      apply le_antisymm (Fin.le_last _)
      rw [← (C.orderIsoOfFin hc).le_iff_le, OrderIso.apply_symm_apply]
      exact C.le_max' _ ((C.orderIsoOfFin hc) (Fin.last s)).prop
    rw [h, Fin.lastCases_last]
  | cast i =>
    rw [Split.quotVertex_cast, sectionVertex, Fin.lastCases_castSucc]
    change orderVertex C hc _ = _
    rw [orderVertex, dite_eq_right (Finset.mem_compl.mp (outerVertex C i).prop)]
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
    rfl

theorem permForm_root (hC : C.Nonempty)
    {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
    (hr : rootTest C (C.max' hC) f = f) (x) :
    permForm (vertexOrder C hc) f x =
      partialPull (G.collisionSplit C hc he).quotVertex
        (partialPull (collapse C) (f (x ∘ vertexOrder C hc))) := by
  let π := vertexOrder C hc
  let ρ := sectionVertex C (C.max' hC)
  have heq : (partialPull (H := H) (T := T) π).comp (partialPull ρ) =
      partialPull (G.collisionSplit C hc he).quotVertex := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change partialPull π (partialPull ρ (θ j)) = partialPull _ (θ j)
    rw [partialPull_θ, partialPull_θ, partialPull_θ]
    simp [π, ρ, G.vertexOrder_section C hc he hC]
  have h : permForm π f x = partialPull π (f (x ∘ π)) := by
    rw [permForm_eq_partialJet, partialJet]
    simp only [positionWord, List.foldl_nil, Form.coeff, ← map_smul, ← map_sum,
      Grassmann.coeff, Module.Basis.coord_apply, Module.Basis.sum_repr]
  rw [h, ← heq, AlgHom.comp_apply]
  congr 1
  have hf := congrFun hr (x ∘ π)
  rw [rootTest, identify_eq_pull, AlgHom.comp_apply] at hf
  exact hf.symm

end Graph

end HTProof
