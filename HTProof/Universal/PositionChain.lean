module

public import HTProof.Universal.GraphMarkedDiagonal
public import HTProof.Universal.SingleVertex

/-!
# Differentiation after identifying positions

Layer U, for D3. A derivative at one vertex acts once on
each of its surviving arguments, including when other vertices
have none. The odd generators are pulled back in the same order.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Complex MeasureTheory

variable {k n r H T : ℕ}

theorem wirt_positions (ρ : Fin k → Fin n) (v : Fin n) (a : Fin H)
    {f : (Fin k → Space H T) → ℂ} (hf : BoundedDerivs f) (x : Fin n → Space H T) :
    wirt v a (fun y => f (y ∘ ρ)) x =
      ∑ i ∈ Finset.univ.filter (fun i => ρ i = v), wirt i a f (x ∘ ρ) := by
  let A : (Fin n → Space H T) →L[ℝ] (Fin k → Space H T) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ρ i)
  have he (z : Space H T) : A (Pi.single v z) =
      ∑ i ∈ Finset.univ.filter (fun i => ρ i = v), Pi.single i z := by
    funext j
    change (Pi.single v z : Fin n → Space H T) (ρ j) = _
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  have h := fderiv_comp x (hf.1.differentiable (by simp) (A x)) A.differentiableAt
  rw [A.fderiv] at h
  change wirt v a (f ∘ A) x = _
  simp only [wirt,h,ContinuousLinearMap.comp_apply,he,map_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_div]
  rfl

theorem partialPull_comp (ρ : Fin k → Fin n) (π : Fin n → Fin r)
    (x : Grassmann (PosDir k H T)) :
    partialPull π (partialPull ρ x) = partialPull (π ∘ ρ) x := by
  have h : (partialPull (H := H) (T := T) π).comp (partialPull ρ) =
      partialPull (π ∘ ρ) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change partialPull π (partialPull ρ (Grassmann.θ j)) = partialPull _ (Grassmann.θ j)
    rw [partialPull_θ,partialPull_θ,partialPull_θ]
    rfl
  exact DFunLike.congr_fun h x

theorem partialJet_nil (ρ : Fin k → Fin n) (a : TestForm k H T) (x) :
    partialJet ρ [] a x = partialPull ρ (a (x ∘ ρ)) := by
  conv_rhs => rw [Form.eq_sum_coeff a (x ∘ ρ)]
  simp only [map_sum,map_smul]
  rfl

theorem partialJet_twice (ρ : Fin k → Fin n) (π : Fin n → Fin r)
    (l : List (Fin k × Fin H)) (a : TestForm k H T) :
    partialJet π [] (partialJet ρ l a) = partialJet (π ∘ ρ) l a := by
  funext x
  rw [partialJet_nil]
  simp only [partialJet, map_sum, map_smul, partialPull_comp]
  rfl

variable {a : TestForm k H T} (ha : IsTestData a) (ρ : Fin k → Fin n)
  (l : List (Fin k × Fin H))

include ha in
theorem partialJet_wirt (v : Fin n) (j : Fin H) (I) :
    wirt v j (Form.coeff I (partialJet ρ l a)) =
      fun x => ∑ i ∈ Finset.univ.filter (fun i => ρ i = v),
        Form.coeff I (partialJet ρ (l ++ [(i,j)]) a) x := by
  let f := fun y => Grassmann.coeff I (partialPull ρ (a y))
  have hf : BoundedDerivs f := by
    have he : f = fun y => ∑ J, Grassmann.coeff I (partialPull ρ (Grassmann.monomial J)) *
        Form.coeff J a y := by
      funext y
      unfold f
      conv_lhs => rw [Form.eq_sum_coeff a y]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he]
    exact BoundedDerivs.sum _ _ fun J _ =>
      (show BoundedDerivs (Form.coeff J a) from ⟨ha.1 J,ha.2.1 J⟩).const_mul _
  have h (q) : Form.coeff I (partialJet ρ q a) =
      fun x => positionWord q f (x ∘ ρ) := funext fun x => coeff_partialJet ha ρ q x I
  simp only [h]
  funext x
  rw [wirt_positions ρ v j (hf.positionWord l)]
  simp only [positionWord,List.foldl_append,List.foldl_cons,List.foldl_nil]

include ha in
theorem partialJet_chain (v : Fin n) (j : Fin H) (q : List (Fin n × Fin H))
    (π : Fin n → Fin r) :
    partialJet π ((v,j)::q) (partialJet ρ l a) =
      ∑ i ∈ Finset.univ.filter (fun i => ρ i = v),
        partialJet π q (partialJet ρ (l ++ [(i,j)]) a) := by
  funext x
  rw [Finset.sum_apply]
  simp only [partialJet]
  rw [Finset.sum_comm (s := Finset.univ.filter (fun i => ρ i = v))]
  refine Finset.sum_congr rfl fun I _ => ?_
  let f := fun i => Form.coeff I (partialJet ρ (l ++ [(i,j)]) a)
  have hf (i) : BoundedDerivs (f i) :=
    ⟨(ha.partialJet ρ _).1 I, (ha.partialJet ρ _).2.1 I⟩
  have he := positionWord_sum_mul (Finset.univ.filter (fun i => ρ i = v)) f
    (fun _ => 1) hf q (x ∘ π)
  simp only [mul_one] at he
  change positionWord q (wirt v j (Form.coeff I (partialJet ρ l a))) (x ∘ π) • _ = _
  rw [partialJet_wirt ha,he,Finset.sum_smul]

end HTProof
end
