module

public import HTProof.Universal.GraphMarkedDiagonal
public import HTProof.Universal.GraphVertexPerm

/-!
# Vertex permutations on a marked box slice

Layer U, statement U8(d). Reordering the vertices to put a colliding
vertex last preserves admissibility of the test, and costs exactly the
usual vertex sign for every shift coefficient and every positive slice.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} (π : Equiv.Perm (Fin n))
  {f : Form (Fin n → Space H T) (PosDir n H T)}

theorem permForm_eq_partialJet (f : Form (Fin n → Space H T) (PosDir n H T)) :
    permForm π f = partialJet π [] f := by
  let σ : Equiv.Perm (PosDir n H T) :=
    ⟨permPosDir π, permPosDir π.symm, fun j => by simp [permPosDir],
      fun j => by simp [permPosDir]⟩
  have he : Grassmann.relabel (permPosDir π) = partialPull (H := H) (T := T) π := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
    change Grassmann.relabel (⇑σ) (Grassmann.θ j) = partialPull π (Grassmann.θ j)
    rw [Grassmann.relabel_θ, partialPull_θ]
    rfl
  funext x
  rw [permForm, he, partialJet]
  simp only [positionWord, List.foldl_nil, Form.coeff, ← map_smul, ← map_sum,
    Grassmann.coeff, Module.Basis.coord_apply, Module.Basis.sum_repr]
  rfl

theorem IsTestData.permForm (hf : IsTestData f) : IsTestData (HTProof.permForm π f) := by
  rw [permForm_eq_partialJet]
  exact hf.partialJet π []

theorem Graph.Connected.permVertices {G : Graph n m} (hg : G.Connected) :
    (G.permVertices π).Connected := by
  intro v w
  obtain ⟨v, rfl⟩ := π.surjective v
  obtain ⟨w, rfl⟩ := π.surjective w
  refine Relation.ReflTransGen.lift π ?_ v w (hg v w)
  rintro i j ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨e, Or.inr ⟨rfl, rfl⟩⟩

theorem Graph.wD_permVertices (G : Graph n m)
    (f : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permVertices π).wD (permForm π f) q t =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.wD f q t := by
  let F (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
      (x : Fin n → Space H T) := fibreMap n m H T
    ((∏ i, -yCoord (q i).2 (G.edgeMap (q i).1 (x, t))) • G.testForm a 0 (x, t))
  have hpt (x : Fin n → Space H T) : F (G.permVertices π) (permForm π f) x =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) • F G f (fun v => x (π v)) := by
    have hprod := prod_propagatorAlong_permPos (fun e => G.edgeMap (H := H) (T := T) e)
      (fun e p => rfl) 0 π (p := (x, t)) ht
    have hform : (G.permVertices π).testForm (permForm π f) 0 (x, t) =
        Grassmann.relabel (permDirV π) (G.testForm f 0 (permPos π (x, t))) := by
      simp only [Graph.testForm, Pi.mul_apply]
      rw [map_mul (Grassmann.relabel (permDirV π)), ← posEmbed_relabel]
      exact congrArg _ hprod
    unfold F
    rw [hform, map_smul, fibreMap_relabel_permDirV, map_smul, smul_comm]
    rfl
  rw [Graph.wD, fibreIntegral_eq_fibre, Graph.wD, fibreIntegral_eq_fibre]
  change Grassmann.integral volume (F (G.permVertices π) (permForm π f)) = _
  rw [funext hpt, Grassmann.integral_const_smul, integral_comp_perm π (F G f)]
  rfl

theorem Graph.fixedExterior_permVertices (G : Graph n (m + 1))
    (f : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H)
    {E : Finset (Fin (m + 1))} {τ : ↥(Eᶜ) → ℝ} {L : ℝ}
    (hL : 0 < L) (hτ : ∀ j, 0 < τ j) :
    (G.permVertices π).fixedExterior (permForm π f) q E τ L =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * G.fixedExterior f q E τ L := by
  rw [Graph.fixedExterior, Graph.fixedExterior, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_iff' (measurableSet_region _ _)).mpr
    (.of_forall fun u hu => ?_))
  dsimp only
  rw [G.wD_permVertices π f q (Graph.collisionTimes_pos e hL hτ hu), mul_smul_comm, map_smul,
    smul_eq_mul, mul_left_comm]

end HTProof
