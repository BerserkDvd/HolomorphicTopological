module

public import HTProof.Universal.GraphCollisionMomentum
public import HTProof.Universal.GraphCollisionTrace

/-!
# The quotient insertion as a linear functional on the inner symbol

Layer U, statement U8(d). Expand any polynomial in position and shift
variables on the original graph. The resulting functional gives exactly
the prescribed quotient density. In particular the right hand side of
the insertion formula also has a representation on the inner unit faces.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology MvPolynomial

variable {n m s a H T k : ℕ}

section Dual

variable (G : Graph n m) (C : Finset (Fin n))
  (f : Form (Fin n → Space H T) (PosDir n H T))
  (q : Fin k → Fin m × Fin H) (τ : ↥((G.edgeSet C)ᶜ) → ℝ)

/-- Action of one word at fixed exterior times, with the original
exterior letters prepended to the differentiated shifts. -/
noncomputable def quotientWord (l : List (G.InsertionVar C H)) : ℂ :=
  Grassmann.coeff Finset.univ ((G.contract C).wD
    (partialJet (collapse C) (l.filterMap Sum.getLeft?) f)
    (G.outerWord C q ++ l.filterMap Sum.getRight?).get (fun j => τ (G.outerEdge C j)))

noncomputable def quotientDual : Module.Dual ℂ (MvPolynomial (G.InsertionVar C H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d => G.quotientWord C f q τ (Finsupp.toMultiset d).toList

theorem quotientDual_monomial (d : G.InsertionVar C H →₀ ℕ) (z : ℂ) :
    G.quotientDual C f q τ (monomial d z) =
      z * G.quotientWord C f q τ (Finsupp.toMultiset d).toList := by
  have hz : monomial d z = z • monomial d (1 : ℂ) := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hz, map_smul, smul_eq_mul]
  exact congrArg (z * ·) (Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ
    (fun d => G.quotientWord C f q τ (Finsupp.toMultiset d).toList) d)

theorem quotientDensity_expand (hf : IsTestData f) (sign : ℂ)
    (P : MvPolynomial (G.InsertionVar C H) ℂ) :
    G.quotientDensity C ((expandOperator P).map (G.applyOperatorWord C hf q sign)) τ =
      sign * G.quotientDual C f q τ P := by
  classical
  unfold quotientDensity insertionDensity expandOperator
  rw [List.map_map, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [G.quotientDual_monomial C f q τ, ← mul_assoc]
  rfl

theorem quotientDensity_insertion (hf : IsTestData f) (sign : ℂ) :
    G.quotientDensity C (G.insertion C hf q sign) τ =
      sign * G.quotientDual C f q τ (G.insertionPoly C T q) :=
  G.quotientDensity_expand C f q τ hf sign _

end Dual

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The right hand side on a single marked inner unit face. -/
noncomputable def insertionFace
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (τ : ↥((G.edgeSet C)ᶜ) → ℝ) :=
  (G.collisionSplit C hc he).netFace T (G.innerWordOfCard C he q).get
    ((G.quotientDual C f q τ).comp (rename (Split.restore (vertexOrder C hc))).toLinearMap)

theorem quotientDensity_integral (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hf : IsTestData f) (q : Fin k → Fin (m + 1) × Fin H) (τ : ↥((G.edgeSet C)ᶜ) → ℝ)
    (sign : ℂ) :
    (∀ e, IntegrableOn (G.insertionFace C hc he f q τ e) (timeCube a)) ∧
    G.quotientDensity C (G.insertion C hf q sign) τ =
      sign * ∑ e, ∫ p in timeCube a, G.insertionFace C hc he f q τ e p := by
  have hx := G.integral_insertionPoly C hc he hl hd q (G.quotientDual C f q τ)
  rw [G.quotientDensity_insertion C f q τ hf sign]
  simp only [insertionFace, Split.netFace_eq]
  exact ⟨hx.1, congrArg (sign * ·) hx.2.symm⟩

/-- A pointwise comparison of two finite sums of moments on the same
unit face. Both the scale limit and the inner integrations have been
removed from the comparison. -/
def FaceIdentity (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) : Prop :=
  let S := G.collisionSplit C hc he
  let π := vertexOrder C hc
  ∀ τ : ↥((G.edgeSet C)ᶜ) → ℝ, (∀ i, 0 < τ i) → ∀ e, ∀ p ∈ timeCube a,
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) *
      S.limitFace (permForm π f) q e (S.exteriorTimes (G.collisionSplit_mem C hc he) τ) p =
        G.insertionSign C (H + T) * G.insertionFace C hc he f q τ e p

theorem collisionTrace_of_faceIdentity {he' : (G.edgeSet C).Nonempty}
    (hl : (G.induced C).Laman H T) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H)
    (h : G.FaceIdentity C (G.collision_card he') (G.collision_edge_card he') f q)
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) (hτ : ∀ i, 0 < τ i) :
    G.collisionTrace f q C τ =
      G.quotientDensity C (G.insertion C hf q (G.insertionSign C (H + T))) τ := by
  rw [G.quotientDensity_integral C (G.collision_card he') (G.collision_edge_card he') hl hd hf q τ
    (G.insertionSign C (H + T)) |>.2, collisionTrace, dite_eq_left he']
  dsimp only [Split.splitTrace]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_iff' measurableSet_timeCube).mpr
    (.of_forall fun p hp => h τ hτ e p hp))

/-- **U8(d) from a finite identity at each positive time tuple.**
Only nonzero tests projected to the odd root and sparse quotients occur. -/
theorem u8d_of_faceIdentity (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H)
    (h : ∀ C, ∀ hc : C ∈ G.properLamanSets H T, (G.contract C).Sparse H T →
      ∀ hC : C.Nonempty, ∀ b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T),
        IsTestData b → rootTest C (C.max' hC) b = b → b ≠ 0 →
          G.FaceIdentity C (G.collision_card (G.mem_properLamanSets.mp hc).2.1)
            (G.collision_edge_card (G.mem_properLamanSets.mp hc).2.1) b q)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD f q ε L e ε) (𝓝[>] 0)
      (𝓝 (G.wholeTerm f q + ∑ C ∈ G.properLamanSets H T,
        (G.contract C).insertionAmplitude (G.insertion C hf q (G.insertionSign C (H + T))) L)) := by
  refine G.u8d_of_collisionTrace hg hd hf q (fun C hc hs hC b hb hr hn => ?_) hL
  exact G.collisionTrace_of_faceIdentity C (he' := (G.mem_properLamanSets.mp hc).2.1)
    (G.mem_properLamanSets.mp hc).2.2 hd hb q (h C hc hs hC b hb hr hn)

end HTProof.Graph
