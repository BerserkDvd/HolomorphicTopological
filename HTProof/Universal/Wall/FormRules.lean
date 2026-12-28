module

public import HTProof.Analysis.FormPullback
public import HTProof.Universal.GraphVertexPerm
public import HTProof.Universal.IntrinsicDivergence
public import HTProof.Universal.IntrinsicWeightWhole
public import HTProof.Universal.Wall.LinearValues
public import HTProof.Universal.IntrinsicWeightValues

/-!
# The order of the derivatives and of the vertices

Layer U, for statement D13 of `SPEC.md`. The integrands of a graph do not depend on the
order of the holomorphic derivatives on the edges (`zFactor_perm`), and so the weight `I_Γ` does not
depend on it (`Graph.Defect.Intrinsic.relativePoly_perm`). The vector field `flow` of the upper
faces is linear in the test form (`Graph.Defect.Intrinsic.flow_sum`). The differential of a test
form in the positions of the vertices commutes with a permutation of the vertices (`d_permForm`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann
open scoped Classical

variable {n m k k' H T : ℕ}

/-- The product of the coordinates of the edges depends only on the list of the derivatives. -/
theorem zFactor_perm (G : Graph n m) {q : Fin k → Fin m × Fin H} {q' : Fin k' → Fin m × Fin H}
    (hq : (List.ofFn q).Perm (List.ofFn q')) (p : GraphSpace n m H T) :
    G.lift.zFactor q p = G.lift.zFactor q' p := by
  have h1 {k : ℕ} (q : Fin k → Fin m × Fin H) : G.lift.zFactor q p =
      ((List.ofFn q).map fun x => -yCoord x.2 (G.lift.anchoredEdgeMap x.1 p)).prod := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h1, h1, (hq.map _).prod_eq]

/-- The differential of a form commutes with a permutation of the vertices. -/
theorem d_permForm (π : Equiv.Perm (Fin n)) {a : TestForm n H T} (ha : IsTestData a) :
    Form.d (posFrame n H T) (permForm π a) = permForm π (Form.d (posFrame n H T) a) := by
  let K : (Fin n → Space H T) →L[ℝ] (Fin n → Space H T) :=
    ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (π v)
  let e : PosDir n H T ↪ PosDir n H T := ⟨permPosDir π, fun i j hij => by
    have h1 := congrArg ofLex hij
    simp only [permPosDir, ofLex_toLex, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
    exact ofLex.injective (Prod.ext h1.1 h1.2)⟩
  have hs (v : Fin n) (w : Space H T) :
      (fun u => (Pi.single v w : Fin n → Space H T) (π u)) = Pi.single (π.symm v) w := by
    funext u
    by_cases hu : u = π.symm v
    · simp [hu]
    · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne fun h => hu ((Equiv.eq_symm_apply π).mpr h)]
  -- the differential of a sum of forms
  have h1 (η : Finset (PosDir n H T) → TestForm n H T) (x : Fin n → Space H T)
      (hη : ∀ I, Form.DiffAt (η I) x) : Form.d (posFrame n H T) (fun y => ∑ I, η I y) x =
        ∑ I, Form.d (posFrame n H T) (η I) x := by
    simpa using Form.d_sum_linear (posFrame n H T) η hη (fun _ => LinearMap.id) 1
      fun _ _ _ => by simp
  have h2 (I) (x) : DifferentiableAt ℝ (Form.coeff I a) (K x) :=
    (ha.1 I).differentiable (by simp) (K x)
  funext x
  have h3 : permForm π a = fun y => ∑ I, relabel e (Form.coeff I a (K y) • monomial I) := by
    funext y
    rw [← map_sum, ← Form.eq_sum_coeff a (K y)]
    rfl
  have h4 (I) : Form.DiffAt (fun y => relabel e (Form.coeff I a (K y) • monomial I)) x := by
    simp only [map_smul]
    exact Form.diffAt_smul_const _ ((h2 I x).comp x K.differentiableAt)
  rw [h3, h1 _ x h4, permForm]
  change _ = relabel e (Form.d (posFrame n H T) a (K x))
  conv_rhs => rw [show a = fun y => ∑ I, Form.coeff I a y • monomial I from
    funext (Form.eq_sum_coeff a)]
  rw [h1 _ (K x) fun I => Form.diffAt_smul_const _ (h2 I x), map_sum]
  exact Finset.sum_congr rfl fun I _ =>
    Form.d_relabel (posFrame n H T) (posFrame n H T) K e (fun c => ⟨hs _ _, hs _ _⟩) (h2 I x) _

end HTProof

namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory
open scoped Classical

variable {n m k k' h t r s : ℕ}

theorem flow_perm (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    {q : Fin k → Fin m × Fin (h+r)} {q' : Fin k' → Fin m × Fin (h+r)}
    (hq : (List.ofFn q).Perm (List.ofFn q')) (a : TestForm n (h+r) (t+s)) :
    flow D G E q a = flow D G E q' a := by
  have h1 {k : ℕ} (q : Fin k → Fin m × Fin (h+r)) : Good (h := h) E q ↔
      ∀ x ∈ List.ofFn q, x.1 ∈ E → x.2.val < h := by
    simp only [Good, List.forall_mem_ofFn_iff]
  have h2 : Good (h := h) E q ↔ Good (h := h) E q' := by
    rw [h1, h1]
    exact forall_congr' fun x => by rw [hq.mem_iff]
  funext e τ
  simp only [flow, Graph.Defect.Intrinsic.field, Graph.Defect.Intrinsic.source,
    Graph.Defect.Intrinsic.kernel, mult, zFactor_perm G hq, h2]

attribute [local instance] jointBorel jointHaar in
/-- The vector field of the upper faces is linear in the test form. -/
theorem flow_sum (D : Finset (Fin n)) {G : Graph n m} (hg : G.Connected) (E : Finset (Fin m))
    (q : Fin k → Fin m × Fin (h+r)) {ι : Type} (S : Finset ι) (c : ι → ℂ)
    {a : ι → TestForm n (h+r) (t+s)} (ha : ∀ i, IsTestData (a i)) (e : Fin m) {τ : Fin m → ℝ}
    (hτ : ∀ i, 0 < τ i) : flow D G E q (∑ i ∈ S, c i • a i) e τ =
      ∑ i ∈ S, c i * flow D G E q (a i) e τ := by
  simp only [flow, ← integral_const_mul]
  rw [← integral_finsetSum S fun i _ =>
    ((dominated D E q hg (ha i) hτ (GraphDir.time e)).integrable.const_mul (c i))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Graph.Defect.Intrinsic.field, Graph.Defect.Intrinsic.source, Finset.sum_apply,
    Pi.smul_apply, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, smul_eq_mul]

/-- **The weight does not depend on the order of the derivatives** in the shifts of the edges. -/
theorem relativePoly_perm {D : Finset (Fin (n+1))} {Γ : Graph (n+1) m} (hg : Γ.Connected)
    (hd : D.Nonempty) (hu : Dᶜ.Nonempty) {u : Fin k → Fin m × Fin (h+r)}
    {u' : Fin k' → Fin m × Fin (h+r)} (huu : (List.ofFn u).Perm (List.ofFn u')) :
    relativePoly D Γ u t s = relativePoly D Γ u' t s := by
  cases m with
  | zero =>
    obtain rfl : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => exact (u 0).1.elim0
    obtain rfl : k' = 0 := by simpa using huu.length_eq.symm
    rw [Subsingleton.elim u u']
  | succ m =>
    refine MvPolynomial.funext fun lam => ?_
    refine (eval_relativePoly D Γ hg hd hu u fun i a => lam (i, a)).trans
      (Eq.trans ?_ (eval_relativePoly D Γ hg hd hu u' fun i a => lam (i, a)).symm)
    simp only [relativeWeight, relativeOmega, zFactor_perm Γ huu]

end HTProof.Graph.Defect.Intrinsic
end
