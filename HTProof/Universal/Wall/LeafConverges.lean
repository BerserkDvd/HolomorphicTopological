module

public import HTProof.Universal.Wall.JumpKernels
public import HTProof.Universal.Wall.LeafValue
public import HTProof.Universal.Wall.WickRegular

/-!
# Convergence with powers of the jump

Layer U, for statement D13 of `SPEC.md`. Let `G` be a connected graph with any number of vertices on
the wall and with at least one vertex in the bulk. The kernels of its value and of its upper faces
are regular also with any powers of the functions `jump L u` of the heights `u` of the vertices
(`value_jumpRegular`, `face_jumpRegular`). So with these functions in the test form all integrals
converge absolutely, for the value, for the upper faces and for the term with the differential
(`JumpRegular.jump`, `JumpRegular.jump_d`).

There is no new estimate. The function `jump L u` of the height of the vertex `v` comes from a leaf
at `v`, integrated over the wall and over the time of its edge (`LeafValue.lean`). So, by induction
on the number of these functions, the integrals over the positions for the graph with a leaf have
an integrable bound. Integrated over the time of the leaf, this is an integrable bound for the old
graph (`Regular.of_leaf`). The case without functions of leaves is `WickRegular.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Graph.Defect Graph.Defect.Intrinsic Graph.Defect.Intrinsic.WallLeaf
open scoped Classical

attribute [local instance] Graph.Defect.Intrinsic.jointBorel

variable {n N h t : ℕ} {D : Finset (Fin n)} {L : ℝ} (hL : 0 < L)
include hL

/-- **From a graph with a leaf to the graph without it.** Let `K` be a kernel for the vertices `D`
on the wall and `K'` a kernel for one more vertex on the wall and one more time. Let the integral
over the positions for `K` be a multiple of the one for `K'`, integrated over the first time. If
`K'` is regular, then so is `K`. -/
theorem Regular.of_leaf
    {K : Times N → JointSpace n Dᶜ.card h t 0 1 → Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ}
    {K' : Times (N+1) → JointSpace (n+1) (leafMarks D)ᶜ.card h t 0 1 →
      Grassmann (PosDir (n+1) (h+0) (t+1)) →ₗ[ℂ] ℂ}
    (hK : Regular L (merge (leafMarks D) h t 0 1) K') (c : ℂ)
    (hi : ∀ {a}, IsTestData a → ∀ x ∈ cube N L,
      (Integrable fun z => K x z (a (merge D h t 0 1 z))) ∧
      positionIntegral (merge D h t 0 1) K a x = c * ∫ s in Set.Ioc 0 L,
        positionIntegral (merge (leafMarks D) h t 0 1) K' (leafForm a) (Fin.cons s x)) :
    Regular L (merge D h t 0 1) K := by
  obtain ⟨s, hs, hb⟩ := hK.bound
  refine .of_eq hs (splitPositions_merge D) fun ha => ⟨c, _, hi ha,
    (cube_cons (hK.integrates (leafForm_test ha)).times).1, ?_⟩
  obtain ⟨C, hC⟩ := hb (leafForm_test ha)
  exact bound_cons hL hs hC

namespace Graph.Defect.Intrinsic

omit hL in
/-- For positive numbers of leaves one of them can be taken away. -/
theorem exists_leaf {k : ℕ → ℕ} {M : ℕ} (hk : ∑ w : Fin n, k w = M+1) : ∃ v : Fin n, k v ≠ 0 ∧
    ∑ w : Fin (n+1), shiftLeaves (lessLeaves k v) w = M := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, k v ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero fun w _ => h w] at hk
    exact Nat.succ_ne_zero M hk.symm
  exact ⟨v, hv, Nat.succ_injective ((sum_lessLeaves hv).trans hk)⟩

variable {m l : ℕ}

/-- **The kernel of the value is regular with all powers of the jump.** -/
theorem value_jumpRegular {G : Graph n m} {E : Finset (Fin m)} (u : Fin l → Fin m × Fin (h+0))
    (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (hu : Dᶜ.Nonempty) :
    JumpRegular L (merge D h t 0 1) (wickKernel D G u (propagatorPart D G E h t 0 1)) := by
  intro k
  induction hk : ∑ w : Fin n, k w generalizing n m l k with
  | zero =>
    rw [jumpKernel_none fun w => Finset.sum_eq_zero_iff.mp hk w (Finset.mem_univ w)]
    exact value_regular hL u hg hE hu
  | succ M ih =>
    obtain ⟨v, hv, h1⟩ := exists_leaf hk
    refine .of_leaf hL (ih (leafWords [] u) (hg.withLeaf v) (leafEdges_allowed hE v)
      (leafMarks_compl hu) _ h1) (leafSign h t) fun {a} ha x hx => ?_
    have h2 (j : ℕ → ℕ) := integrable_jump (p := merge D h t 0 1) hL
      (K := wickKernel D G u (propagatorPart D G E h t 0 1))
        (wickDensity_integrable hg hE ha (cube_pos hx)).1 j
    refine ⟨by simpa only [jumpKernel_apply] using h2 k, ?_⟩
    have h3 := fixedValue_leaf (v := v) (l := []) hL hx (h2 (lessLeaves k v))
    rw [ite_eq_left rfl, one_mul, ← jumpMap_more, moreLeaves_less hv, ← jumpMap_leaf] at h3
    simp only [positionIntegral, jumpKernel_apply]
    refine Eq.trans ?_ (congrArg (leafSign h t * ·) h3.symm)
    rw [← mul_assoc, leafSign_mul_self, one_mul]
    rfl

/-- **The kernel of an upper face is regular with all powers of the jump.** -/
theorem face_jumpRegular {G : Graph n (m+1)} {E : Finset (Fin (m+1))}
    (u : Fin l → Fin (m+1) × Fin (h+0)) (hg : G.Connected) (hE : E ⊆ G.edgeSet D)
    (hu : Dᶜ.Nonempty) (e : Fin (m+1)) :
    JumpRegular L (merge D h t 0 1) fun x => wickKernel D G u (facePart D G E h t 0 1 e)
      (Fin.insertNth (α := fun _ => ℝ) e L x) := by
  intro k
  induction hk : ∑ w : Fin n, k w generalizing n m l k with
  | zero =>
    rw [jumpKernel_none fun w => Finset.sum_eq_zero_iff.mp hk w (Finset.mem_univ w)]
    exact face_regular hL u hg hE hu e
  | succ M ih =>
    obtain ⟨v, hv, h1⟩ := exists_leaf hk
    refine .of_leaf hL (ih (leafWords [] u) (hg.withLeaf v) (leafEdges_allowed hE v)
      (leafMarks_compl hu) e.succ _ h1) (leafSign h t) fun {a} ha x hx => ?_
    have h2 (j : ℕ → ℕ) := integrable_jump (p := merge D h t 0 1) hL
      (K := fun x => wickKernel D G u (facePart D G E h t 0 1 e)
        (Fin.insertNth (α := fun _ => ℝ) e L x))
          ((wickDensity_integrable hg hE ha (insertNth_pos e hL (cube_pos hx))).2 e) j
    refine ⟨by simpa only [jumpKernel_apply] using h2 k, ?_⟩
    have h3 := fixedFace_leaf (v := v) (l := []) hL hx (h2 (lessLeaves k v))
    rw [ite_eq_left rfl, one_mul, ← jumpMap_more, moreLeaves_less hv, ← jumpMap_leaf] at h3
    simp only [positionIntegral, jumpKernel_apply]
    refine Eq.trans ?_ (congrArg (leafSign h t * ·) h3.symm)
    rw [← mul_assoc, leafSign_mul_self, one_mul]
    rfl

end Graph.Defect.Intrinsic
end HTProof
end
