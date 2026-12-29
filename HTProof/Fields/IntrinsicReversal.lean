module

public import HTProof.Fields.IntrinsicVolumePermutation

/-!
# The amplitude of a graph after the reversal of some edges

Layer F, for statement D8 of `SPEC.md`, section 7. If an edge is reversed, its form is multiplied by
`(-1)^k` with the degree `k` of the form, the dimension of the defect for a defect edge and the
dimension of the bulk for a bulk edge. Every holomorphic derivative in the shift of the edge gives
another factor `-1` (`reflectWord`). This is proved for the integrand of a graph (`source_reverse`)
and for the amplitude at the scale `L` (`volume_reverse`), when the edges in a set `S` are reversed.
The sign for the forms is `reversal E S`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 750000
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul MeasureTheory Grassmann GraphDir
variable {n m k h t r s : ℕ}
  (D : Finset (Fin n)) (B : Graph n m) (E S : Finset (Fin m)) (p : X n m h t r s)
  (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The sign for the reversal of the edges in `S`: the product over these edges of `(-1)^k`, where
`k` is the dimension of the defect for an edge in the set `E` of the defect edges and the dimension
of the bulk for the other edges. -/
def reversal (h t r s : ℕ) : ℂ :=
  ∏ i, if i ∈ S then (-1 : ℂ)^(Graph.Defect.Intrinsic.edgeDegree E h t r s i) else 1

/-- The sign is `1` or `-1`. -/
theorem reversal_sq :
    reversal E S h t r s * reversal E S h t r s = 1 := by
  rw [reversal, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · rw [← mul_pow]; simp
  · simp

/-- The defect edges still join vertices on the defect if the edges in `S` are reversed. -/
theorem reversal_allowed (ha : E ⊆ B.edgeSet D) : E ⊆ (B.orient S).edgeSet D := by
  intro i hi
  have h := (Graph.mem_edgeSet B D i).mp (ha hi)
  rw [Graph.mem_edgeSet]
  by_cases he : i ∈ S <;> simp [Graph.orient,he,h.1,h.2]

private theorem forms_neg {H T : ℕ} (φ : X n m h t r s →L[ℝ] SpaceTime H T) :
    (formsAlong (graphFrame n m (h+r) (t+s)) (negSpace.comp φ)).prod =
      Form.ofFun (fun _ => (-1 : ℂ)^(H+T)) *
        (formsAlong (graphFrame n m (h+r) (t+s)) φ).prod := by
  rw [formsAlong_negSpace,List.prod_map_neg,formsAlong_length]
  funext x
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,Form.ofFun,map_pow,map_neg,map_one]

/-- The product of the forms of all edges after the reversal of the edges in `S`. -/
theorem blocks_reverse :
    (blocks (B.orient S) E h t r s).prod p =
      reversal E S h t r s • (blocks B E h t r s).prod p := by
  have he : (fun i => (Graph.Defect.Intrinsic.block (B.orient S) E h t r s i).prod) =
      fun i => Form.ofFun (fun _ => if i ∈ S then
        (-1 : ℂ)^(Graph.Defect.Intrinsic.edgeDegree E h t r s i) else 1) *
          (Graph.Defect.Intrinsic.block B E h t r s i).prod := by
    funext i
    simp only [Graph.Defect.Intrinsic.block,Graph.orient_edgeMap,Graph.Defect.Intrinsic.edgeDegree]
    by_cases hi : i ∈ S
    · have hh : (Graph.Defect.along h t r s).comp (negSpace.comp (B.edgeMap i)) =
          negSpace.comp ((Graph.Defect.along h t r s).comp (B.edgeMap i)) := by
        ext <;> rfl
      simp only [hi,↓reduceIte,hh]
      split <;> rw [forms_neg]
    · funext x
      simp [Form.ofFun,hi]
  simp only [blocks,List.prod_flatten,List.map_ofFn,Function.comp_def,he,Form.prod_ofFn_ofFun_mul]
  simp only [Pi.mul_apply,Form.ofFun,← Algebra.smul_def,reversal]

private theorem lift_reverse : (B.orient S).lift = B.lift.orient S := by
  cases B
  unfold Graph.lift orient
  congr 1 <;> funext i <;> simp [apply_ite Fin.castSucc]

/-- The scalar factor of the integrand does not change if edges are reversed. -/
theorem weight_reverse :
    Graph.Defect.Intrinsic.weight (B.orient S) E p = Graph.Defect.Intrinsic.weight B E p := by
  rw [Graph.Defect.Intrinsic.weight,Graph.Defect.Intrinsic.weight,
    lift_reverse B S,anchoredWeight,anchoredWeight]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Graph.orient_edge]
  split
  · simpa using weightAt_negSpace (0 : Fin (h+r) → ℂ) (B.lift.anchoredEdgeMap i p)
  · rfl

/-- **The integrand of a graph after the reversal of the edges in `S`.** -/
theorem source_reverse :
    Graph.Defect.Intrinsic.source (B.orient S) E q a p =
      (reversal E S h t r s * reflectWord S q) • Graph.Defect.Intrinsic.source B E q a p := by
  have hm : Graph.Defect.Intrinsic.mult (B.orient S) E q t s p =
      reflectWord S q * Graph.Defect.Intrinsic.mult B E q t s p := by
    rw [Graph.Defect.Intrinsic.mult,Graph.Defect.Intrinsic.mult,
      lift_reverse B S,Graph.orient_zFactor]
    split <;> simp
  simp only [Graph.Defect.Intrinsic.source,Graph.Defect.Intrinsic.kernel,Pi.mul_apply,Form.ofFun,
    hm,weight_reverse B E S p,blocks_reverse B E S p,← Algebra.smul_def]
  rw [← mul_smul_comm,smul_comm]
  simp only [smul_smul,mul_assoc]

/-- **The amplitude at the scale `L` after the reversal of the edges in `S`.** -/
theorem volume_reverse (ha : E ⊆ B.edgeSet D) (L : ℝ) :
    Graph.Defect.Intrinsic.graphValue D (B.orient S) E q a L =
      (reversal E S h t r s * reflectWord S q) *
        Graph.Defect.Intrinsic.graphValue D B E q a L := by
  rw [Graph.Defect.Intrinsic.graphValue,Graph.Defect.Intrinsic.graphValue,← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ ht => ?_
  have ht' : ∀ j, 0 < τ j := fun j => (ht j (Set.mem_univ _)).1
  rw [Graph.Defect.Intrinsic.positionFibre,Graph.Defect.Intrinsic.positionFibre,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [position_top _ _ _ (reversal_allowed D B E S ha) ht',position_top _ _ _ ha ht',
    source_reverse,map_smul,smul_eq_mul]

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
