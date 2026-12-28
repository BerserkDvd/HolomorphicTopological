module

public import HTProof.Universal.IntrinsicCanonical

/-!
# Evaluation of the two-species wedge on the relative volume

Section 7, U8(d). This computation is pointwise, before taking
derivatives or restricting the even positions to the diagonal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

def wedgeDegree (h t r s : ℕ) :=
  ((spectatorsList G C).map (edgeDegree E h t r s)).sum

theorem outside_wedge (q : X n m h t r s) :
    ∃ (c : ℂ) (l : List (Dir D m h t r s → ℂ)), l.length = wedgeDegree G E C h t r s ∧
      outside D G E C q = c • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  refine ⟨correction G E C t s * weights G q.2 (spectatorsList G C) q.1,
    (spectatorsList G C).flatMap (vectors D G E q),?_,(outside_vectors D G E C q.1).trans ?_⟩
  · have he (e) : (vectors D G E q e).length = edgeDegree E h t r s e := by
      unfold vectors edgeDegree
      split <;> rw [vecsAlong_length]
    simp only [List.length_flatMap,he,wedgeDegree]
  · unfold exteriorVectors
    congr 1
    induction spectatorsList G C with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih]

private theorem move_wedge {I : Type} (z : Grassmann I) (a : ℂ)
    (hz : involute z = a • z) (l : List (I → ℂ)) :
    z * (l.map (ExteriorAlgebra.ι ℂ)).prod =
      a^l.length • ((l.map (ExteriorAlgebra.ι ℂ)).prod * z) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have he := ι_mul v (involute z)
    rw [involute_sq,hz,mul_smul_comm] at he
    rw [List.map_cons,List.prod_cons,← mul_assoc,← he,smul_mul_assoc,mul_assoc,ih,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ',mul_assoc]

theorem volume_move {q : X n m h t r s} :
    cutVolume D G C h t r s * outside D G E C q =
      (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
        Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G E C h t r s) •
        (outside D G E C q * cutVolume D G C h t r s) := by
  obtain ⟨c,l,hl,he⟩ := outside_wedge D G E C q
  rw [he,mul_smul_comm,smul_mul_assoc,smul_comm,pow_mul,← hl,pow_add]
  exact congrArg (c • ·) (move_wedge _ _ (by
    rw [cutVolume,involute_map,relative_graded,map_smul]) l)

theorem wedge_flip {q : X n m h t r s} (x : Grassmann (Dir D m h t r s)) :
    coeff Finset.univ (cutPull D G C h t r s (involute x * outside D G E C q)) =
      (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
        wedgeDegree G E C h t r s) *
        coeff Finset.univ (cutPull D G C h t r s (x * outside D G E C q)) := by
  obtain ⟨c,l,hl,he⟩ := outside_wedge D G E C q
  have hi : involute (outside D G E C q) = (-1 : ℂ)^wedgeDegree G E C h t r s • outside D G E C q := by
    rw [he,map_smul,involute_prod,hl,smul_comm]
  rw [← involute_sq (outside D G E C q)] -- on both sides
  conv_rhs => rw [involute_sq]
  rw [← map_mul,cutPull,← involute_map,involute_top,hi,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,pow_add,mul_assoc]

def cutSign (h t r s : ℕ) : ℂ :=
  edgeSign G E C h t r s *
    (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
      Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G E C h t r s) *
    afterSign D G C h t r s * beforeSign D G C h t r s *
    (-1 : ℂ)^Fintype.card (Root (innerMarks D C) h t r s) *
    (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
      wedgeDegree G E C h t r s)

theorem cut_external {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : Grassmann (PosDir n (h+r) (t+s))) {q : X n m h t r s} :
    externalTest D G E C u a q (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) =
      cutSign D G E C h t r s * outsideShift G C u q *
        coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
          (partialPull (collapse C) a) * cutPull D G C h t r s (outside D G E C q)) := by
  have he := cut_top D G C (involute (pullForm D m h t r s a) * outside D G E C q)
  have hh := congrArg (afterSign D G C h t r s * ·) he
  rw [← mul_assoc,after_sq,one_mul,wedge_flip D G E C (q := q),map_mul (cutPull D G C h t r s),cut_pullForm] at hh
  simp only [externalTest,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,smul_eq_mul]
  rw [mul_assoc (involute _),← cutVolume,volume_move D G E C (q := q),mul_smul_comm,map_smul,smul_eq_mul,
    ← mul_assoc (involute _),cutVolume,hh,cutSign]
  ring

end HTProof.Graph.Defect.Intrinsic
end
