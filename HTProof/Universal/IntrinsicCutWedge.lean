module

public import HTProof.Universal.DefectCutWedge
public import HTProof.Universal.IntrinsicExteriorTest

/-!
# The exterior test form at the volume form of the relative positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph with defect edges. The test form times the propagators outside the induced graph `G[C]` is
called the exterior test form. It is a linear functional on the forms of `G[C]` (`externalTest`).
Its value at the volume form `relativeVolume` of the relative positions and the times of `G[C]` is,
up to a sign and the factors of the derivatives in the shifts, a top coefficient for the contracted
graph: that of the same product after the differentials of the positions of the vertices in `C` have
been identified (`cut_external`). This is an identity at every point.

The sign `cutSign` depends on the degrees of the propagators, which are `h+t` for a defect edge and
`h+r+t+s` for a bulk edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

/-- The degree of the product of the propagators outside `G[C]`: `h+t` for each defect edge and
`h+r+t+s` for each bulk edge. -/
def wedgeDegree (h t r s : ℕ) :=
  ((spectatorsList G C).map (edgeDegree E h t r s)).sum

/-- The product of the propagators outside `G[C]` is a multiple of a product of `wedgeDegree`
one-forms. -/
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

/-- The sign of moving the volume form of the relative positions past the propagators outside
`G[C]`. -/
theorem volume_move {q : X n m h t r s} :
    cutVolume D G C h t r s * outside D G E C q =
      (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
        Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G E C h t r s) •
        (outside D G E C q * cutVolume D G C h t r s) := by
  obtain ⟨c,l,hl,he⟩ := outside_wedge D G E C q
  rw [he,mul_smul_comm,smul_mul_assoc,smul_comm,pow_mul,← hl,pow_add]
  exact congrArg (c • ·) (mul_prod_ι_of_involute _ _ (by
    rw [cutVolume,involute_map,relative_graded,map_smul]) l)

/-- Let `x` be a form which is multiplied by the propagators outside `G[C]`. If `x` is replaced by
its image under the involution which multiplies a form of degree `k` by `(-1)^k`, the top
coefficient for the contracted graph is multiplied by `(-1)^(N+w)`. Here `N` is the number of the
differentials of the contracted graph, and `w` is `wedgeDegree`. -/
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

/-- The sign in `cut_external`. It is the product of the sign of the order of the edges, those of
moving the forms of `G[C]` past the other propagators, and those of the order of the differentials
before and after the contraction. -/
def cutSign (h t r s : ℕ) : ℂ :=
  edgeSign G E C h t r s *
    (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
      Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G E C h t r s) *
    afterSign D G C h t r s * beforeSign D G C h t r s *
    (-1 : ℂ)^Fintype.card (Root (innerMarks D C) h t r s) *
    (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
      wedgeDegree G E C h t r s)

/-- **The exterior test form at the volume form of the relative positions** is a top coefficient for
the contracted graph, up to the sign `cutSign`. -/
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
