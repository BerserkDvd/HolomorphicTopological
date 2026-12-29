module

public import HTProof.Universal.DefectCutCount

/-!
# The propagators outside a subgraph at the relative volume

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ` with vertices on the defect. The test form and the propagators of the edges outside
`Γ[C]` define a linear functional on the forms of `Γ[C]`, `externalTest`. Its value at the relative
volume of `C` (`relativeVolume`) is, up to the sign `cutSign`, a top coefficient for the contracted
graph `Γ(C)`: of the test form with the differentials of the positions of the vertices in `C`
identified, times the propagators of the edges outside `Γ[C]` (`cut_external`). Both sides contain
the factor `outsideShift` of the derivatives in the shifts of these edges.

This holds at every configuration of positions, before the positions of the vertices in `C` are set
equal, and before derivatives in the positions are taken.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The product `outside` runs over the edges outside `Γ[C]` in their order. -/
theorem outside_order (q : X n m h t r s) :
    outside D G C q = ((List.finRange (G.edgeSet C)ᶜ.card).map fun i =>
      propagatorAlong (frame D m h t r s) (G.edgeMap (G.outerEdge C i)) 0 q).prod := by
  have he : ((List.finRange m).filter fun i => i ∉ G.edgeSet C) =
      ((List.finRange m).filter fun i => i ∈ (G.edgeSet C)ᶜ) := by
    simp only [Finset.mem_compl]
  rw [outside,he,sorted_filter,List.map_map]
  rfl

/-- The product of the propagators of the edges outside `Γ[C]` is a number times a product of
one-forms, `d` for each edge, where `d` is the dimension of the bulk. -/
theorem outside_wedge {q : X n m h t r s}
    (hp : ∀ i, 0 < q.2 (G.outerEdge C i)) :
    ∃ (c : ℂ) (l : List (Dir D m h t r s → ℂ)), l.length = (h+r+(t+s))*(G.edgeSet C)ᶜ.card ∧
      outside D G C q = c • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  have he := prod_propagatorAlong_apply (frame D m h t r s) (fun i => G.edgeMap (G.outerEdge C i))
    (0 : Fin (G.edgeSet C)ᶜ.card → Fin (h+r) → ℂ) (List.finRange _) (p := q) (fun i _ => hp i)
  rw [Pi.list_prod_apply,List.map_map] at he
  rw [outside_order]
  refine ⟨_,_,?_,he⟩
  simp [List.length_flatMap,vecsAlong_length,mul_comm]

/-- The relative volume of `C` as a form of the whole graph. -/
def cutVolume (h t r s : ℕ) :=
  ExteriorAlgebra.map (innerForms D G C h t r s)
    (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s)

/-- The degree of the product of the propagators of the edges outside `Γ[C]`. -/
def wedgeDegree (h t r s : ℕ) := (h+r+(t+s))*(G.edgeSet C)ᶜ.card

/-- The sign for exchanging the relative volume of `C` and the product of the propagators of the
edges outside `Γ[C]`. -/
theorem volume_move {q : X n m h t r s}
    (hp : ∀ i, 0 < q.2 (G.outerEdge C i)) :
    cutVolume D G C h t r s * outside D G C q =
      (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
        Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G C h t r s) •
        (outside D G C q * cutVolume D G C h t r s) := by
  obtain ⟨c,l,hl,he⟩ := outside_wedge D G C hp
  rw [he,mul_smul_comm,smul_mul_assoc,smul_comm,pow_mul,wedgeDegree,← hl,pow_add]
  exact congrArg (c • ·) (mul_prod_ι_of_involute _ _ (by
    rw [cutVolume,involute_map,relative_graded,map_smul]) l)

/-- Multiply a form `x` and its image `involute x` by the propagators of the edges outside `Γ[C]`.
After the contraction of `C` the two top coefficients differ by a sign. The map `involute` changes
the sign of all generators. -/
theorem wedge_flip {q : X n m h t r s}
    (hp : ∀ i, 0 < q.2 (G.outerEdge C i)) (x : Grassmann (Dir D m h t r s)) :
    coeff Finset.univ (cutPull D G C h t r s (involute x * outside D G C q)) =
      (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
        wedgeDegree G C h t r s) *
        coeff Finset.univ (cutPull D G C h t r s (x * outside D G C q)) := by
  obtain ⟨c,l,hl,he⟩ := outside_wedge D G C hp
  have hi : involute (outside D G C q) = (-1 : ℂ)^wedgeDegree G C h t r s • outside D G C q := by
    rw [he,map_smul,involute_prod,hl,smul_comm]
    rfl
  rw [← involute_sq (outside D G C q)] -- on both sides
  conv_rhs => rw [involute_sq]
  rw [← map_mul,cutPull,← involute_map,involute_top,hi,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,pow_add,mul_assoc]

/-- The sign in `cut_external`. -/
def cutSign (h t r s : ℕ) : ℂ :=
  edgeSign G C (h+r+(t+s)) *
    (-1 : ℂ)^((Fintype.card (Dir (innerMarks D C) (G.edgeSet C).card h t r s) +
      Fintype.card (Root (innerMarks D C) h t r s)) * wedgeDegree G C h t r s) *
    afterSign D G C h t r s * beforeSign D G C h t r s *
    (-1 : ℂ)^Fintype.card (Root (innerMarks D C) h t r s) *
    (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
      wedgeDegree G C h t r s)

/-- **The value of `externalTest` at the relative volume of `C`** as a top coefficient for the
contracted graph. -/
theorem cut_external {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : Grassmann (PosDir n (h+r) (t+s))) {q : X n m h t r s}
    (hp : ∀ i, 0 < q.2 (G.outerEdge C i)) :
    externalTest D G C u a q (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) =
      cutSign D G C h t r s * outsideShift G C u q *
        coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
          (partialPull (collapse C) a) * cutPull D G C h t r s (outside D G C q)) := by
  have he := cut_top D G C (involute (pullForm D m h t r s a) * outside D G C q)
  have hh := congrArg (afterSign D G C h t r s * ·) he
  rw [← mul_assoc,after_sq,one_mul,wedge_flip D G C hp,map_mul (cutPull D G C h t r s),cut_pullForm] at hh
  simp only [externalTest,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,smul_eq_mul]
  rw [mul_assoc (involute _),← cutVolume,volume_move D G C hp,mul_smul_comm,map_smul,smul_eq_mul,
    ← mul_assoc (involute _),cutVolume,hh,cutSign]
  ring

end HTProof.Graph.Defect
end
