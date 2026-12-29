module

public import HTProof.Fields.DefectFactor
public import HTProof.Universal.DefectCutAction

/-!
# Signs which depend on the number of the vertices on the defect

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). Let the bulk have the dimension
`d = h+r+t+s` and the defect the dimension `p = h+t`. In the limit of the lower faces of a graph a
set `C` of vertices is contracted to one vertex. The sign of this term in the integrals is
`Graph.Defect.insertionOrientation`. It is not the sign `geometricSign` with which the coefficient
of a matching splits into two coefficients (`graph_orientation`). The two are made equal by a sign
for each graph, which depends only on the number `a` of its vertices on the defect:

* `volumeSign`, which is `(-1)^((d-1) p a(a-1)/2)`, for the integral of the graph, and
* `faceSign`, which is `(-1)^((d-1) p a(a+1)/2)`, for the sum over its faces.

With these signs the coefficient of the term for `C` is the product of the coefficients for the
induced graph on `C` and for the contracted graph, up to the sign for moving the coefficients of the
vertices (`oriented_factor`). If `d` is odd or `p` is even, both signs are one (`ordinary_signs`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n))

/-- The sign for moving the vertices in `C` in front of the others, with the parities of the
dimensions of their planes, is the sign for moving the differentials of their positions. -/
theorem vertex_orientation :
    vertexShuffle (width D h t r s) C = (-1 : ℂ)^Graph.Defect.positionInv D C h t r s := by
  rw [vertexShuffle,Graph.Defect.positionInv,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [crossFactor]
  split <;> simp [width]

/-- The sign `geometricSign` and the sign of the term for `B` in the integrals differ by the sign
for moving the edges in `B` past the volume forms of the other vertices. -/
theorem graph_orientation (A B : Finset (Fin (n+1))) (G : Graph (n+1) m) :
    geometricSign A B G h t r s =
      Graph.Defect.insertionOrientation A G B h t r s *
        interchange (∑ i ∈ Bᶜ, width A h t r s i) ((h+r+(t+s)-1)*(G.edgeSet B).card) := by
  rw [geometricSign,vertex_orientation,Graph.Defect.insertionOrientation,pow_add,
    Pairing.shuffleSign,square_sign]

/-- **The sign for the integral of a graph** with the set `D` of vertices on the defect:
`(-1)^((d-1) p a(a-1)/2)` for `a` vertices on the defect. Here `d = h+r+t+s` and `p = h+t`. -/
def volumeSign (D : Finset (Fin n)) (h t r s : ℕ) : ℂ :=
  (-1)^((h+r+(t+s)-1)*(h+t)*D.card.choose 2)

/-- **The sign for the faces of a graph** with the set `D` of vertices on the defect:
`(-1)^((d-1) p a(a+1)/2)` for `a` vertices on the defect. Here `d = h+r+t+s` and `p = h+t`. -/
def faceSign (D : Finset (Fin n)) (h t r s : ℕ) : ℂ :=
  (-1)^((h+r+(t+s)-1)*(h+t)*(D.card+1).choose 2)

/-- If the dimension of the bulk is odd or the dimension of the defect is even, both signs are
one. -/
theorem ordinary_signs (hs : Even (h+r+(t+s)-1) ∨ Even (h+t)) :
    volumeSign D h t r s = 1 ∧ faceSign D h t r s = 1 := by
  have he : Even ((h+r+(t+s)-1)*(h+t)) := by
    rcases hs with h|h
    · exact h.mul_right _
    · exact h.mul_left _
  exact ⟨(he.mul_right _).neg_one_pow,(he.mul_right _).neg_one_pow⟩

/-- Without vertices on the defect both signs are one. -/
theorem pure_signs : volumeSign (∅ : Finset (Fin n)) h t r s = 1 ∧
    faceSign (∅ : Finset (Fin n)) h t r s = 1 := by
  simp [volumeSign,faceSign]

/-- The number of the vertices on the defect of the induced graph on `C` is the number of those in
`C`. -/
theorem mark_inside :
    (Graph.Defect.innerMarks D C).card = (C ∩ D).card := by
  refine Finset.card_bij (fun i _ => (innerVertex C i).val) ?_
    (fun _ _ _ _ he => (innerVertex C).injective (Subtype.ext he)) ?_
  · exact fun i hi => Finset.mem_inter.mpr ⟨(innerVertex C i).prop,(Finset.mem_filter.mp hi).2⟩
  · intro i hi
    refine ⟨(innerVertex C).symm ⟨i,(Finset.mem_inter.mp hi).1⟩,?_,by simp⟩
    simp [Graph.Defect.innerMarks,(Finset.mem_inter.mp hi).2]

/-- The number of the vertices on the defect of the contracted graph is the number of those outside
`C`, plus one if one of the vertices in `C` is on the defect. -/
theorem mark_outside :
    (Graph.Defect.outerMarks D C).card =
      (Cᶜ ∩ D).card + if (C ∩ D).Nonempty then 1 else 0 := by
  have he : ∀ {k : ℕ} (T : Finset (Fin k)), T.card = ∑ i, if i ∈ T then 1 else 0 := by
    intro k T
    simp
  rw [he,Fin.sum_univ_castSucc,← mark_inside D Cᶜ,he (Graph.Defect.innerMarks _ _)]
  simp only [Graph.Defect.outer_cast,Graph.Defect.root_marked]

/-- The number of the vertices on the defect is the sum of the numbers of those in `C` and outside
`C`. -/
theorem mark_total : D.card = (C ∩ D).card + (Cᶜ ∩ D).card := by
  rw [Finset.inter_comm C,Finset.inter_comm Cᶜ,show D ∩ Cᶜ = D \ C by ext; simp,add_comm,
    Finset.card_sdiff_add_card_inter]

/-- The number of the pairs in a set of `i+j` elements, divided into sets of `i` and of `j`
elements: there are the pairs in the first set, those in the second set, and `i j` mixed ones. -/
theorem choose_pairs (i j : ℕ) :
    (i+j).choose 2 = i.choose 2 + j.choose 2 + i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ j,ih]
    simp only [Nat.choose_one_right]
    ring

/-- For a bulk of even dimension only the vertices on the defect contribute to the parity of the sum
of the dimensions for the vertices in `C`. -/
theorem profile_even (he : Even (h+r+(t+s))) :
    (-1 : ℂ)^(∑ i ∈ C, width D h t r s i) =
      (-1)^((h+t)*(C ∩ D).card) := by
  have hm := Finset.card_sdiff_add_card_inter C D
  rw [width_sum,← hm,mul_add,add_right_comm,← add_mul,
    show h+t+(r+s) = h+r+(t+s) by omega,pow_add,(he.mul_right _).neg_one_pow,one_mul]

/-- Let the bulk have even dimension `d`, and let `τ(Γ[C]) = 0`. The parity of `d-1` for each edge
in `C` is given by the number of the vertices on the defect in `C`. -/
theorem output_even (G : Graph n m) (hd : 0 < h+r+(t+s)) (he : Even (h+r+(t+s)))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    (-1 : ℂ)^((h+r+(t+s)-1)*(G.edgeSet C).card) =
      (-1)^((h+t)*(C ∩ D).card + ((h+t)*(if (C ∩ D).Nonempty then 1 else 0) + 1)) := by
  have hh : (-1 : ℂ)^(rootDegree D C h t r s) =
      (-1)^((h+t)*(if (C ∩ D).Nonempty then 1 else 0)) := by
    unfold rootDegree
    split
    · simp
    · rw [show h+t+(r+s) = h+r+(t+s) by omega,he.neg_one_pow,mul_zero,pow_zero]
  rw [pow_add,← profile_even D C he,degree_count D C G hd ht,pow_add]
  have hu : (-1 : ℂ)^(rootDegree D C h t r s + 1) =
      (-1)^((h+t)*(if (C ∩ D).Nonempty then 1 else 0) + 1) := by rw [pow_add,hh,pow_add]
  rw [hu,mul_assoc,negOne_sq,mul_one]

/-- The sign of the reversal of `i+j+1` factors of degree `p`, from those of `i+1` and of `j+k`
factors. -/
theorem phase_balance (p i j k : ℕ) (hk : k ≤ 1) :
    (-1 : ℂ)^(p*(i+j+1).choose 2) =
      (-1)^(p*(i+1).choose 2) * (-1)^(p*(j+k).choose 2) *
        (-1)^(p*j*(p*i+(p*k+1))) := by
  have hz : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [show i+j+1 = i+1+j by omega,choose_pairs,choose_pairs j,hz,
    show p*j*(p*i+(p*k+1)) = p*p*(j*i+j*k) + p*j by ring,
    pow_add _ (p*p*(j*i+j*k)),square_sign]
  simp only [← pow_add]
  have hh : p*((i+1).choose 2+j.choose 2+(i+1)*j) + 2*(p*j*k) =
      p*(i+1).choose 2+p*(j.choose 2+0+j*k)+(p*(j*i+j*k)+p*j) := by ring
  rw [← hh,pow_add,(even_two.mul_right _).neg_one_pow,mul_one]

/-- **The signs of the induced graph and of the contracted graph.** The sign `faceSign` of a graph
is the sign `faceSign` of the induced graph on `C` times the sign `volumeSign` of the contracted
graph, up to the sign for moving the edges in `C` past the volume forms of the other vertices. -/
theorem split_phase (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    faceSign D h t r s =
      faceSign (Graph.Defect.innerMarks D C) h t r s *
      volumeSign (Graph.Defect.outerMarks D C) h t r s *
      interchange (∑ i ∈ Cᶜ, width D h t r s i) ((h+r+(t+s)-1)*(G.edgeSet C).card) := by
  rcases Nat.even_or_odd (h+r+(t+s)-1) with he|ho
  · rw [(ordinary_signs _ (.inl he)).2,(ordinary_signs _ (.inl he)).2,
      (ordinary_signs _ (.inl he)).1,interchange,((he.mul_right _).mul_left _).neg_one_pow]
    simp
  have he : Even (h+r+(t+s)) := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a+1,by omega⟩
  have hs (z : ℕ) : (-1 : ℂ)^((h+r+(t+s)-1)*(h+t)*z) = (-1)^((h+t)*z) := by
    rw [mul_assoc,pow_mul,ho.neg_one_pow]
  rw [faceSign,faceSign,volumeSign,hs,hs,hs,mark_total D C,mark_inside,mark_outside,
    interchange,parity_mul (profile_even D Cᶜ he) (output_even D C G hd he ht)]
  exact phase_balance _ _ _ _ (by split <;> omega)

/-- With the signs `faceSign` and `volumeSign` the sign of the term for `B` in the integrals becomes
`geometricSign`. -/
theorem oriented_geometric (A B : Finset (Fin (n+1))) (G : Graph (n+1) m)
    (hd : 0 < h+r+(t+s)) (ht : Graph.Defect.tau A G B h t r s = 0) :
    faceSign A h t r s * Graph.Defect.insertionOrientation A G B h t r s =
      faceSign (Graph.Defect.innerMarks A B) h t r s *
      volumeSign (Graph.Defect.outerMarks A B) h t r s * geometricSign A B G h t r s := by
  rw [graph_orientation,split_phase A B G hd ht]
  ring

variable {R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} {w : Fin l → Fin (n+1)}
  (A B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The coefficient of the term for `B`** of the joined matching, with the sign `faceSign` of the
graph and the sign of this term in the integrals. If `τ = 0` for the induced graph on `B`, it is the
product of the coefficients of the two matchings, with `faceSign` for the induced graph,
`volumeSign` for the contracted graph, and the sign `exteriorCrossing` for moving the
coefficients. -/
theorem oriented_factor (hw : Monotone w) (hp : Profile (count σ w) u (width A h t r s))
    (hr : SuperCommutes u c) (he : PairParity σ η (h+r+(t+s))) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau A (graph (joined B x y)) B h t r s = 0) :
    (faceSign A h t r s * Graph.Defect.insertionOrientation A (graph (joined B x y)) B h t r s *
      wickFactor σ η (joined B x y)) • collect (count σ w) u c Finset.univ =
    (faceSign (Graph.Defect.innerMarks A B) h t r s *
      volumeSign (Graph.Defect.outerMarks A B) h t r s *
      (insideFactor B x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        exteriorCrossing B u (rootDegree A B h t r s))) •
      (collect (count σ w) u c Bᶜ * collect (count σ w) u c B) := by
  rw [oriented_geometric A B _ hd ht,mul_assoc _ (geometricSign _ _ _ _ _ _ _),mul_smul,
    factor A B x y σ η u c hw hp hr he hd ht,smul_smul]

end HTProof.Pairing.Defect
end
