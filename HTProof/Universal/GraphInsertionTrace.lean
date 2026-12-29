module

public import HTProof.Universal.GraphInsertionPoly

/-!
# Local trace statement for the insertion of U8(d)

Layer U. Fix the orientation by the inherited order, with the last inner
vertex as root. The local trace identity is a hypothesis here. `Graph.u8d` in
`GraphInsertionTheorem.lean` needs no such hypothesis.
`u8d_of_insertionTrace` proves that this local identity suffices for the original
cutoff limit, including the whole term and all vanishing quotients.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ}

/-- The number of pairs of an element of `A` and a smaller element of `B`. -/
def crossings {N : ℕ} (A B : Finset (Fin N)) : ℕ :=
  ∑ i ∈ A, (B.filter fun j => j < i).card

/-- The number of crossings is additive in the second set. -/
theorem crossings_union_right {N : ℕ} (A B D : Finset (Fin N)) (h : Disjoint B D) :
    crossings A (B ∪ D) = crossings A B + crossings A D := by
  simp only [crossings, Finset.card_filter, Finset.sum_union h, Finset.sum_add_distrib]

/-- Of two different elements one is smaller. -/
theorem crossings_add_reverse {N : ℕ} (A B : Finset (Fin N)) (h : Disjoint A B) :
    crossings A B + crossings B A = A.card * B.card := by
  unfold crossings
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := B), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ A, ∑ _j ∈ B, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (show i ≠ j from fun hij =>
        Finset.disjoint_left.mp h hi (hij.symm ▸ hj)) with hij | hij <;> simp [hij, hij.not_gt]
    _ = _ := by simp

/-- Number of inversions when placing the relative positions first,
then the exterior positions, then the root (the last vertex of C). -/
def vertexCrossings (C : Finset (Fin n)) : ℕ :=
  let R := C.filter fun i => ∃ j ∈ C, i < j
  crossings R Cᶜ + crossings Cᶜ (C \ R)

/-- The sign `σ(Γ,S)` of U7 and U8(d). Moving the relative positions past the
quotient positions gives the first exponent. Vertices contribute blocks
of d, while a propagator and its time together contribute d + 1. -/
noncomputable def insertionSign (G : Graph n m) (C : Finset (Fin n)) (d : ℕ) : ℂ :=
  (-1 : ℂ) ^ (d * (C.card - 1) * (d * (Cᶜ.card + 1)) + d * vertexCrossings C +
    (d + 1) * crossings (G.edgeSet C) (G.edgeSet C)ᶜ)

theorem insertionSign_sq (G : Graph n m) (C : Finset (Fin n)) (d : ℕ) :
    G.insertionSign C d * G.insertionSign C d = 1 := by
  unfold insertionSign
  rw [← mul_pow]
  simp

theorem insertionSign_univ (G : Graph (n + 1) m) (d : ℕ) :
    G.insertionSign Finset.univ d = (-1 : ℂ) ^ (d * (d * n)) := by
  have he : G.edgeSet Finset.univ = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by rw [mem_edgeSet]; simp
  simp only [insertionSign, he, vertexCrossings, Finset.compl_univ, crossings]
  simp
  ring

/-- After separating the inner propagators, a test term of degree p
crosses d*a generators. The a-1 inner times cross d*w position generators.
At the degrees contributing to the two fibre integrals, the resulting
sign depends only on the relative and quotient position dimensions. -/
theorem insertion_block_parity {d s w a b p : ℕ}
    (hin : d * a = d * s + (a - 1)) (hout : p + (d - 1) * b = d * w) :
    (-1 : ℂ) ^ (d * a * p + (a - 1) * (d * w)) = (-1 : ℂ) ^ (d * s * (d * w)) := by
  have he : d * a * p + (a - 1) * (d * w) + d * (d - 1) * (a * b) =
      d * s * (d * w) + 2 * ((a - 1) * (d * w)) := by
    calc
      _ = d * a * (p + (d - 1) * b) + (a - 1) * (d * w) := by ring
      _ = _ := by rw [hout, hin]; ring
  have h := congrArg (fun z : ℕ => (-1 : ℂ) ^ z) he
  rw [pow_add _ (_ + _) _, pow_add _ (_ * _) (2 * _), ((Nat.even_mul_pred_self d).mul_right _).neg_one_pow,
    (even_two_mul _).neg_one_pow, mul_one, mul_one] at h
  exact h

variable (F : Graph (n + 1) (m + 1))
  {b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The local statement, with the operator and the signs specified.
All exterior times lie in intervals bounded away from zero. -/
def InsertionTrace (ha : IsTestData b) (q : Fin k → Fin (m + 1) × Fin H)
    (L : ℝ) (C : Finset (Fin (n + 1))) : Prop :=
  ∀ x y, Valid L x y → zeros x = F.edgeSet C →
    Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0)
      (𝓝 (mass (F.edgeSet C) (F.quotientDensity C
        (F.insertion C ha q (F.insertionSign C (H + T)))) x y))

/-- **U8(d), conditional only on the specified proper local traces.** -/
theorem u8d_of_insertionTrace (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (ht : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T → F.InsertionTrace ha q L C) :
    Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD b q ε L e ε) (𝓝[>] 0)
      (𝓝 (F.wholeTerm b q + ∑ C ∈ F.properLamanSets H T,
        (F.contract C).insertionAmplitude (F.insertion C ha q (F.insertionSign C (H + T))) L)) :=
  F.lowerFaces_of_quotient_traces hg hd ha q hL
    (fun C => F.insertion C ha q (F.insertionSign C (H + T))) ht

/-- At any surviving proper term contraction lowers the total τ by one.
In particular, when τ = 1 the quotient is itself Laman. -/
theorem tau_proper_quotient {C : Finset (Fin (n + 1))} (hc : C ∈ F.properLamanSets H T) :
    (F.contract C).tau H T Finset.univ = F.tau H T Finset.univ - 1 := by
  have hi := (F.mem_properLamanSets.mp hc).2.2.1
  rw [tau_induced_univ] at hi
  have he : expand C Finset.univ = Finset.univ := Finset.eq_univ_of_forall fun i => by simp
  rw [tau_contract_of_mem _ _ (Finset.mem_univ _), he, hi, sub_zero]

/-- **U8(d) without local hypotheses for τ ≤ 0 or a nonsparse graph.**
This is the actual sum of quotient insertions. All its proper terms vanish. -/
theorem u8d_of_nonpos_or_not_sparse (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (h : F.tau H T Finset.univ ≤ 0 ∨ ¬ F.Sparse H T) :
    Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD b q ε L e ε) (𝓝[>] 0)
      (𝓝 (F.wholeTerm b q + ∑ C ∈ F.properLamanSets H T,
        (F.contract C).insertionAmplitude (F.insertion C ha q (F.insertionSign C (H + T))) L)) := by
  apply F.u8d_of_insertionTrace hg hd ha q hL
  intro C hc hq
  obtain ⟨hne, _, hl⟩ := F.mem_properLamanSets.mp hc
  have hs := F.sparse_of_induced_contract C hd hl.2 hq
  have hpos : 0 < Cᶜ.card := by
    by_contra! h'
    have hem := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h')
    exact hne (Finset.eq_univ_of_forall fun i => by
      by_contra hi
      have hm : i ∈ Cᶜ := Finset.mem_compl.mpr hi
      simp [hem] at hm)
  have ht := hq Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  rw [tau_proper_quotient _ hc] at ht
  have hnonpos := h.resolve_right (not_not.mpr hs)
  omega

end HTProof.Graph
