module

public import HTProof.Fields.IntrinsicReversal
public import HTProof.Fields.IntrinsicVertexForms
public import HTProof.Fields.IntrinsicPermutationDescent
public import HTProof.Fields.DefectPermute
public import HTProof.Universal.DefectSurfaceMove

/-!
# The limits of the boundary terms under permutations

Layer F, for statement D8 of `SPEC.md`, section 7. The limit of the boundary terms of a connected
graph with bulk and defect vertices at small scales, `localValue`, is multiplied by a sign if some
edges are reversed (`local_reverse`) and if the vertices are permuted together with the positions of
the test form (`local_vertices`). The statement for permutations of the edges is `local_move` in
`IntrinsicPermutationFlux.lean`.

`edge_test` combines the first statement with a renumbering of the edges, for a graph weighted with
an orientation. The orientation has to be the product of `faceOrientation` and a function of the
numbers of bulk vertices, bulk edges and defect edges (`Counted`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul MeasureTheory Grassmann GraphDir Filter
  Topology
open scoped Classical

variable {n m k h t r s : ℕ}

section Reversal

variable (D : Finset (Fin n)) (B : Graph n m) (E S : Finset (Fin m))
  (q : Fin k → Fin m × Fin (h+r)) (b : Probe n h t r s)

/-- The boundary terms at the scale `L` when the edges in `S` are reversed. -/
theorem flux_reverse (L : ℝ) : probeFlux D (B.orient S) E q b L =
    (reversal E S h t r s * reflectWord S q) * probeFlux D B E q b L := by
  unfold Graph.Defect.Intrinsic.probeFlux
  rw [← rimFlux_mul]
  refine congrArg (fun F => rimFlux F L) (funext fun i => funext fun τ => ?_)
  rw [mul_left_comm, Graph.Defect.Intrinsic.flow, Graph.Defect.Intrinsic.flow,
    ← integral_const_mul (reversal E S h t r s * reflectWord S q)]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun z => ?_))
  simp only [Graph.Defect.Intrinsic.field, source_reverse, map_smul, smul_eq_mul]

/-- The limit of the boundary terms when the edges in `S` are reversed. -/
theorem local_reverse (hg : B.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ B.edgeSet D) (hc : 0 < r+s) : localValue D (B.orient S) E q b =
      (reversal E S h t r s * reflectWord S q) * localValue D B E q b := by
  have h1 := (local_marked D (B.orient S) E q (hg.orient S) hd hu
    (reversal_allowed D B E S had) hc).2 b
  have h2 := ((local_marked D B E q hg hd hu had hc).2 b).const_mul
    (reversal E S h t r s * reflectWord S q)
  exact tendsto_nhds_unique h1 (h2.congr fun L => (flux_reverse D B E S q b L).symm)

end Reversal

section Vertices


variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (B : Graph n m) (F : Finset (Fin m)) (q : Fin k → Fin m × Fin (h+r)) (b : Probe n h t r s)

include he

/-- The boundary terms at the scale `L` under a permutation of the vertices. -/
theorem flux_vertices {L : ℝ} (hL : 0 < L) :
    probeFlux E (B.permVertices π) F q ⟨permForm π b.a, b.test.permForm π⟩ L =
      (-1 : ℂ) ^ vertexInv D π h t r s * probeFlux D B F q b L := by
  unfold Graph.Defect.Intrinsic.probeFlux
  rw [← rimFlux_mul, show Eᶜ.card = Dᶜ.card from (Fin.equiv_iff_eq.mp
    ⟨(changeFree D E π he).symm⟩)]
  refine rim_congr hL fun e τ ht => ?_
  rw [mul_left_comm ((-1 : ℂ) ^ vertexInv D π h t r s)]
  refine congrArg (_ * ·) ?_
  rw [Graph.Defect.Intrinsic.flow, Graph.Defect.Intrinsic.flow, ← integral_const_mul,
    ← (config_volume D E π he).integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hx : permPos π (ambient E (changeConfig D E π h t r s he x, τ)) = ambient D (x, τ) :=
    Prod.ext (funext (config_merge D E π he x)) rfl
  simp only [Graph.Defect.Intrinsic.field, Graph.Defect.current, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  rw [vertex_source B F π _ ht, hx]
  conv_lhs => rw [← theta_vertices π e, ← map_mul]
  exact top_vertices D E π he _

/-- **The limit of the boundary terms under a permutation of the vertices.** The sign is that of the
permutation of the blocks of position differentials. -/
theorem local_vertices (hg : B.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : F ⊆ B.edgeSet D) (hc : 0 < r+s) :
    localValue E (B.permVertices π) F q ⟨permForm π b.a, b.test.permForm π⟩ =
      fieldMove (width D h t r s) π * localValue D B F q b := by
  have hd' : E.Nonempty := hd.imp' π fun v hv => (he v).mpr hv
  have hu' : Eᶜ.Nonempty := hu.imp' π fun v hv => Finset.mem_compl.mpr fun h =>
    Finset.mem_compl.mp hv ((he v).mp h)
  have ha' : F ⊆ (B.permVertices π).edgeSet E := by
    intro i hi
    obtain ⟨h1, h2⟩ := (Graph.mem_edgeSet _ _ i).mp (had hi)
    exact (Graph.mem_edgeSet _ _ i).mpr ⟨(he _).mpr h1, (he _).mpr h2⟩
  have h1 := (local_marked E (B.permVertices π) F q (hg.permVertices π) hd' hu' ha' hc).2
    ⟨permForm π b.a, b.test.permForm π⟩
  have h2 := ((local_marked D B F q hg hd hu had hc).2 b).const_mul
    ((-1 : ℂ) ^ vertexInv D π h t r s)
  rw [← Marked.vertex_sign]
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  exact eventually_nhdsWithin_of_forall fun L hL => flux_vertices D E π he B F q b hL

end Vertices


section Orientation

/-- An orientation which for graphs with a defect vertex is a function of the numbers of bulk
vertices, bulk edges and defect edges, times the sign `faceOrientation`. -/
def Counted (h t r s : ℕ) (χ : Orientation) : Prop :=
  ∃ f : ℕ → ℕ → ℕ → ℂ, ∀ {n m : ℕ} (D : Finset (Fin n)) (B : Graph n m) (E : Finset (Fin m)),
    D.Nonempty → χ D B E = f Dᶜ.card Eᶜ.card E.card * faceOrientation h t r s D B E

variable {m' : ℕ} {χ : Orientation} (hχ : Counted h t r s χ)

include hχ

/-- The weighted limits of the boundary terms agree, up to the signs `suspendedOrder` and
`reversal`, when the edges are renumbered and those in `S` are reversed. -/
theorem edge_test (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
    {B : Graph (n+1) m} {E : Finset (Fin m)} {F : Graph (n+1) m'} {J : Finset (Fin m')}
    (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (hg : B.Connected) (ha : E ⊆ B.edgeSet D)
    (h₁ : ∀ i, F.src (e i) = (B.orient S).src i) (h₂ : ∀ i, F.tgt (e i) = (B.orient S).tgt i)
    (he : ∀ i, e i ∈ J ↔ i ∈ E) : EdgeTest h t r s D B E F J e S (χ D B E)
      (suspendedOrder E e h t r s * reversal E S h t r s * χ D F J) := by
  have hm : m = m' := by simpa using Fintype.card_congr e
  subst m'
  have hf : F = (B.orient S).permEdges e.symm := by
    have hs : F.src = (B.orient S).src ∘ e.symm := funext fun i => by simpa using h₁ (e.symm i)
    have ht : F.tgt = (B.orient S).tgt ∘ e.symm := funext fun i => by simpa using h₂ (e.symm i)
    cases F
    simp only at hs ht
    subst_vars
    rfl
  subst F
  have hJ : J = E.map e.toEmbedding := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [he]
  have hj : Jᶜ.card = Eᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hJ, Finset.card_map]
  obtain ⟨f, hf⟩ := hχ
  intro q b
  have h3 := oriented_local D (B.orient S) E J e he b hc (hg.orient S) hd hu
    (reversal_allowed D B E S ha) 1 q
  rw [local_reverse D B E S q.get b hg hd hu ha hc] at h3
  have h4 : χ D ((B.orient S).permEdges e.symm) J = _ := hf D _ J hd
  have h5 : χ D B E = _ := hf D B E hd
  rw [h4, h5, hj, show J.card = E.card by rw [hJ, Finset.card_map]]
  unfold faceOrientation
  linear_combination (f Dᶜ.card Eᶜ.card E.card * reversal E S h t r s * reflectWord S q.get) * h3 +
    (f Dᶜ.card Eᶜ.card E.card * sign D E 1 h t r s * localValue D B E q.get b) *
      (reflectWord S q.get * reflectWord S q.get * reversal_sq E S (h := h) (t := t) (r := r)
        (s := s) + reflectWord_sq S q.get)

end Orientation

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
