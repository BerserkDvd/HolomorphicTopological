module

public import HTProof.Fields.IntrinsicVertexFlux
public import HTProof.Fields.IntrinsicVertexVolume
public import HTProof.Fields.IntrinsicVolumePermutation
public import HTProof.Fields.IntrinsicWickTheory
public import HTProof.Fields.Wall.MatchingOrder
public import HTProof.Universal.IntrinsicSurface
public import HTProof.Universal.Wall.FormFaces
public import HTProof.Universal.Wall.FormRules

/-!
# The value and the anomaly of a graph and the order of its edges and vertices

Layer F, for statement D13 of `SPEC.md`. The value of a graph with bulk and defect vertices, with
the signs of Wick's theorem, and its anomaly are numbers for every graph (`GraphNumber`) which are
linear in the test form, do not depend on the order of the derivatives on the edges, and change by
signs if the edges are renumbered or reversed and if the vertices are permuted (`GraphRules`,
`value_rules`, `anomaly_rules`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Koszul Graph.Defect.Intrinsic MeasureTheory Grassmann
open Graph (reflectWord)
open Graph.Defect (rimFlux rimFlux_mul rim_sum rim_congr)
open HTProof.Pairing.Defect.Intrinsic.Momentum (suspendedOrder reversal volume_move volume_reverse
  flux_move flux_reverse flux_vertices mixed_vertices)
open scoped Classical

variable {h t r s : ℕ}

/-- A number for every graph with the defect vertices `D` and the defect edges `E`, with holomorphic
derivatives on the edges and with a test form. -/
abbrev GraphNumber (h t r s : ℕ) := ∀ {n m k : ℕ}, Finset (Fin n) → Graph n m → Finset (Fin m) →
  (Fin k → Fin m × Fin (h+r)) → TestForm n (h+r) (t+s) → ℂ

/-- **The rules for a number of graphs.** It is linear in the test form, does not depend on the
order of the derivatives, and changes by the signs of Wick's theorem if the edges are renumbered or
reversed, and by the sign of the permutation of the positions if the vertices are permuted. -/
structure GraphRules (I : GraphNumber h t r s) : Prop where
  word : ∀ {n m k k' : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    {q : Fin k → Fin m × Fin (h+r)} {q' : Fin k' → Fin m × Fin (h+r)},
      (List.ofFn q).Perm (List.ofFn q') → ∀ a, I D G E q a = I D G E q' a
  sum : ∀ {n m k : ℕ} {D : Finset (Fin n)} {G : Graph n (m+1)} {E : Finset (Fin (m+1))},
    G.Connected → D.Nonempty → Dᶜ.Nonempty → E ⊆ G.edgeSet D →
      ∀ (q : Fin k → Fin (m+1) × Fin (h+r)) {ι : Type} (S : Finset ι) (c : ι → ℂ)
        (a : ι → TestForm n (h+r) (t+s)), (∀ i, IsTestData (a i)) →
          I D G E q (∑ i ∈ S, c i • a i) = ∑ i ∈ S, c i * I D G E q (a i)
  edges : ∀ {n m k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E F : Finset (Fin m)}
    (e : Equiv.Perm (Fin m)), (∀ i, e i ∈ F ↔ i ∈ E) → E ⊆ G.edgeSet D →
      ∀ (q : Fin k → Fin m × Fin (h+r)) {a}, IsTestData a → suspendedOrder E e h t r s *
        I D (G.permEdges e.symm) F (Prod.map e id ∘ q) a = I D G E q a
  orient : ∀ {n m k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
    (S : Finset (Fin m)), E ⊆ G.edgeSet D → ∀ (q : Fin k → Fin m × Fin (h+r)) {a}, IsTestData a →
      I D (G.orient S) E q a = reversal E S h t r s * reflectWord S q * I D G E q a
  vertices : ∀ {n m k : ℕ} {D E : Finset (Fin n)} (π : Equiv.Perm (Fin n)),
    (∀ i, π i ∈ E ↔ i ∈ D) → ∀ {G : Graph n m} {F : Finset (Fin m)}, F ⊆ G.edgeSet D →
      ∀ (q : Fin k → Fin m × Fin (h+r)) {a}, IsTestData a →
        I E (G.permVertices π) F q (permForm π a) = fieldMove (profile D h t r s) π * I D G F q a

namespace GraphRules

variable {I J : GraphNumber h t r s}

theorem sub (hI : GraphRules I) (hJ : GraphRules J) :
    GraphRules (h := h) (t := t) (r := r) (s := s) fun D G E q a => I D G E q a - J D G E q a where
  word D G E _ _ hq a := by rw [hI.word D G E hq, hJ.word D G E hq]
  sum hg hd hu hE q _ S c a ha := by
    simp only [hI.sum hg hd hu hE q S c a ha, hJ.sum hg hd hu hE q S c a ha, mul_sub,
      Finset.sum_sub_distrib]
  edges e he hE q a ha := by rw [mul_sub, hI.edges e he hE q ha, hJ.edges e he hE q ha]
  orient S hE q a ha := by rw [hI.orient S hE q ha, hJ.orient S hE q ha, mul_sub]
  vertices π he _ _ hF q a ha := by
    rw [hI.vertices π he hF q ha, hJ.vertices π he hF q ha, mul_sub]

/-- The number for the differential of the test form. -/
theorem kinetic (hI : GraphRules I) : GraphRules (h := h) (t := t) (r := r) (s := s)
    fun {n} _ _ D G E q a => I D G E q (Form.d (posFrame n (h+r) (t+s)) a) where
  word D G E _ _ hq a := hI.word D G E hq _
  sum hg hd hu hE q _ S c a ha := by
    rw [Form.d_linear S c a ha, hI.sum hg hd hu hE q S c _ fun i => (ha i).d]
  edges e he hE q a ha := hI.edges e he hE q ha.d
  orient S hE q a ha := hI.orient S hE q ha.d
  vertices π he _ _ hF q a ha := by rw [d_permForm π ha, hI.vertices π he hF q ha.d]

/-- **A factor** which depends only on the numbers of the vertices and edges of both kinds. -/
theorem smul (hI : GraphRules I) {c : ∀ {n m : ℕ}, Finset (Fin n) → Finset (Fin m) → ℂ}
    (hc : ∀ {n m : ℕ} {D D' : Finset (Fin n)} {E E' : Finset (Fin m)}, D'.card = D.card →
      E'.card = E.card → c D' E' = c D E)
    (hJ : ∀ {n m k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
      (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)),
        J D G E q a = c D E * I D G E q a) : GraphRules J where
  word D G E _ _ hq a := by rw [hJ, hJ, hI.word D G E hq]
  sum hg hd hu hE q _ S x a ha := by
    simp only [hJ, hI.sum hg hd hu hE q S x a ha, Finset.mul_sum, mul_left_comm (c _ _)]
  edges e he hE q a ha := by
    rw [hJ, hJ, hc (D := _) rfl (Finset.card_equiv e fun i => (he i).symm).symm, mul_left_comm,
      hI.edges e he hE q ha]
  orient S hE q a ha := by rw [hJ, hJ, hI.orient S hE q ha, mul_left_comm]
  vertices π he _ _ hF q a ha := by
    rw [hJ, hJ, hc (Finset.card_equiv π fun i => (he i).symm).symm rfl, hI.vertices π he hF q ha,
      mul_left_comm]

end GraphRules

/-! ### The value and the upper faces -/

section Rules

variable {n m k : ℕ}

theorem derivatives_undo (e : Equiv.Perm (Fin m)) (q : Fin k → Fin m × Fin (h+r)) :
    Prod.map e.symm id ∘ (Prod.map e id ∘ q) = q :=
  funext fun _ => Prod.ext (e.symm_apply_apply _) rfl

variable (h t r s) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
include hc hL

/-- **The value of a graph**, up to a factor which depends on the numbers of the vertices and
edges. -/
theorem graphValue_rules (hd : 0 < h+t) : GraphRules (h := h) (t := t) (r := r) (s := s)
    fun D G E q a => wickPhase E h t r s * graphValue D G E q a L where
  word D G E q q' hq a := by
    simp only [graphValue, positionFibre, positionKernel, zFactor_perm G hq]
  sum hg hD hu hE q _ S c a ha := by
    rw [graphValue_sum _ _ _ S _ (fun i => (ha i).const_smul (c i)) hg (Nat.succ_pos _) hD hE hd
      hc q hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg _ (graphValue_scale _ _ _ q (a i) L (c i))).trans (mul_left_comm _ _ _)
  edges e he hE q a _ := by
    rw [← mul_assoc, volume_move _ _ _ _ e he _ _ hE, derivatives_undo]
  orient S hE q a _ := by
    rw [volume_reverse _ _ _ S q _ hE L]
    ring
  vertices π he _ _ hF q a _ := by
    rw [mixed_vertices _ _ π he _ _ a q hF, Marked.vertex_sign]
    ring

/-- **The upper faces of a graph**, up to such a factor. -/
theorem upperFaces_rules : GraphRules (h := h) (t := t) (r := r) (s := s)
    fun {n} _ _ D G E q a => wickPhase E h t r s * rimFlux (fun e τ =>
      (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * flow D G E q a e τ) L where
  word D G E q q' hq a := by rw [flow_perm D G E hq]
  sum {n m k D G E} hg hD hu hE q _ S c a ha := by
    let d (i) : Diagram h t r s := ⟨n, m, k, D, hD, hu, G, hg, E, hE, a i, ha i, q⟩
    let z : ℂ := (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card)
    have h1 : rimFlux (fun (e : Fin (m+1)) τ => ∑ i ∈ S, c i * (z * flow D G E q (a i) e τ)) L =
        ∑ i ∈ S, c i * rimFlux (fun e τ => z * flow D G E q (a i) e τ) L :=
      rim_sum S hL c (fun i e τ => z * flow D G E q (a i) e τ) fun i => slice_integrable (d i) hc hL
    have h2 : rimFlux (fun e τ => z * flow D G E q (∑ i ∈ S, c i • a i) e τ) L =
        rimFlux (fun (e : Fin (m+1)) τ => ∑ i ∈ S, c i * (z * flow D G E q (a i) e τ)) L :=
      rim_congr hL fun e τ hτ => by
        rw [flow_sum D hg E q S c ha e hτ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [h2, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  edges {_ _ _ D G E F} e he hE q a ha := by
    have h1 := flux_move D G E F e he (Prod.map e id ∘ q) ⟨a, ha⟩ hL
    rw [derivatives_undo] at h1
    exact (mul_assoc _ _ _).symm.trans h1
  orient S hE q a ha :=
    (congrArg _ (flux_reverse _ _ _ S q ⟨a, ha⟩ L)).trans (mul_left_comm _ _ _)
  vertices π he _ _ hF q a ha := by
    refine (congrArg _ (flux_vertices _ _ π he _ _ q ⟨a, ha⟩ hL)).trans ?_
    rw [Marked.vertex_sign]
    exact mul_left_comm _ _ _

/-! ### The signs of Wick's theorem -/

/-- **The rules for the value of a graph.** -/
theorem value_rules (hd : 0 < h+t) : GraphRules (h := h) (t := t) (r := r) (s := s)
    fun D G E q a => wickOrientation h t r s D G E * graphValue D G E q a L :=
  (graphValue_rules h t r s hc hL hd).smul (c := fun D E =>
    (-1 : ℂ)^((evenEdges E h t r s).choose 2 + evenEdges E h t r s * oddVertices D h t r s))
      (fun hD hE => by simp only [evenEdges, oddVertices, Finset.card_compl, hD, hE])
        fun D G E q a => by
          change mixedOrder D E h t r s * _ = _
          rw [mixedOrder]
          ring

/-- **The rules for the anomaly of a graph**: the upper faces minus the value for the differential
of the test form. -/
theorem anomaly_rules (hd : 0 < h+t) : GraphRules (h := h) (t := t) (r := r) (s := s)
    fun {n} _ _ D G E q a => masterOrientation h t r s D G E * ((-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) *
      (rimFlux (flow D G E q a) L -
        graphValue D G E q (Form.d (posFrame n (h+r) (t+s)) a) L)) := by
  have h1 := (upperFaces_rules h t r s hc hL).sub ((graphValue_rules h t r s hc hL hd).kinetic.smul
    (c := fun {n} _ D _ => (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card))
      (fun hD _ => by simp only [Finset.card_compl, hD]) fun _ _ _ _ _ => rfl)
  refine h1.smul (c := fun D E =>
    -(-1 : ℂ)^((evenEdges E h t r s + 1).choose 2 + evenEdges E h t r s * oddVertices D h t r s))
      (fun hD hE => by simp only [evenEdges, oddVertices, Finset.card_compl, hD, hE])
        fun D G E q a => ?_
  change mixedMaster D E h t r s * _ = _
  rw [mixedMaster, rimFlux_mul]
  ring

end Rules

end HTProof.Pairing.Defect.Intrinsic
end
