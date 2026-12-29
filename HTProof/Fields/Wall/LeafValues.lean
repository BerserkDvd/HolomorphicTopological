module

public import HTProof.Fields.IntrinsicWickTheory
public import HTProof.Fields.Wall.TupleValues
public import HTProof.Fields.Wall.WallSums
public import HTProof.Universal.Wall.GraphFunctions
public import HTProof.Universal.Wall.LeafTheorems

/-!
# The value and the anomaly of statement D12 as functions of graphs with leaves

Layer D, for statement D13 of `SPEC.md`. For `q : Quantity` the functional `q.functional h t hL`
gives the value or the anomaly of a graph with the signs of Wick's theorem. Let the function `Z` of
the positions act on a test form and on its differential by the maps `M` and `M'`. Then the function
of graphs `graphFunction D Z` of this functional agrees with the numbers of the library: with
`q.diagram M M' L` for the graphs with vertices of both kinds (`Quantity.functional_mixed`), and
with `q.graph M M' L` for the graphs with bulk vertices only (`Quantity.functional_bulk`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Quantity

open Pairing Pairing.Defect.Intrinsic Graph Graph.Defect.Intrinsic
open Graph.Defect (cube totalWidth)
open scoped Classical

variable {h t : ℕ} (q : Quantity)

/-- The value or the anomaly, with the signs of Wick's theorem, as a functional of graphs with
leaves. -/
def functional (h t : ℕ) {L : ℝ} (hL : 0 < L) : LeafFunctional h t L := match q with
  | value => valueFunctional h t hL
  | anomaly => anomalyFunctional h t hL

variable {L : ℝ} (hL : 0 < L) {M M' : FormMap (h+0) (t+1)}

/-- The functional for a graph with vertices of both kinds. -/
theorem functional_diagram (d : Diagram h t 0 1) :
    (q.functional h t hL).J d.D d.G d.E d.q (M _ d.a, M' _ d.a) =
      q.orientation h t 0 1 d.D d.G d.E * q.diagram M M' L d := by
  cases q
  exacts [(d.value_wick M).symm, (d.anomaly_wick M M' hL).symm]

/-- The functional for a graph with bulk vertices only and with edges. -/
theorem functional_edges {n m k : ℕ} (G : Graph (n+1) (m+1)) (hg : G.Connected) {b}
    (hb : IsTestData b) (u : Fin k → Fin (m+1) × Fin (h+0)) :
    (q.functional h t hL).J ∅ G ∅ u (M _ b, M' _ b) =
      q.order (h+0+(t+1)) (m+1) * q.graph M M' L (.edges G hg b hb u) := by
  cases q
  exacts [(TestIntegral.value_wick G u (M _ b)).symm,
    (TestIntegral.anomaly_wick G u hL (M _ b) (M' _ b)).symm]

/-- The functional for the graph with one vertex and without edges. -/
theorem functional_vertex {b} (hb : IsTestData b) : (q.functional h t hL).J (∅ : Finset (Fin 1))
    pointGraph ∅ (Fin.elim0 : Fin 0 → Fin 0 × Fin (h+0)) (M 1 b, M' 1 b) =
      q.order (h+0+(t+1)) 0 * q.graph M M' L (.vertex b hb) := by
  cases q
  · exact (TestIntegral.point_wick (L := L) (M 1 b)).trans
      (by rw [show order value _ 0 = 1 from wickOrder_zero _, one_mul]; rfl)
  · have h1 : totalWidth (∅ : Finset (Fin 1)) h t 0 1 = h+0+(t+1) := by
      simp [totalWidth]
      ring
    have h2 : ∫ x in cube 0 L, fixedValue ∅ pointGraph ∅ (Fin.elim0 : Fin 0 → Fin 0 × Fin (h+0))
        (M' 1 b) x = vertexIntegral (M' 1 b) := TestIntegral.point_wick (L := L) (M' 1 b)
    change (-1)^totalWidth (∅ : Finset (Fin 1)) h t 0 1 * Graph.Defect.Intrinsic.wickAnomaly ∅
      pointGraph ∅ Fin.elim0 (M 1 b) (M' 1 b) L =
        masterOrder _ 0 * -((-1) ^ (h+0+(t+1)) * vertexIntegral (M' 1 b))
    rw [Graph.Defect.Intrinsic.wickAnomaly, wickFaces, h1, h2]
    simp only [masterOrder, zero_mul, Nat.zero_div, mul_zero, pow_zero, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add, one_mul]
    ring

variable {n : ℕ} {Z : SlopedFunction (n+1) (h+0) (t+1)}
  (hZ : ∀ b, onForms Z (withDifferential b) = (M _ b, M' _ b))
include hZ

/-- **Graphs with vertices of both kinds.** -/
theorem functional_mixed {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) :
    ((q.functional h t hL).graphFunction D Z).Agree
      (diagramFunction (q.orientation h t 0 1) (q.diagram M M' L) D) := by
  intro m s r E u b hb
  unfold LeafFunctional.graphFunction
  cases m with
  | zero =>
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := And.intro hd hu
    exact dite_eq_right fun ⟨_, hg, _⟩ => Graph.not_connected (v := v) (w := v') _
      (fun h => Finset.mem_compl.mp hv' (h ▸ hv)) hg
  | succ m =>
    rw [diagramFunction]
    by_cases hc : ∃ hne : ∀ e, s e ≠ r e, (⟨s, r, hne⟩ : Graph (n+1) (m+1)).Connected ∧
        E ⊆ (⟨s, r, hne⟩ : Graph (n+1) (m+1)).edgeSet D
    · rw [dite_eq_left hc, dite_eq_left ⟨hc, ⟨hd, hu⟩, hb⟩, hZ]
      exact q.functional_diagram hL ⟨n+1, m, u.length, D, hd, hu, ⟨s, r, hc.choose⟩,
        hc.choose_spec.1, E, hc.choose_spec.2, b, hb, u.get⟩
    · rw [dite_eq_right hc, dite_eq_right fun h => hc h.1]

/-- **Graphs with bulk vertices only.** -/
theorem functional_bulk : ((q.functional h t hL).graphFunction ∅ Z).Agree
    (TestIntegral.graphFunction (q.order (h+0+(t+1))) (q.graph M M' L)) := by
  intro m s r E u b hb
  unfold LeafFunctional.graphFunction
  by_cases hc : ∃ hne : ∀ e, s e ≠ r e, (⟨s, r, hne⟩ : Graph (n+1) m).Connected ∧
      E ⊆ (⟨s, r, hne⟩ : Graph (n+1) m).edgeSet ∅
  · obtain ⟨hne, hg, hE⟩ := id hc
    obtain rfl : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      Finset.notMem_empty _ ((Graph.mem_edgeSet _ ∅ e).mp (hE he)).1
    rw [dite_eq_left hc, hZ]
    cases m with
    | zero =>
      cases n with
      | zero =>
        obtain rfl : s = Fin.elim0 := funext fun e => e.elim0
        obtain rfl : r = Fin.elim0 := funext fun e => e.elim0
        obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ => x.1.elim0
        rw [show ([] : List (Fin 0 × Fin (h+0))).get = Fin.elim0 from funext fun e => e.elim0,
          TestIntegral.graphFunction, dite_eq_left hb]
        exact q.functional_vertex hL hb
      | succ n => exact (Graph.not_connected (v := 0) (w := 1) _ Fin.zero_ne_one hg).elim
    | succ m =>
      exact (q.functional_edges hL ⟨s, r, hne⟩ hg hb u.get).trans
        (TestIntegral.graphFunction_edges _ (q.graph M M' L) (G := ⟨s, r, hne⟩) hg hb u).symm
  · rw [dite_eq_right hc]
    cases m with
    | zero =>
      cases n with
      | zero => exact (hc ⟨fun e => e.elim0, fun v v' =>
          Subsingleton.elim (α := Fin 1) v v' ▸ .refl, fun e => e.elim0⟩).elim
      | succ n => rfl
    | succ m =>
      rw [TestIntegral.graphFunction, dite_eq_right]
      exact fun ⟨⟨hne, hg, hE⟩, _⟩ => hc ⟨hne, hg, hE ▸ Finset.empty_subset _⟩

end HTProof.Quantity
end
