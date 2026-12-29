module

public import HTProof.Fields.IntrinsicTarget
public import HTProof.Fields.Wall.MatchingOrder
public import HTProof.Fields.Wall.MixedRules
public import HTProof.Fields.Wall.WallSums
public import HTProof.Fields.WordFamilySums
public import HTProof.Universal.Wall.FormFaces

/-!
# The action and the anomaly do not depend on the order of the vertices

Layer D, for statement D13 of `SPEC.md`. In the sums of statement D12 a tuple of words of the bulk
and of the defect contributes the sum over the matchings of its letters. This does not change if the
tuple is permuted, for the value with the signs of Wick's theorem and for the anomaly
(`Quantity.mixedTuple_perm`). First the vertices are permuted while the letters stay in their order
(`matchingSum_permute`), and then the letters are listed again word by word (`matchingSum_reads`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul MvPolynomial Graph
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} {n h t r s : ℕ}

/-! ### The rules for the functions of graphs -/

section Rules

variable {χ : Orientation} {f : Diagram h t r s → ℂ} {I : GraphNumber h t r s} (hI : GraphRules I)
  (hf : ∀ d : Diagram h t r s, χ d.D d.G d.E * f d = I d.D d.G d.E d.q d.a)
  {D : Finset (Fin (n+1))}
include hf

theorem diagramFunction_eq {m : ℕ} {B : Graph (n+1) (m+1)} (hg : B.Connected) (hd : D.Nonempty)
    (hu : Dᶜ.Nonempty) {E : Finset (Fin (m+1))} (hE : E ⊆ B.edgeSet D)
    {b : TestForm (n+1) (h+r) (t+s)} (hb : IsTestData b) (q : List (Fin (m+1) × Fin (h+r))) :
    diagramFunction χ f D (m+1) B.src B.tgt E q b = I D B E q.get b := by
  rw [diagramFunction, dite_eq_left ⟨⟨B.src_ne_tgt, hg, hE⟩, ⟨hd, hu⟩, hb⟩]
  exact hf ⟨n+1, m, q.length, D, hd, hu, B, hg, E, hE, b, hb, q.get⟩

include hI

theorem GraphRules.linear : (diagramFunction χ f D).Linear := by
  intro m u v E q ι S c a ha hb
  cases m with
  | zero => exact (Finset.sum_eq_zero fun i _ => mul_zero (c i)).symm
  | succ m =>
    by_cases hc : (∃ hne : ∀ e, u e ≠ v e, (⟨u, v, hne⟩ : Graph (n+1) (m+1)).Connected ∧
        E ⊆ (⟨u, v, hne⟩ : Graph (n+1) (m+1)).edgeSet D) ∧ D.Nonempty ∧ Dᶜ.Nonempty
    · obtain ⟨⟨hne, hg, hE⟩, hd, hu⟩ := hc
      have h1 {b} (hb : IsTestData b) := diagramFunction_eq hf (B := ⟨u, v, hne⟩) hg hd hu hE hb q
      refine (h1 hb).trans ((hI.sum hg hd hu hE q.get S c a ha).trans ?_)
      exact Finset.sum_congr rfl fun i _ => congrArg _ (h1 (ha i)).symm
    · have h1 (b) : diagramFunction χ f D (m+1) u v E q b = 0 := by
        rw [diagramFunction, dite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
      simp only [h1, mul_zero, Finset.sum_const_zero]

theorem GraphRules.edgeRule : (diagramFunction χ f D).EdgeRule h t r s D := by
  intro m m' u v u' v' E E' e S hu hv hE hD q q' hq b hb
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  cases m with
  | zero => simp [diagramFunction]
  | succ m =>
    by_cases hne : ∀ i, u i ≠ v i
    · let B : Graph (n+1) (m+1) := ⟨u, v, hne⟩
      let B' : Graph (n+1) (m+1) := (B.orient S).permEdges e.symm
      have h1 : u' = B'.src := funext fun i => by
        obtain ⟨i, rfl⟩ := e.surjective i
        exact (hu i).trans (congrArg (B.orient S).src (e.symm_apply_apply i)).symm
      have h2 : v' = B'.tgt := funext fun i => by
        obtain ⟨i, rfl⟩ := e.surjective i
        exact (hv i).trans (congrArg (B.orient S).tgt (e.symm_apply_apply i)).symm
      have h3 : E ⊆ B.edgeSet D := fun i hi => (mem_edgeSet _ _ _).mpr (hD i hi)
      have h4 : E ⊆ (B.orient S).edgeSet D := Momentum.reversal_allowed D B E S h3
      have h5 : E' ⊆ B'.edgeSet D := fun i hi => by
        have h6 := h4 ((hE (e.symm i)).mp ((e.apply_symm_apply i).symm ▸ hi))
        exact (mem_edgeSet _ _ _).mpr ((mem_edgeSet (B.orient S) D (e.symm i)).mp h6)
      rw [h1, h2]
      by_cases hc : B.Connected ∧ D.Nonempty ∧ Dᶜ.Nonempty
      · obtain ⟨hg, hd, hu⟩ := hc
        rw [diagramFunction_eq hf ((hg.orient S).permEdges e.symm) hd hu h5 hb,
          hI.word D B' E' (q' := Prod.map e id ∘ q.get) (by
            rw [List.ofFn_get, ← List.map_ofFn, List.ofFn_get]
            exact hq), hI.edges e hE h4 q.get hb, hI.orient S h3 q.get hb]
        exact congrArg _ (diagramFunction_eq hf (B := B) hg hd hu h3 hb q).symm
      · have h6 : (B'.permEdges e).orient S = B := by
          have h7 : B'.permEdges e = B.orient S := Graph.ext_edges
            (funext fun i => congrArg (B.orient S).src (e.symm_apply_apply i))
              (funext fun i => congrArg (B.orient S).tgt (e.symm_apply_apply i))
          rw [h7, orient_twice]
        rw [diagramFunction_zero (B := B') fun h => hc ⟨h6 ▸ (h.1.permEdges e).orient S, h.2⟩,
          show diagramFunction χ f D (m+1) u v E q b = 0 from
            diagramFunction_zero (B := B) hc _ _ _, mul_zero, mul_zero]
    · push Not at hne
      obtain ⟨i, hi⟩ := hne
      rw [diagramFunction, dite_eq_right fun h => h.1.1 (e i) (by simp [hu, hv, hi]),
        diagramFunction, dite_eq_right fun h => h.1.1 i hi, mul_zero, mul_zero]

theorem GraphRules.vertexRule {E : Finset (Fin (n+1))} {π : Equiv.Perm (Fin (n+1))}
    (he : ∀ i, π i ∈ E ↔ i ∈ D) : (diagramFunction χ f E).VertexRule (diagramFunction χ f D) π
      (fieldMove (width D h t r s) π) := by
  intro m u v F q b hb
  cases m with
  | zero => simp [diagramFunction]
  | succ m =>
    by_cases hc : (∃ hne : ∀ e, u e ≠ v e, (⟨u, v, hne⟩ : Graph (n+1) (m+1)).Connected ∧
        F ⊆ (⟨u, v, hne⟩ : Graph (n+1) (m+1)).edgeSet D) ∧ D.Nonempty ∧ Dᶜ.Nonempty
    · obtain ⟨⟨hne, hg, hF⟩, hd, hu⟩ := hc
      let B : Graph (n+1) (m+1) := ⟨u, v, hne⟩
      have h1 : E.Nonempty := hd.imp' π fun v hv => (he v).mpr hv
      have h2 : Eᶜ.Nonempty := hu.imp' π fun v hv => Finset.mem_compl.mpr fun h =>
        Finset.mem_compl.mp hv ((he v).mp h)
      have h3 : F ⊆ (B.permVertices π).edgeSet E := fun i hi => by
        obtain ⟨h4, h5⟩ := (mem_edgeSet B D i).mp (hF hi)
        exact (mem_edgeSet _ _ i).mpr ⟨(he _).mpr h4, (he _).mpr h5⟩
      refine (diagramFunction_eq hf (B := B.permVertices π) (hg.permVertices π) h1 h2 h3
        (hb.permForm π) q).trans ((hI.vertices π he hF q.get hb).trans (congrArg _ ?_))
      exact (diagramFunction_eq hf (B := B) hg hd hu hF hb q).symm
    · have h1 : diagramFunction χ f D (m+1) u v F q b = 0 := by
        rw [diagramFunction, dite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
      rw [h1, mul_zero, diagramFunction, dite_eq_right]
      rintro ⟨⟨hne, hg, hF⟩, ⟨hd, hu⟩, -⟩
      refine hc ⟨⟨fun e h => hne e (congrArg π h), ?_, fun i hi => ?_⟩, ?_, ?_⟩
      · have h2 : (⟨π ∘ u, π ∘ v, hne⟩ : Graph (n+1) (m+1)).permVertices π.symm =
            ⟨u, v, fun e h => hne e (congrArg π h)⟩ :=
          Graph.ext_edges (funext fun e => π.symm_apply_apply (u e))
            (funext fun e => π.symm_apply_apply (v e))
        exact h2 ▸ hg.permVertices π.symm
      · obtain ⟨h4, h5⟩ := (mem_edgeSet _ E i).mp (hF hi)
        exact (mem_edgeSet _ _ i).mpr ⟨(he _).mp h4, (he _).mp h5⟩
      · obtain ⟨v, hv⟩ := hd
        exact ⟨π.symm v, (he _).mp ((π.apply_symm_apply v).symm ▸ hv)⟩
      · obtain ⟨v, hv⟩ := hu
        exact ⟨π.symm v, Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hv
          (π.apply_symm_apply v ▸ (he _).mpr h)⟩

end Rules

/-! ### Tuples of words -/

variable [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {P : Parameters R}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (ℏ : R)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hp : 0 < h+t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R}
include hG hA hp

/-- The term of a tuple does not depend on the order of the vertices, for every number of graphs
which obeys the rules. -/
theorem Finite.eval_mixedTuple_perm (h1 : b.Homogeneous G P (h+r+(t+s)))
    (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (e : Fin (n+1) → b.Index ⊕ y.Index)
    (π : Equiv.Perm (Fin (n+1))) {f : Diagram h t r s → ℂ} {I : GraphNumber h t r s}
    {χ : Orientation} (hI : GraphRules I)
    (hf : ∀ d : Diagram h t r s, χ d.D d.G d.E * f d = I d.D d.G d.E d.q d.a) :
    Series.eval f (Finite.mixedTuple φ ψ ℏ b y χ (e ∘ π.symm)) =
      Series.eval f (Finite.mixedTuple φ ψ ℏ b y χ e) := by
  let W := Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word)
  let x := wordLetters (W ∘ e)
  have he (i) : π i ∈ marked (e ∘ π.symm) ↔ i ∈ marked e := by simp [marked]
  have h3 (i) : JetWord.Reads (fun i => ((x i).permute π).vertex) (fun i => ((x i).permute π).label)
      (fun i => ((x i).permute π).jet) i ((W ∘ e ∘ π.symm) i) := by
    refine ⟨JetWord.place (W ∘ e) (π.symm i), JetWord.place_strict _ _, ?_,
      JetWord.labels_place (W ∘ e) (π.symm i), JetWord.jets_place (W ∘ e) (π.symm i), ?_⟩
    · intro j
      exact (congrArg π (JetWord.owner_place (W ∘ e) (π.symm i) j)).trans (π.apply_symm_apply i)
    · intro j hj
      exact JetWord.place_surj _ ((Equiv.eq_symm_apply π).mpr hj)
  rw [value_mixedTuple G A (hI.linear hf) φ ψ ℏ b y e rfl,
    value_mixedTuple G A (hI.linear hf) φ ψ ℏ b y (e ∘ π.symm) rfl]
  refine (congrArg _ (ofFn_wordLetters (W ∘ e ∘ π.symm)).symm).trans
    ((matchingSum_eq _ _ _ _ _ _ _).symm.trans ?_)
  rw [← matchingSum_reads _ _ _ (hI.linear hf) (hI.edgeRule hf) hG hA hp _ _ h3,
    matchingSum_permute _ _ _ he (hI.vertexRule hf he) x, matchingSum_eq, ← listSum_smul,
    show List.ofFn x = _ from ofFn_wordLetters (W ∘ e)]
  refine congrArg (listSum _ _ _ _ ℏ · _) ?_
  refine Eq.trans ?_ (Marked.parameters _ _ _ _ π (words_profile (fun i => (h1 i).1)
    (fun i => (h2 i).1) e) (P.tuple_super (fun i => (h1 i).2) (fun i => (h2 i).2) e)).symm
  exact congrArg (fun d => (fieldMove d π * _) • _) (JetWord.count_owner (W ∘ e) _)

/-- **The order of the vertices.** The term of a tuple in the action, and the one in the anomaly,
does not depend on the order of its words. -/
theorem _root_.HTProof.Quantity.mixedTuple_perm (q : Quantity) (hc : 0 < r+s)
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : y.Homogeneous (theory G.odd A r) P (h+t))
    (e : Fin (n+1) → b.Index ⊕ y.Index) (π : Equiv.Perm (Fin (n+1))) {L : ℝ} (hL : 0 < L) :
    Series.eval (q.diagram .id .d L)
        (Finite.mixedTuple φ ψ ℏ b y (q.orientation h t r s) (e ∘ π)) =
      Series.eval (q.diagram .id .d L)
        (Finite.mixedTuple φ ψ ℏ b y (q.orientation h t r s) e) := by
  cases q
  · exact Finite.eval_mixedTuple_perm G A ℏ hG hA hp φ ψ h1 h2 e π.symm
      (value_rules h t r s hc hL hp) fun d => congrArg _ (d.valueWith_canonical .id L)
  · exact Finite.eval_mixedTuple_perm G A ℏ hG hA hp φ ψ h1 h2 e π.symm
      (anomaly_rules h t r s hc hL hp) fun d => congrArg _ (d.anomalyWith_canonical .id .d hL)

end HTProof.Pairing.Defect.Intrinsic
end
