module

public import HTProof.Fields.IntrinsicReindexWick
public import HTProof.Fields.IntrinsicVertexMatching
public import HTProof.Fields.Wall.EdgeRules
public import HTProof.Fields.Wall.TupleValues

/-!
# Sums over matchings and the order of the letters and of the vertices

Layer F, for statement D13 of `SPEC.md`. Let `V` be a function of the graphs with bulk and defect
vertices with the rule for the edges. In the sum over the matchings of some letters the letters can
be listed in any order, if the order of the letters at each vertex stays the same
(`matchingSum_reads`). If the vertices are permuted and the letters stay in their order, the sum
changes by a sign (`matchingSum_permute`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul MvPolynomial Graph
open HTProof.Pairing.Defect.Intrinsic.Momentum (suspendedOrder reversal reversal_sq wick_transport)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {n l h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) {D : Finset (Fin (n+1))}
  {V : GraphFunction (n+1) (h+r) (t+s)} (ℏ b : R)

section Letters

variable (hV : V.Linear) (hE : V.EdgeRule h t r s D) (hG : G.fields.Compatible)
  (hA : A.fields.Compatible) (hd : 0 < h+t)
include hV hE hG hA hd

/-- **The term of a matching when the letters are listed in another order.** The sign is that of the
change of the order at every vertex. -/
theorem matchingTerm_move {x x' : Fin l → Placed (n+1) (ι ⊕ κ) (h+r)} {π : Equiv.Perm (Fin l)}
    (hx : ∀ i, x' (π i) = x i)
    (u : Reindex (fun i => (x i).vertex) (fun i => (x' i).vertex) π)
    (p : Matching fun i => (x i).vertex) :
    matchingTerm φ (mixedContraction G A D) V (fun _ => True) ℏ b x' (u.move p) =
      withinSign (oddPlaces (Sum.elim G.odd A.odd) fun i => (x i).label) (fun i => (x i).vertex) π •
        matchingTerm φ (mixedContraction G A D) V (fun _ => True) ℏ b x p := by
  let a (i : Fin l) := (x i).label
  let C := colors D (fun i => (x i).vertex) a p
  let S := Reindex.turned π p
  have h1 : (fun i => (x' i).label) = a ∘ π.symm := funext fun i => by
    rw [Function.comp_apply, ← π.apply_symm_apply i, hx, Equiv.symm_apply_apply]
  have h2 := wick_transport G A D a u p hG hA hd
  have h3 : (u.move p).val.card = p.val.card := by simp [Reindex.move]
  have h4 (hk : 0 < (unused p).card) : suspendedOrder C (u.edges p) h t r s • graphTerm φ
      (mixedContraction G A D) V x' (label (u.move p)) (freeLabel (u.move p)) =
        (letterSign (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p) *
          reversal C S h t r s) •
            graphTerm φ (mixedContraction G A D) V x (label p) (freeLabel p) := by
    have h5 (i) : ofLex (label (u.move p) (u.edges p i)) = if i ∈ S then
        (π (ofLex (label p i)).2, π (ofLex (label p i)).1) else
          (π (ofLex (label p i)).1, π (ofLex (label p i)).2) := by
      rw [u.oriented_edge]
      split_ifs <;> rfl
    rw [graphTerm, graphTerm, pairsTerm_free φ _ hV _ _ hk (u.free p)
      (y := x ∘ freeLabel p) fun i => by rw [Function.comp_apply, u.free_apply, hx]; rfl,
      smul_comm, pairsTerm_edges (mixedContraction G A D) φ hE
        (fun v a v' a' h => ⟨⟨h.1.symm, h.2.symm⟩, h.1⟩) (u.edges p) S
          (A := fun e => x (ofLex (label p e)).1) (B := fun e => x (ofLex (label p e)).2)
            (fun i => ?_) (fun i => ?_) hk (E := C) rfl, smul_smul]
    · rfl
    · rw [h5]
      split_ifs <;> exact hx _
    · rw [h5]
      split_ifs <;> exact hx _
  have h5 : (∃ i, (fun _ : ι ⊕ κ => True) (x' (freeLabel (u.move p) i)).label) ↔
      ∃ i, (fun _ : ι ⊕ κ => True) (x (freeLabel p i)).label := by
    refine ⟨fun ⟨i, _⟩ => ⟨⟨0, ?_⟩, trivial⟩, fun ⟨i, _⟩ => ⟨⟨0, ?_⟩, trivial⟩⟩
    · exact u.move_unused p ▸ i.pos
    · exact (u.move_unused p).symm ▸ i.pos
  unfold matchingTerm
  rw [mixedContraction_pairing, mixedContraction_pairing, h1, h2, smul_tmul']
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ (congrArg (fun c => ℏ ^ loops (n+1) c * b) h3)
  rw [smul_ite, smul_zero]
  split_ifs with h6 h7 h7
  · obtain ⟨i, -⟩ := h7
    rw [mul_comm (suspendedOrder _ _ _ _ _ _), ← mul_assoc, mul_smul, h4 i.pos, smul_smul,
      smul_smul]
    refine congrArg (· • _) ?_
    have h8 := letterSign_sq (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p)
    have h9 := reversal_sq (h := h) (t := t) (r := r) (s := s) C S
    linear_combination (withinSign (oddPlaces (Sum.elim G.odd A.odd) a) (fun i => (x i).vertex) π *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D (fun i => (x i).vertex) a) p) *
        (reversal C S h t r s * reversal C S h t r s * h8 + h9)
  · exact (h7 (h5.mp h6)).elim
  · exact (h6 (h5.mpr h7)).elim
  · rfl

/-- **The sum over the matchings only depends on the words at the vertices**, not on the order in
which all letters are listed. -/
theorem matchingSum_reads (x : Fin l → Placed (n+1) (ι ⊕ κ) (h+r))
    (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (hz : ∀ i, JetWord.Reads (fun i => (x i).vertex)
      (fun i => (x i).label) (fun i => (x i).jet) i (z i)) :
    matchingSum φ (mixedContraction G A D) V (fun _ => True) ℏ b x =
      matchingSum φ (mixedContraction G A D) V (fun _ => True) ℏ b (wordLetters z) := by
  let w (i : Fin l) := (x i).vertex
  have e : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  refine Eq.trans ?_ (JetWord.reads_unique _ _ _ z (Tuple.monotone_sort w)
    (fun i => JetWord.reads_sort _ _ _ (hz i)) fun {_} w a u _ => matchingSum φ
      (mixedContraction G A D) V (fun _ => True) ℏ b fun i => ⟨w i, a i, u i⟩)
  rw [matchingSum, matchingSum, ← Equiv.sum_comp e.equiv]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := matchingTerm_move φ ℏ b hV hE hG hA hd (x' := x ∘ Tuple.sort w) (fun i => by
    rw [Function.comp_apply, Equiv.apply_symm_apply]) e p
  rw [withinSign_stable _ (sort_stable w), one_smul] at h1
  exact h1.symm

end Letters

/-- **The sum over the matchings when the vertices are permuted** and the letters stay in their
order. -/
theorem matchingSum_permute {E : Finset (Fin (n+1))} {π : Equiv.Perm (Fin (n+1))}
    (he : ∀ i, π i ∈ E ↔ i ∈ D) {V' : GraphFunction (n+1) (h+r) (t+s)} {c : ℂ}
    (hV : V'.VertexRule V π c) (x : Fin l → Placed (n+1) (ι ⊕ κ) (h+r)) :
    matchingSum φ (mixedContraction G A E) V' (fun _ => True) ℏ b (fun i => (x i).permute π) =
      (fieldMove (count (oddPlaces (Sum.elim G.odd A.odd) fun i => (x i).label)
        fun i => (x i).vertex) π * c) •
          matchingSum φ (mixedContraction G A D) V (fun _ => True) ℏ b x := by
  have h1 : (mixedContraction G A E).pairing (fun i => (x i).permute π) =
      (mixedContraction G A D).pairing x := by
    funext e
    simp only [Contraction.pairing, mixedContraction, Placed.permute, he]
  rw [matchingSum, matchingSum, Finset.smul_sum]
  refine (Fintype.sum_equiv (relabel π fun i => (x i).vertex) _ (matchingTerm φ
    (mixedContraction G A E) V' (fun _ => True) ℏ b fun i => (x i).permute π) fun p => ?_).symm
  let s := oddPlaces (Sum.elim G.odd A.odd) fun i => (x i).label
  have h2 : wickFactor s ((mixedContraction G A E).pairing fun i => (x i).permute π)
      (relabel π _ p) = fieldMove (count s fun i => (x i).vertex) π *
        wickFactor s ((mixedContraction G A D).pairing x) p :=
    h1 ▸ wickFactor_mixed π s ((mixedContraction G A D).pairing x) p
  unfold matchingTerm
  rw [smul_tmul']
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ rfl
  rw [smul_ite, smul_zero]
  split_ifs with h3 h4 h4
  · have h5 := pairsTerm_vertices φ (C := mixedContraction G A D) (C' := mixedContraction G A E) hV
      (fun v a v' a' => by simp only [mixedContraction, he])
      (fun e => x (ofLex (label p e)).1) (fun e => x (ofLex (label p e)).2)
        (y := x ∘ freeLabel p) (Fin.pos h3.choose)
    refine Eq.trans ?_ (congrArg₂ (· • ·) h2 h5).symm
    rw [graphTerm, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    ring
  · exact (h4 ⟨h3.choose, trivial⟩).elim
  · exact (h3 ⟨h4.choose, trivial⟩).elim
  · rfl

end HTProof.Pairing.Defect.Intrinsic
end
