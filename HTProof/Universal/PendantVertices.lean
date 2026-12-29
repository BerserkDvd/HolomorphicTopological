module

public import HTProof.Universal.GraphLoops
public import HTProof.Universal.IntrinsicLaman

/-!
# Tight graphs with bulk vertices which have at most one edge each

Layer U, for the vector field of statement D21 of `SPEC.md`. Let `B` be a nonempty set of bulk
vertices of a connected tight graph with a vertex on the defect. If at most as many edges as there
are vertices in `B` have an end in `B`, the graph is a single edge between a bulk vertex and a
vertex on the defect (`laman_pendant`).

**The proof.** The number `τ` of the graph is zero. Without the vertices of `B` and their edges it
is negative, because an edge contributes less than a vertex. So the other vertices have no edges,
and the graph is a tree in which `B` contains all vertices but one.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic

open scoped Classical

variable {n m h t r s : ℕ}

/-- **Bulk vertices with few edges.** Let `B` be a nonempty set of bulk vertices of a connected
tight graph with a vertex on the defect. If the number of the edges with an end in `B` is at most
the number of vertices in `B`, the graph has two vertices and one edge. -/
theorem laman_pendant {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)} (hg : G.Connected)
    (hd : D.Nonempty) (h0 : 0 < h+r+(t+s)) (ht : Laman D G E h t r s) {B : Finset (Fin n)}
    (hB : B.Nonempty) (hBD : Disjoint B D)
    (hx : (Finset.univ.filter fun e => G.src e ∈ B ∨ G.tgt e ∈ B).card ≤ B.card) :
    n = 2 ∧ m = 1 := by
  obtain ⟨h1, rfl, hs⟩ := ht
  let S := Bᶜ
  have hDS : D ⊆ S := fun v hv => Finset.mem_compl.mpr fun hb =>
    Finset.disjoint_left.mp hBD hb hv
  -- the edges with an end in `B` are the other edges
  have h2 : (Finset.univ.filter fun e => G.src e ∈ B ∨ G.tgt e ∈ B) = (G.edgeSet S)ᶜ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Graph.mem_edgeSet,
      S]
    tauto
  rw [h2] at hx
  have h3 : S ∩ D = D := Finset.inter_eq_right.mpr hDS
  have h4 : G.edgeSet S ∩ G.edgeSet D = G.edgeSet D := by
    refine Finset.inter_eq_right.mpr fun e he => ?_
    obtain ⟨h5, h6⟩ := (G.mem_edgeSet D e).mp he
    exact (G.mem_edgeSet S e).mpr ⟨hDS h5, hDS h6⟩
  have h5 : B.card + S.card = n := (Finset.card_add_card_compl B).trans (Fintype.card_fin n)
  have h6 := (Finset.card_add_card_compl (G.edgeSet S)).trans (Fintype.card_fin m)
  have h7 := Finset.card_pos.mpr hB
  have h8 : (G.edgeList Finset.univ).length = m := by simp [edgeList]
  have h9 : G.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeSet, edgeList]
  have h10 := hs S
  have h11 := Pairing.edge_bound G hg
  have h12 : (G.edgeSet D).card ≤ (G.edgeSet S).card :=
    h4 ▸ Finset.card_le_card Finset.inter_subset_left
  have h13 := Finset.card_le_card hDS
  have h14 : 0 < S.card := Finset.card_pos.mpr (hd.mono hDS)
  rw [tau, Defect.tau, Graph.tau, loss, h3, h4, ← G.edgeSet_card S] at h10
  rw [tau, Defect.tau, Graph.tau, loss, h8, h9, Finset.univ_inter, Finset.univ_inter,
    Finset.card_univ, Fintype.card_fin] at h1
  generalize S.card = a at *
  generalize B.card = b at *
  generalize (G.edgeSet S).card = x at *
  generalize (G.edgeSet S)ᶜ.card = y at *
  generalize (G.edgeSet D).card = z at *
  generalize h+r+(t+s) = d at *
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast h0
  have hb : (1 : ℤ) ≤ b := by exact_mod_cast h7
  have hy : (y : ℤ) ≤ b := by exact_mod_cast hx
  have hn : (n : ℤ) = b + a := by exact_mod_cast h5.symm
  have hm : (m : ℤ) = x + y := by exact_mod_cast h6.symm
  obtain rfl : x = 0 := by
    by_contra hne
    have h15 := h10 (Nat.pos_of_ne_zero hne)
    have key : ((d : ℤ) - 1) * y ≤ ((d : ℤ) - 1) * b := mul_le_mul_of_nonneg_left hy (by linarith)
    rw [hn, hm] at h1
    nlinarith
  obtain rfl : a = 1 := by omega
  obtain rfl : y = b := by omega
  obtain rfl : z = 0 := by omega
  rw [hn, hm, Nat.sub_eq_zero_of_le h13] at h1
  push_cast at h1
  have h16 : (y : ℤ) = 1 := by linarith
  omega

end HTProof.Graph.Defect.Intrinsic
end
