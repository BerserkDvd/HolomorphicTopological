module

public import HTProof.Universal.IntrinsicLaman

/-!
# No vertex disconnects a Laman graph

Layer U, for statements M4 (b) and M6 of `SPEC.md`, section 8. Let the vertices other than `v` be divided into two
parts with no edge between them. The exponent `τ` is additive if no edge is lost (`tau_modular`). So the exponents of
the two parts, each of them together with `v`, add up to `τ(Γ) + τ({v}) = τ(Γ) - 1`. In a Laman graph `τ(Γ)` is zero,
and the exponent of a set with at least two vertices is not negative. So one of the parts is empty. For a graph with a
defect the exponent contains the number `loss`. It is additive too if `v` is on the defect, or if only one vertex is
on the defect.

In the theorems a function on the vertices has equal values at the two ends of every edge which avoids `v`. The claim
is that it is constant on the vertices other than `v`.

* `Laman.eq_of_adj`: for every vertex `v` of a Laman graph.
* `Defect.Intrinsic.Laman.eq_of_adj`: for a connected tight graph with a defect, as in section 7, and a vertex `v` on
  the defect.
* `Defect.Intrinsic.Laman.eq_of_adj_single`: for every vertex `v` of such a graph, if exactly one vertex is on the
  defect.

If several vertices are on the defect, a vertex in the bulk can disconnect a tight graph. For a defect of the
codimension `c ≥ 1` an example is the path with `c` vertices in the bulk and with both ends on the defect
(`Defect.Intrinsic.laman_path`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

variable {n m H T : ℕ}

/-! ## The exponents of two sets of vertices -/

theorem edgeSet_inter (G : Graph n m) (A B : Finset (Fin n)) :
    G.edgeSet (A ∩ B) = G.edgeSet A ∩ G.edgeSet B := by
  ext e
  simp only [mem_edgeSet, Finset.mem_inter, and_and_and_comm]

/-- The number of the edges in `E` is additive for two sets of vertices with no edge between `A \ B` and `B \ A`. -/
theorem edgeSet_modular (G : Graph n m) {A B : Finset (Fin n)}
    (h : G.edgeSet (A ∪ B) ⊆ G.edgeSet A ∪ G.edgeSet B) (E : Finset (Fin m)) :
    (G.edgeSet (A ∪ B) ∩ E).card + (G.edgeSet (A ∩ B) ∩ E).card =
      (G.edgeSet A ∩ E).card + (G.edgeSet B ∩ E).card := by
  have h1 : G.edgeSet (A ∪ B) = G.edgeSet A ∪ G.edgeSet B := h.antisymm (Finset.union_subset
    (G.edgeSet_mono Finset.subset_union_left) (G.edgeSet_mono Finset.subset_union_right))
  rw [h1, edgeSet_inter, Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right,
    Finset.card_union_add_card_inter]

/-- **The exponent `τ` is additive** for two sets of vertices with no edge between `A \ B` and `B \ A`. In general it is
only submodular (`tau_submodular`). -/
theorem tau_modular (G : Graph n m) {A B : Finset (Fin n)} (h : G.edgeSet (A ∪ B) ⊆ G.edgeSet A ∪ G.edgeSet B) :
    G.tau H T (A ∪ B) + G.tau H T (A ∩ B) = G.tau H T A + G.tau H T B := by
  have h1 := G.edgeSet_modular h Finset.univ
  have h2 := Finset.card_union_add_card_inter A B
  simp only [Finset.inter_univ] at h1
  zify at h1 h2
  unfold tau
  simp only [← edgeSet_card]
  linear_combination ((H + T : ℕ) : ℤ) * h2 - (((H + T : ℕ) : ℤ) - 1) * h1

/-! ## Two parts which meet in one vertex -/

section Cut

variable {G : Graph n m} {v : Fin n} {S : Finset (Fin n)}

/-- Let every edge which avoids `v` have both ends in `S` or none. Then every edge has both ends in `S ∪ {v}` or in
`Sᶜ ∪ {v}`. -/
theorem edgeSet_cut (hS : ∀ e, G.src e ≠ v → G.tgt e ≠ v → (G.src e ∈ S ↔ G.tgt e ∈ S)) :
    G.edgeSet (insert v S ∪ insert v Sᶜ) ⊆ G.edgeSet (insert v S) ∪ G.edgeSet (insert v Sᶜ) := by
  intro e _
  have h := hS e
  simp only [Finset.mem_union, mem_edgeSet, Finset.mem_insert, Finset.mem_compl]
  tauto

private theorem union_cut : insert v S ∪ insert v Sᶜ = Finset.univ := by
  rw [← Finset.insert_union_distrib, Finset.union_compl, Finset.insert_eq_self.mpr (Finset.mem_univ v)]

private theorem inter_cut : insert v S ∩ insert v Sᶜ = {v} := by
  rw [← Finset.insert_inter_distrib, Finset.inter_compl, insert_empty_eq]

end Cut

/-- **No vertex disconnects a Laman graph.** If a function on the vertices has equal values at the two ends of every
edge which avoids `v`, it is constant on the vertices other than `v`. -/
theorem Laman.eq_of_adj {G : Graph n m} (hl : G.Laman H T) (v : Fin n) {α : Type*} (f : Fin n → α)
    (hf : ∀ e, G.src e ≠ v → G.tgt e ≠ v → f (G.src e) = f (G.tgt e)) {x y : Fin n} (hx : x ≠ v) (hy : y ≠ v) :
    f x = f y := by
  classical
  by_contra hne
  let S := Finset.univ.filter fun u => f u = f x
  have h1 := hl.2 (insert v S) (Finset.one_lt_card.mpr ⟨v, by simp, x, by simp [S], hx.symm⟩)
  have h2 := hl.2 (insert v Sᶜ) (Finset.one_lt_card.mpr ⟨v, by simp, y, by simp [S, Ne.symm hne], hy.symm⟩)
  have h3 := G.tau_modular (H := H) (T := T) (edgeSet_cut (v := v) (S := S) fun e h h' => by simp [S, hf e h h'])
  rw [union_cut, inter_cut, hl.1, tau_singleton] at h3
  omega

/-! ## Graphs with vertices on a defect -/

namespace Defect

variable {h t r s : ℕ} {D : Finset (Fin n)}

/-- The number `loss` is additive for two sets with a common vertex on the defect. -/
theorem loss_modular {A B : Finset (Fin n)} {v : Fin n} (hv : v ∈ D) (h : v ∈ A ∩ B) :
    loss D (A ∪ B) r s + loss D (A ∩ B) r s = loss D A r s + loss D B r s := by
  have h1 := Finset.card_union_add_card_inter (A ∩ D) (B ∩ D)
  rw [← Finset.union_inter_distrib_right, ← Finset.inter_inter_distrib_right] at h1
  have h2 : 0 < (A ∩ B ∩ D).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨h, hv⟩⟩
  have h3 : (A ∩ B ∩ D).card ≤ (A ∩ D).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_left)
  have h4 : (A ∩ B ∩ D).card ≤ (B ∩ D).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
  unfold loss
  rw [← add_mul, ← add_mul]
  congr 1
  omega

namespace Intrinsic

variable {G : Graph n m} {E : Finset (Fin m)}

/-- The exponent of one vertex, on the defect or in the bulk. -/
theorem tau_singleton (v : Fin n) : tau D G E {v} h t r s = -1 := by
  have h1 : G.edgeSet {v} = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
    simp only [mem_edgeSet, Finset.mem_singleton] at he
    exact G.src_ne_tgt e (he.1.trans he.2.symm)
  have h2 : (({v} : Finset (Fin n)) ∩ D).card - 1 = 0 := Nat.sub_eq_zero_of_le
    ((Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton v))
  rw [tau, Defect.tau, Graph.tau_singleton, loss, h1, h2]
  simp

/-- **The exponent `τ` is additive** for two sets of vertices with no edge between `A \ B` and `B \ A`, if the number
`loss` is additive. The set `E` of the defect edges is arbitrary. -/
theorem tau_modular {A B : Finset (Fin n)} (he : G.edgeSet (A ∪ B) ⊆ G.edgeSet A ∪ G.edgeSet B)
    (hD : loss D (A ∪ B) r s + loss D (A ∩ B) r s = loss D A r s + loss D B r s) :
    tau D G E (A ∪ B) h t r s + tau D G E (A ∩ B) h t r s =
      tau D G E A h t r s + tau D G E B h t r s := by
  have h1 := G.tau_modular (H := h + r) (T := t + s) he
  have h2 := G.edgeSet_modular he E
  zify at h2 hD
  unfold tau Defect.tau
  linear_combination h1 - hD + ((r : ℤ) + s) * h2

/-- The common part of the next two theorems: the claim follows if the number `loss` is additive for any two sets which
contain `v`. -/
theorem Laman.eq_of_loss (hl : Laman D G E h t r s) (hg : G.Connected) {v : Fin n}
    (hD : ∀ A B : Finset (Fin n), v ∈ A ∩ B →
      loss D (A ∪ B) r s + loss D (A ∩ B) r s = loss D A r s + loss D B r s) {α : Type*} (f : Fin n → α)
    (hf : ∀ e, G.src e ≠ v → G.tgt e ≠ v → f (G.src e) = f (G.tgt e)) {x y : Fin n} (hx : x ≠ v) (hy : y ≠ v) :
    f x = f y := by
  classical
  by_contra hne
  -- the graph is connected, so a vertex `z ≠ v` in `S` is an end of an edge
  have key (S : Finset (Fin n)) (hS : ∀ e, G.src e ≠ v → G.tgt e ≠ v → (G.src e ∈ S ↔ G.tgt e ∈ S)) {z : Fin n}
      (hz : z ≠ v) (hzS : z ∈ S) : 0 ≤ tau D G E (insert v S) h t r s := by
    obtain ⟨u, ⟨e, he⟩, -⟩ := (hg z v).cases_head.resolve_left hz
    refine hl.2.2 _ (List.length_pos_of_mem ((G.mem_edgeList _ e).mpr ?_))
    have h1 := hS e
    simp only [Finset.mem_insert]
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  let S := Finset.univ.filter fun u => f u = f x
  have hS (e) (h1 : G.src e ≠ v) (h2 : G.tgt e ≠ v) : G.src e ∈ S ↔ G.tgt e ∈ S := by simp [S, hf e h1 h2]
  have h1 := key S hS hx (by simp [S])
  have h2 := key Sᶜ (fun e h h' => by rw [Finset.mem_compl, Finset.mem_compl, hS e h h']) hy
    (by simp [S, Ne.symm hne])
  have h3 := tau_modular (E := E) (h := h) (t := t) (edgeSet_cut hS) (hD _ _ (by simp))
  rw [union_cut, inter_cut, hl.1, tau_singleton] at h3
  omega

/-- **No vertex on the defect disconnects a tight graph.** If a function on the vertices has equal values at the two
ends of every edge which avoids `v`, it is constant on the vertices other than `v`. -/
theorem Laman.eq_of_adj (hl : Laman D G E h t r s) (hg : G.Connected) {v : Fin n} (hv : v ∈ D) {α : Type*}
    (f : Fin n → α) (hf : ∀ e, G.src e ≠ v → G.tgt e ≠ v → f (G.src e) = f (G.tgt e)) {x y : Fin n} (hx : x ≠ v)
    (hy : y ≠ v) : f x = f y :=
  hl.eq_of_loss hg (fun _ _ => loss_modular hv) f hf hx hy

/-- **One vertex on the defect.** Then no vertex disconnects a tight graph, also no vertex in the bulk. -/
theorem Laman.eq_of_adj_single (hl : Laman D G E h t r s) (hg : G.Connected) (hd : D.card = 1) (v : Fin n)
    {α : Type*} (f : Fin n → α) (hf : ∀ e, G.src e ≠ v → G.tgt e ≠ v → f (G.src e) = f (G.tgt e)) {x y : Fin n}
    (hx : x ≠ v) (hy : y ≠ v) : f x = f y := by
  have h1 (A : Finset (Fin n)) : loss D A r s = 0 := by
    rw [loss, Nat.sub_eq_zero_of_le ((Finset.card_le_card Finset.inter_subset_right).trans_eq hd), zero_mul]
  exact hl.eq_of_loss hg (fun A B _ => by simp only [h1]) f hf hx hy

/-- **A path with both ends on the defect is tight** if the number of its other vertices is the codimension
`r + s ≥ 1` of the defect. The vertices of the path are `0, 1, …, c + 1`. The hypothesis `hG` says that the edges are
those of the path, in any order and with any directions. Each of the vertices in the bulk disconnects the path. -/
theorem laman_path {c m : ℕ} {G : Graph (c + 2) m} (hc : r + s = c) (h0 : 0 < c)
    (hG : ∀ A : Finset (Fin (c + 2)), (G.edgeSet A).card =
      ∑ i : Fin (c + 1), if i.castSucc ∈ A ∧ i.succ ∈ A then 1 else 0) :
    Laman {0, Fin.last (c + 1)} G ∅ h t r s := by
  let D : Finset (Fin (c + 2)) := {0, Fin.last (c + 1)}
  -- `x A` is the number of the edges with one end in `A`
  let x (A : Finset (Fin (c + 2))) : ℕ := ∑ i : Fin (c + 1), if i.castSucc ∈ A ↔ i.succ ∈ A then 0 else 1
  have h1 (A : Finset (Fin (c + 2))) : 2 * A.card = 2 * (G.edgeSet A).card + x A + (A ∩ D).card := by
    have h2 : A.card = ∑ v, if v ∈ A then 1 else 0 := by simp
    have h3 : (A ∩ D).card = (if 0 ∈ A then 1 else 0) + if Fin.last (c + 1) ∈ A then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_pair Fin.last_pos.ne]
    have h4 : (∑ i : Fin (c + 1), if i.succ ∈ A then 1 else 0) +
        (∑ i : Fin (c + 1), if i.castSucc ∈ A then 1 else 0) = 2 * (G.edgeSet A).card + x A := by
      rw [hG, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h5 : i.castSucc ∈ A <;> by_cases h6 : i.succ ∈ A <;> simp [h5, h6]
    have h5 := h2.trans (Fin.sum_univ_succ _)
    have h6 := h2.trans (Fin.sum_univ_castSucc _)
    omega
  have h2 {A : Finset (Fin (c + 2))} (hx : x A = 0) (h : A.Nonempty) : A = Finset.univ := by
    have h3 (v) : v ∈ A ↔ 0 ∈ A := by
      induction v using Fin.induction with
      | zero => rfl
      | succ i ih => simpa [ih, iff_comm] using Finset.sum_eq_zero_iff.mp hx i (Finset.mem_univ i)
    obtain ⟨v, hv⟩ := h
    exact Finset.eq_univ_of_forall fun u => (h3 u).mpr ((h3 v).mp hv)
  -- `a` is the number of the components of `A`
  have h3 {A : Finset (Fin (c + 2))} {a : ℕ} (ha : A.card = (G.edgeSet A).card + a) : tau D G ∅ A h t r s =
      (h + t + c) * ((a : ℤ) - 1) + (G.edgeSet A).card - 1 - (((A ∩ D).card - 1 : ℕ) : ℤ) * c := by
    have h4 : (r : ℤ) + s = c := by exact_mod_cast hc
    rw [tau, Defect.tau, Graph.tau, loss, ← edgeSet_card, ha, Finset.inter_empty, Finset.card_empty]
    push_cast
    linear_combination ((a : ℤ) - 1 - ((A ∩ D).card - 1 : ℕ)) * h4
  have hD : D.card = 2 := Finset.card_pair Fin.last_pos.ne
  have h4 : (G.edgeSet Finset.univ).card = c + 1 := by rw [hG]; simp
  have h5 : tau D G ∅ Finset.univ h t r s = 0 := by
    rw [h3 (a := 1) (by rw [Finset.card_univ, Fintype.card_fin, h4]), Finset.univ_inter, hD, h4]
    push_cast
    ring
  refine ⟨h5, (Finset.card_eq_zero.mp ((hG D).trans (Finset.sum_eq_zero fun i _ => ite_eq_right ?_))).symm,
    fun A hA => ?_⟩
  · simp only [D, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
      Fin.val_last]
    omega
  · by_cases hu : A = Finset.univ
    · exact hu ▸ h5.ge
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hA
    have h6 : x A ≠ 0 := fun h => hu (h2 h ⟨_, ((G.mem_edgeList A e).mp he).1⟩)
    have h7 := h1 A
    have h8 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := A))).trans_eq hD
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show (G.edgeSet A).card + ((A ∩ D).card - 1 + 1) ≤ A.card by omega)
    rw [h3 (hj.trans (add_assoc _ _ _))]
    rw [← edgeSet_card] at hA
    have h9 : 0 ≤ ((h : ℤ) + t) * (((A ∩ D).card - 1 : ℕ) + j) + c * j := by positivity
    push_cast at h9 ⊢
    linarith

end Intrinsic

end Defect

end HTProof.Graph
end
