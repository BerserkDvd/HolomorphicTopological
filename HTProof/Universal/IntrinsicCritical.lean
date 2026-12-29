module

public import HTProof.Universal.DefectCritical
public import HTProof.Universal.IntrinsicPartition
public import HTProof.Universal.IntrinsicLaman

/-!
# Sets of edges with the smallest possible rank lie in a set of vertices with `τ = 0`

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Consider a graph with vertices
on a defect of positive dimension, whose defect edges are all edges between vertices on the defect.
Let `τ ≥ 0` for every induced graph with an edge. Let `S` be the set of the first `N ≥ 1` edges in
some order, and let `K` of them be bulk edges. If the two sides of the inequality `Rank` for `S` are
equal, there is a set `C` of vertices with `τ(G[C]) = 0` such that all edges in `S` belong to `G[C]`
(`Covered`, `covered_of_rank`).

For the proof the vertices are divided into classes, such that the ends of an edge in `S` are in the
same class. The cost of a class is the number of the directions in which its vertices can move
relative to one of them, minus `h+t-1` for each edge of `S` in the class, and minus `r+s` more for
each bulk edge among these (`cost`). It is at least one more than the exponent `τ` of the class if
the class contains an edge of `S` (`cell_bound`), and by assumption the sum of all costs is at most
one. So only one class contains edges of `S`, and its exponent is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- The cost of the class of the vertex `v`, for a map `a` which sends every vertex to the
representative of its class: `h+t` for every other vertex of the class and `r+s` for each of those
in the bulk, minus `h+t-1` for each of the `k` edges and `r+s` for each of the `l` bulk edges in the
class. -/
def cost (a : Fin n → Fin n) (D : Finset (Fin n)) (h t r s : ℕ) (v : Fin n) (k l : ℕ) : ℤ :=
  (↑(h+t : ℕ) : ℤ) * Defect.count a ∅ v + (↑(r+s : ℕ) : ℤ) * Defect.count a D v -
    ((↑(h+t : ℕ) : ℤ)-1) * k - (↑(r+s : ℕ) : ℤ) * l

/-- The exponent `τ` of a class which contains an edge of `E` is not negative, and it is at most the
cost of the class minus one. -/
theorem cell_bound (hv : Sparse D G (G.edgeSet D) h t r s) (ht : 0 < h+t)
    (a : Fin n → Fin n) (ha : ∀ v, a (a v) = a v) (hd : ∀ v ∈ D, a v ∈ D)
    (v : Fin n) (E : Finset (Fin m)) (hne : E.Nonempty)
    (he : E ⊆ (G.edgeList (cells a v)).toFinset) :
    0 ≤ tau D G (G.edgeSet D) (cells a v) h t r s ∧
    tau D G (G.edgeSet D) (cells a v) h t r s + 1 ≤ cost a D h t r s v E.card (E \ G.edgeSet D).card := by
  obtain ⟨e,he'⟩ := hne
  have hp := List.mem_toFinset.mp (he he')
  have hfix : a v = v := by
    have h := (Finset.mem_filter.mp ((G.mem_edgeList _ e).mp hp).1).2
    exact h ▸ ha (G.src e)
  have h0 := count_eq (D := ∅) a (by simp) v hfix
  simp only [Finset.inter_empty,Finset.card_empty,Nat.zero_sub,add_zero] at h0
  have h1 := count_eq a hd v hfix
  have h2 := (Finset.card_le_card he).trans (List.toFinset_card_le _)
  have h3 := Nat.mul_le_mul_left (h+t-1) h2
  have h4 : (E \ G.edgeSet D).card ≤ (G.edgeSet (cells a v) \ G.edgeSet D).card :=
    Finset.card_le_card (fun _ hi => Finset.mem_sdiff.mpr
      ⟨he (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩)
  have h5 := Nat.mul_le_mul_left (r+s) h4
  have h6 := Finset.card_sdiff_add_card_inter (G.edgeSet (cells a v)) (G.edgeSet D)
  rw [edgeSet_card] at h6
  refine ⟨hv _ (List.length_pos_of_mem hp),?_⟩
  rw [tau,Defect.tau,Graph.tau,cost,loss]
  zify [show 1 ≤ h+t by omega] at h0 h1 h3 h5 h6
  push_cast
  nlinarith only [h0,h1,h3,h5,h6]

/-- The edges in `S` belong to the induced graph of a set of vertices with `τ = 0`. -/
def Covered (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (h t r s : ℕ) (S : Finset (Fin m)) :=
  ∃ C, tau D G E C h t r s = 0 ∧ S ⊆ (G.edgeList C).toFinset

/-- **Sets of edges with the smallest possible rank.** If the inequality `Rank` is not strict for
the set `S` of the first edges in an order `σ`, these edges belong to the induced graph of a set of
vertices with `τ = 0`. The defect has positive dimension. -/
theorem covered_of_rank (hv : Sparse D G (G.edgeSet D) h t r s) (ht : 0 < h+t)
    (σ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin (G.edgeSet D)ᶜ.card))
    {N K : ℕ} (hf : Prefix (clocks D G) σ ρ N K) (hk : K ≤ (G.edgeSet D)ᶜ.card)
    (S : Finset (Fin m)) (hs : S.Nonempty) (hp : ∀ i, σ i ∈ S ↔ i.val < N)
    (hr : (h+t)*rk (G.lift.permEdges σ) N + (r+s)*rk ((G.contract D).permEdges ρ) K +
      S.card < (h+t)*S.card + (r+s)*K + 2) : Covered D G (G.edgeSet D) h t r s S := by
  obtain ⟨a,ha,hd,hedge,hA,hB⟩ := partition σ ρ hf
  let E := fun v => S.filter fun e => a (G.src e) = v
  have he (v) : E v ⊆ (G.edgeList (cells a v)).toFinset := by
    intro e he
    obtain ⟨hs,hv⟩ := Finset.mem_filter.mp he
    have ha' : a (G.src e) = a (G.tgt e) := by
      simpa using hedge (σ.symm e) ((hp _).mp (by simpa))
    simp [G.mem_edgeList,cells,← ha',hv]
  let F := fun v => cost a D h t r s v (E v).card (E v \ G.edgeSet D).card
  have hF (v) : 0 ≤ F v := by
    by_cases hne : (E v).Nonempty
    · obtain ⟨h0,h1⟩ := cell_bound hv ht a ha hd v _ hne (he v)
      exact (h0.trans (by omega : _ ≤ tau D G (G.edgeSet D) (cells a v) h t r s + 1)).trans h1
    · simp only [F,cost,Finset.not_nonempty_iff_eq_empty.mp hne,Finset.empty_sdiff,Finset.card_empty,
        Nat.cast_zero,mul_zero,sub_zero]
      positivity
  have hsum (D : Finset (Fin n)) : ∑ v, Defect.count a D v = (freeSet a D).card :=
    (Finset.card_eq_sum_card_fiberwise (s := freeSet a D) (t := Finset.univ) (f := a)
      (fun _ _ => Finset.mem_univ _)).symm
  have hE : ∑ v, (E v).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := fun e => a (G.src e))
      (fun _ _ => Finset.mem_univ _)).symm
  have hB' : ∑ v, (E v \ G.edgeSet D).card = K := by
    have heq (v) : E v \ G.edgeSet D = (S \ G.edgeSet D).filter fun e => a (G.src e) = v := by
      ext
      simp [E,and_assoc,and_left_comm,and_comm]
    simp only [heq]
    rw [← Finset.card_eq_sum_card_fiberwise (s := S \ G.edgeSet D) (t := Finset.univ)
      (f := fun e => a (G.src e)) (fun _ _ => Finset.mem_univ _)]
    let L := (List.finRange m).filter fun i => (σ.symm i).val < N
    have hl : (L.filter fun e => e ∉ G.edgeSet D).toFinset = S \ G.edgeSet D := by
      ext i
      have hi : i ∈ S ↔ (σ.symm i).val < N := by simpa using hp (σ.symm i)
      simp [L,hi,and_comm]
    rw [← hl,List.toFinset_card_of_nodup (((List.nodup_finRange _).filter _).filter _)]
    exact prefix_count D G σ ρ hf hk
  have htotal : ∑ v, F v ≤ 1 := by
    simp only [F,cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Nat.cast_sum,hsum,hE,hB']
    have h := (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (h+t) hA)
      (Nat.mul_le_mul_left (r+s) hB)) S.card).trans_lt hr
    zify at h
    push_cast
    apply Int.le_of_lt_add_one
    linarith
  obtain ⟨e,he'⟩ := hs
  let v := a (G.src e)
  have hne : (E v).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he',rfl⟩⟩
  have hb (w) (hw : (E w).Nonempty) :
      0 ≤ tau D G (G.edgeSet D) (cells a w) h t r s ∧ tau D G (G.edgeSet D) (cells a w) h t r s + 1 ≤ F w :=
    cell_bound hv ht a ha hd w _ hw (he w)
  have h1 := hb v hne
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at htotal
  have h0 := Finset.sum_nonneg (s := Finset.univ.erase v) (fun i _ => hF i)
  refine ⟨cells a v,by omega,fun i hi => he v (Finset.mem_filter.mpr ⟨hi,?_⟩)⟩
  by_contra h
  have h2 := hb (a (G.src i)) ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have h3 := Finset.single_le_sum (f := F) (fun i _ => hF i)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  omega

end HTProof.Graph.Defect.Intrinsic
end
