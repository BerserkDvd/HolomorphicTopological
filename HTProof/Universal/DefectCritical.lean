module

public import HTProof.Universal.DefectPartition

/-!
# Equality in the power counting

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Take `N ≥ 1` edges of a graph
`Γ` with the vertices `D` on the defect. Let `ρ` be their rank in `Γ`, and `ρ'` their rank in the
graph in which the vertices in `D` are identified. If the restricted product of the propagators is
not identically zero (`Survives`), then

  `(d-1) N + 1 ≤ (h+t) ρ + (r+s) ρ'`,  where `d = h+r+t+s`.

`covered_of_rank` says when equality is possible: then the `N` edges all belong to the induced graph
`Γ[C]` of one set `C` of vertices with `τ(Γ[C]) = 0` (`Covered`).

For the proof the vertices are divided into classes, such that the two ends of each of the `N` edges
are in the same class (`DefectPartition.lean`). The right side minus `(d-1) N` is at least the sum
of the numbers `cost` of the classes. A class which contains one of the edges contributes at least
`τ + 1` with `τ ≥ 0` (`cell_bound`), so in the case of equality there is only one such class, and
its `τ` is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- The class with the representative `v`, where `a` maps every vertex to the representative of its
class. -/
def cells (a : Fin n → Fin n) (v : Fin n) := Finset.univ.filter fun w => a w = v

/-- The number of the vertices in the class with the representative `v` which do not lie in `D` and
are different from `v`. -/
def count (a : Fin n → Fin n) (D : Finset (Fin n)) (v : Fin n) :=
  ((freeSet a D).filter fun w => a w = v).card

/-- The class with the representative `v` consists of `v`, the vertices counted by `count`, and the
vertices in `D` other than `v`, if the vertices in `D` have their representatives in `D`. -/
theorem count_eq (a : Fin n → Fin n)
    (hd : ∀ v ∈ D, a v ∈ D) (v : Fin n) (hv : a v = v) :
    count a D v + ((cells a v ∩ D).card - 1) + 1 = (cells a v).card := by
  have he : (freeSet a D).filter (fun w => a w = v) = (cells a v \ D).erase v := by
    ext w
    simp only [freeSet,cells,Finset.mem_filter,Finset.mem_univ,Finset.mem_erase,
      Finset.mem_sdiff,true_and]
    by_cases h : a w = v
    · simp [h,ne_comm,and_comm]
    · simp [h]
  have hi := Finset.card_sdiff_add_card_inter (cells a v) D
  have hm : v ∈ cells a v := by simp [cells,hv]
  rw [count,he]
  by_cases h : v ∈ D
  · have hp := Finset.card_pos.mpr (show (cells a v ∩ D).Nonempty from
      ⟨v,Finset.mem_inter.mpr ⟨hm,h⟩⟩)
    rw [Finset.erase_eq_of_notMem (fun hh => (Finset.mem_sdiff.mp hh).2 h)]
    omega
  · have he' : cells a v ∩ D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hD⟩ := Finset.mem_inter.mp hi
      exact h ((Finset.mem_filter.mp hi).2 ▸ hd i hD)
    have hv' : v ∈ cells a v \ D := Finset.mem_sdiff.mpr ⟨hm,h⟩
    have hp := Finset.card_pos.mpr (show (cells a v \ D).Nonempty from ⟨v,hv'⟩)
    rw [he',Finset.card_empty] at hi
    rw [he',Finset.card_empty,Finset.card_erase_of_mem hv']
    omega

/-- The contribution of the class with the representative `v` to the right side of the inequality
for the ranks minus `(d-1) k`, if the class contains `k` of the edges. Here `d = h+r+t+s` is the
dimension of the bulk. -/
def cost (a : Fin n → Fin n) (D : Finset (Fin n)) (h t r s : ℕ) (v : Fin n) (k : ℕ) : ℤ :=
  (↑(h+t : ℕ) : ℤ) * count a ∅ v + (↑(r+s : ℕ) : ℤ) * count a D v -
    ((↑(h+t+(r+s) : ℕ) : ℤ)-1) * k

/-- A class `C` which contains a nonempty set of edges satisfies `0 ≤ τ(Γ[C])`, and its contribution
is at least `τ(Γ[C]) + 1`. -/
theorem cell_bound (hv : Survives D G h t r s) (hc : 0 < r+s)
    (a : Fin n → Fin n) (ha : ∀ v, a (a v) = a v) (hd : ∀ v ∈ D, a v ∈ D)
    (v : Fin n) (E : Finset (Fin m)) (hne : E.Nonempty)
    (he : E ⊆ (G.edgeList (cells a v)).toFinset) :
    0 ≤ tau D G (cells a v) h t r s ∧
    tau D G (cells a v) h t r s + 1 ≤ cost a D h t r s v E.card := by
  obtain ⟨e,he'⟩ := hne
  have hp := List.mem_toFinset.mp (he he')
  have hfix : a v = v := by
    have h := (Finset.mem_filter.mp ((G.mem_edgeList _ e).mp hp).1).2
    exact h ▸ ha (G.src e)
  have h0 := count_eq (D := ∅) a (by simp) v hfix
  simp only [Finset.inter_empty,Finset.card_empty,Nat.zero_sub,add_zero] at h0
  have h1 := count_eq a hd v hfix
  have h2 := (Finset.card_le_card he).trans (List.toFinset_card_le _)
  have h3 := Nat.mul_le_mul_left (h+t+(r+s)-1) h2
  refine ⟨hv.sparse _ (List.length_pos_of_mem hp),?_⟩
  rw [tau,Graph.tau,cost,loss]
  zify [show 1 ≤ h+t+(r+s) by omega] at h0 h1 h3
  push_cast
  nlinarith

/-- The edges in `S` belong to the induced graph `Γ[C]` of a set `C` of vertices with
`τ(Γ[C]) = 0`. -/
def Covered (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ) (S : Finset (Fin m)) :=
  ∃ C, tau D G C h t r s = 0 ∧ S ⊆ (G.edgeList C).toFinset

/-- **Equality in the inequality for the ranks.** Let the restricted product of the propagators not
vanish identically. If the first `N ≥ 1` edges in the order `σ` do not satisfy the strict
inequality, they belong to `Γ[C]` for a set `C` of vertices with `τ(Γ[C]) = 0`. -/
theorem covered_of_rank (hv : Survives D G h t r s) (hc : 0 < r+s)
    (ho : Off D G) (σ : Equiv.Perm (Fin m)) (N : ℕ)
    (S : Finset (Fin m)) (hs : S.Nonempty) (hp : ∀ i, σ i ∈ S ↔ i.val < N)
    (hr : (h+t)*rk (G.lift.permEdges σ) N + (r+s)*rk ((pinned D G ho).permEdges σ) N +
      S.card < (h+t+(r+s))*S.card + 2) : Covered D G h t r s S := by
  obtain ⟨a,ha,hd,hedge,hA,hB⟩ := partition ho σ N
  let E := fun v => S.filter fun e => a (G.src e) = v
  have he (v) : E v ⊆ (G.edgeList (cells a v)).toFinset := by
    intro e he
    obtain ⟨hs,hv⟩ := Finset.mem_filter.mp he
    have ha' : a (G.src e) = a (G.tgt e) := by
      simpa using hedge (σ.symm e) ((hp _).mp (by simpa))
    simp [G.mem_edgeList,cells,← ha',hv]
  let F := fun v => cost a D h t r s v (E v).card
  have hF (v) : 0 ≤ F v := by
    by_cases hne : (E v).Nonempty
    · obtain ⟨h0,h1⟩ := cell_bound hv hc a ha hd v _ hne (he v)
      exact (h0.trans (by omega : _ ≤ tau D G (cells a v) h t r s + 1)).trans h1
    · simp only [F,cost,Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,
        Nat.cast_zero,mul_zero,sub_zero]
      positivity
  have hsum (D : Finset (Fin n)) : ∑ v, count a D v = (freeSet a D).card :=
    (Finset.card_eq_sum_card_fiberwise (s := freeSet a D) (t := Finset.univ) (f := a)
      (fun _ _ => Finset.mem_univ _)).symm
  have hE : ∑ v, (E v).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := fun e => a (G.src e))
      (fun _ _ => Finset.mem_univ _)).symm
  have htotal : ∑ v, F v ≤ 1 := by
    simp only [F,cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Nat.cast_sum,hsum,hE]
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
      0 ≤ tau D G (cells a w) h t r s ∧ tau D G (cells a w) h t r s + 1 ≤ F w :=
    cell_bound hv hc a ha hd w _ hw (he w)
  have h1 := hb v hne
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at htotal
  have h0 := Finset.sum_nonneg (s := Finset.univ.erase v) (fun i _ => hF i)
  refine ⟨cells a v,by omega,fun i hi => he v (Finset.mem_filter.mpr ⟨hi,?_⟩)⟩
  by_contra h
  have h2 := hb (a (G.src i)) ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have h3 := Finset.single_le_sum (f := F) (fun i _ => hF i)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  omega

end HTProof.Graph.Defect
end
