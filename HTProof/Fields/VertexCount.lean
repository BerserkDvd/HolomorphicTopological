module

public import HTProof.Analysis.PolynomialCoefficients
public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.IntrinsicColor
public import HTProof.Fields.JetWord
public import HTProof.Fields.SurvivorMatching
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The number of vertices with only bulk letters

Layer F, for statement D12 of `SPEC.md`. Consider a connected graph with bulk and defect vertices in
which every edge between two defect vertices is an edge of the defect. Then a defect vertex with
only letters of the bulk fields is joined to a bulk vertex. So there are at most as many such
vertices as letters at the bulk vertices (`card_le_letters`). Let all other vertices have
coefficients in an ideal, and let `S` be the set of the vertices with coefficients in the ideal. If
the words at the bulk vertices have at most `M` letters, the graph has at most `|S| (1 + M)`
vertices (`card_le_small`). If the ideal is nilpotent, the product of the coefficients is zero for a
graph with many vertices (`Koszul.collect_mem_pow`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator
open scoped Classical

/-- **The product of the coefficients of a tuple** lies in the power `I ^ b` of a two-sided ideal if
at least `b` of the coefficients are in `I`. The other coefficients are arbitrary. -/
theorem Koszul.collect_mem_pow {R : Type} [Ring R] [Algebra ℂ R] {n b : ℕ} (f t : Fin n → ℕ)
    (r : Fin n → R) {I : Ideal R} [I.IsTwoSided]
    (hb : b ≤ (Finset.univ.filter fun i => r i ∈ I).card) : collect f t r Finset.univ ∈ I ^ b := by
  have h := prod_mem_pow_sum I r (indices Finset.univ)
  rw [indices_univ, List.map_ofFn, List.map_ofFn, List.sum_ofFn] at h
  rw [collect, indices_univ, List.map_ofFn, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (hb.trans_eq (Finset.card_filter _ _)) h)

/-- The number of letters at a vertex is the length of its word. -/
theorem Operator.JetWord.card_owner {ι : Type} {n H : ℕ} (x : Fin n → JetWord ι H) (v : Fin n) :
    (Finset.univ.filter fun i => JetWord.owner x i = v).card = (x v).len := by
  have h : (Finset.univ.filter fun i => JetWord.owner x i = v) =
      Finset.univ.map ⟨JetWord.place x v, (JetWord.place_strict x v).injective⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨JetWord.place_surj x, fun ⟨j, hj⟩ => hj ▸ JetWord.owner_place x v j⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- If all free letters of a connected graph with at least two vertices are at one vertex, their
number is less than the number of letters at this vertex. -/
theorem unused_lt_len {ι : Type} {n H : ℕ} (x : Fin (n+1) → JetWord ι H)
    (q : Matching (JetWord.owner x)) (hq : (graph q).Connected) {u v : Fin (n+1)} (huv : v ≠ u)
    (h : ∀ i, freeOwner q i = v) : (unused q).card < (x v).len := by
  obtain ⟨d, hd, l, hl, h1⟩ := exists_paired q hq huv
  rw [← JetWord.card_owner x v]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      fun h2 => (Finset.mem_filter.mp h2).2 d hd hl⟩)
  obtain ⟨j, rfl⟩ := freeLabel_surj q hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j⟩

namespace Defect.Intrinsic

variable {ι κ : Type} {k n : ℕ} {D : Finset (Fin (n+1))}

/-- **The number of defect vertices with only bulk letters** is at most the number of letters at the
bulk vertices, if the graph is connected and has a bulk vertex, and if all its edges between two
defect vertices are edges of the defect. -/
theorem card_le_letters {w : Fin k → Fin (n+1)} {a : Fin k → ι ⊕ κ} (p : Matching w)
    (hg : (graph p).Connected) (hu : Dᶜ.Nonempty) (hc : colors D w a p = (graph p).edgeSet D)
    {Z : Finset (Fin (n+1))} (hZ : Z ⊆ D) (hb : ∀ i, w i ∈ Z → (a i).isLeft) :
    Z.card ≤ (Finset.univ.filter fun i => w i ∉ D).card := by
  -- a vertex of `Z` is related to the bulk letters `i` which are paired with one of its letters `j`
  refine Finset.card_le_card_of_forall_subsingleton
    (fun z i => ∃ e ∈ p.val, i ∈ ends e ∧ ∃ j ∈ ends e, j ≠ i ∧ w j = z) (fun z hz => ?_) ?_
  · obtain ⟨v, hv⟩ := hu
    obtain ⟨e, he, j, hj, rfl⟩ := exists_paired p hg
      (show z ≠ v from fun h => Finset.mem_compl.mp hv (h ▸ hZ hz))
    have h1 : ¬ internal w D e := fun h => by
      obtain ⟨m, rfl⟩ := label_surj p e he
      obtain ⟨_, h2, h3⟩ := (Finset.mem_filter.mp (hc ▸ (label_internal D p m).mp h :
        m ∈ colors D w a p)).2
      have h4 := Sum.isRight_eq_false.mpr (hb j hz)
      simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp_all
    have h2 := (p.prop.ordered e he).ne
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h1 ⟨hZ hz, h⟩⟩,
        e, he, by simp [ends], _, by simp [ends], h2, rfl⟩
    · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h1 ⟨h, hZ hz⟩⟩,
        e, he, by simp [ends], _, by simp [ends], h2.symm, rfl⟩
  · rintro i - _ ⟨-, e, he, hi, j, hj, hn, rfl⟩ _ ⟨-, e', he', hi', j', hj', hn', rfl⟩
    obtain rfl : e = e' := by_contra fun h =>
      Finset.disjoint_left.mp (p.prop.unique e he e' he' h) hi hi'
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi hj hj'
    exact congrArg w (by grind)

/-- **The number of vertices with small coefficients.** For a graph as in `card_le_letters` let `S`
contain all bulk vertices and all defect vertices with a letter of the fields on the defect. If the
words at the bulk vertices have at most `M` letters, the graph has at most `|S| (1 + M)`
vertices. -/
theorem card_le_small {H : ℕ} {x : Fin (n+1) → JetWord (ι ⊕ κ) H}
    (p : Matching (JetWord.owner x)) (hg : (graph p).Connected) (hu : Dᶜ.Nonempty)
    (hc : colors D (JetWord.owner x) (JetWord.labels x) p = (graph p).edgeSet D)
    {S : Finset (Fin (n+1))} (hS : ∀ v ∉ S, v ∈ D ∧ ∀ j, ((x v).label j).isLeft)
    {M : ℕ} (hM : ∀ v ∉ D, (x v).len ≤ M) : n+1 ≤ S.card * (1+M) := by
  have h1 : Sᶜ.card ≤ (Finset.univ.filter fun i => JetWord.owner x i ∉ D).card :=
    card_le_letters p hg hu hc (fun v hv => (hS v (Finset.mem_compl.mp hv)).1)
      fun i hi => (hS _ (Finset.mem_compl.mp hi)).2 _
  have h2 : (Finset.univ.filter fun i => JetWord.owner x i ∉ D).card ≤ M * Dᶜ.card :=
    Finset.card_le_mul_card_image_of_maps_to
      (fun i hi => Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2) _ fun v hv =>
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans_eq
          (JetWord.card_owner x v)).trans (hM v (Finset.mem_compl.mp hv))
  have h3 : Dᶜ.card ≤ S.card := Finset.card_le_card fun v hv =>
    by_contra fun h => Finset.mem_compl.mp hv (hS v h).1
  have h4 := S.card_add_card_compl
  rw [Fintype.card_fin] at h4
  nlinarith

end Defect.Intrinsic
end HTProof.Pairing
end
