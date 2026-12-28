module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The greedy K basis of an ordered family of vectors

Layer A of `SPEC.md`: no graph and no field appears here.

For vectors `b 0, …, b (m - 1)`, the greedy set takes `e` when `b e` is not in the span of the
earlier vectors. The vectors of the greedy set are linearly independent
(`linearIndepOn_greedy`), and every `b e` is in the span of those of the greedy set with index
at most `e` (`mem_span_greedy`).
-/

@[expose] public section

namespace HTProof

variable (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ}

open Classical in
/-- The greedy set of an ordered family of vectors: the indices whose vector is not in the span
of the earlier ones. -/
noncomputable def greedy (b : Fin m → V) : Finset (Fin m) :=
  Finset.univ.filter fun e => b e ∉ Submodule.span K (b '' {k | k < e})

theorem mem_greedy (b : Fin m → V) (e : Fin m) :
    e ∈ greedy K b ↔ b e ∉ Submodule.span K (b '' {k | k < e}) := by
  simp [greedy]

/-- Every vector is in the span of the greedy vectors with index at most its own. -/
theorem mem_span_greedy (b : Fin m → V) (e : Fin m) :
    b e ∈ Submodule.span K (b '' {j | j ∈ greedy K b ∧ j ≤ e}) := by
  have h : ∀ N : ℕ, ∀ e : Fin m, e.val < N →
      b e ∈ Submodule.span K (b '' {j | j ∈ greedy K b ∧ j ≤ e}) := by
    intro N
    induction N with
    | zero => intro e he; exact absurd he (Nat.not_lt_zero _)
    | succ N ih =>
      intro e he
      by_cases hg : e ∈ greedy K b
      · exact Submodule.subset_span ⟨e, ⟨hg, le_rfl⟩, rfl⟩
      · have hmem : b e ∈ Submodule.span K (b '' {k | k < e}) := by
          by_contra hne
          exact hg ((mem_greedy K b e).mpr hne)
        refine Submodule.span_le.mpr ?_ hmem
        rintro v ⟨k, hk, rfl⟩
        have hk' : k < e := hk
        have hkN : k.val < N := lt_of_lt_of_le hk' (Nat.lt_succ_iff.mp he)
        refine Submodule.span_mono (Set.image_mono ?_) (ih k hkN)
        rintro j ⟨hj, hjk⟩
        exact ⟨hj, hjk.trans hk'.le⟩
  exact h (e.val + 1) e (Nat.lt_succ_self _)

/-- The greedy vectors are linearly independent. -/
theorem linearIndepOn_greedy (b : Fin m → V) :
    LinearIndepOn K b (↑(greedy K b) : Set (Fin m)) := by
  have h : ∀ N : ℕ, LinearIndepOn K b {k : Fin m | k ∈ greedy K b ∧ k.val < N} := by
    intro N
    induction N with
    | zero =>
      have hset : {k : Fin m | k ∈ greedy K b ∧ k.val < 0} = ∅ := by
        ext k
        simp
      rw [hset]
      exact linearIndepOn_empty K b
    | succ N ih =>
      by_cases hN : N < m
      · by_cases he : (⟨N, hN⟩ : Fin m) ∈ greedy K b
        · have hset : {k : Fin m | k ∈ greedy K b ∧ k.val < N + 1}
              = insert (⟨N, hN⟩ : Fin m) {k : Fin m | k ∈ greedy K b ∧ k.val < N} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
            constructor
            · rintro ⟨hk, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact Or.inr ⟨hk, h⟩
              · exact Or.inl (Fin.ext h)
            · rintro (rfl | ⟨hk, hlt⟩)
              · exact ⟨he, Nat.lt_succ_self _⟩
              · exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          rw [hset]
          refine ih.insert fun hmem => ?_
          refine (mem_greedy K b _).mp he (Submodule.span_mono (Set.image_mono ?_) hmem)
          rintro k ⟨-, hk⟩
          exact Fin.lt_def.mpr hk
        · have hset : {k : Fin m | k ∈ greedy K b ∧ k.val < N + 1}
              = {k : Fin m | k ∈ greedy K b ∧ k.val < N} := by
            ext k
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hk, hlt⟩
              refine ⟨hk, ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact h
              · exact absurd (by rwa [show k = ⟨N, hN⟩ from Fin.ext h] at hk) he
            · rintro ⟨hk, hlt⟩
              exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          rw [hset]
          exact ih
      · have hset : {k : Fin m | k ∈ greedy K b ∧ k.val < N + 1}
            = {k : Fin m | k ∈ greedy K b ∧ k.val < N} := by
          ext k
          simp only [Set.mem_ofPred_eq]
          have hk : k.val < N := lt_of_lt_of_le k.isLt (not_lt.mp hN)
          exact ⟨fun h => ⟨h.1, hk⟩, fun h => ⟨h.1, Nat.lt_succ_of_lt hk⟩⟩
        rw [hset]
        exact ih
  have hm := h m
  have hset : {k : Fin m | k ∈ greedy K b ∧ k.val < m} = (↑(greedy K b) : Set (Fin m)) := by
    ext k
    simp
  rwa [hset] at hm

end HTProof
