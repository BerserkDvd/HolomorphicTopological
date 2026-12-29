module

public import HTProof.Fields.DefectCharge
public import HTProof.Fields.FiniteCouplingOrdered
public import HTProof.Universal.DefectReflection

/-!
# Selection rules for a wall

Layer F, for section 7 of `SPEC.md`. These are necessary conditions for a matching to contribute to
the vector field on the coupling of a defect.

* The graph is connected and tight, a letter is left, and the paired letters have a nonzero pairing
  (`orderedTerm_support`).
* If there is a topological direction normal to the defect, the number of bulk edges plus the number
  of bulk vertices is even (`orderedTerm_reflection`).
* Let each pairing of bulk fields be between a letter of type `β` and one which is not of type `β`,
  and let no vertex have two letters of type `β`. Then the number of bulk edges is at most the
  number of vertices with a letter of type `β` (`edges_le_charged`).

For the wall `ℂ` in `ℂ × ℝ`, `(h,t,r,s) = (1,0,0,1)`, a tight graph with `b` bulk vertices and
`a ≥ 1` vertices on the wall has `2 b + a - 2` bulk edges (`wall_count`), and no two edges join a
bulk vertex to the same other vertex (`wall_simple`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator JetWord Koszul Graph TensorProduct
open scoped Classical

section Support

variable {ι κ R : Type} {h t r s n : ℕ} [Ring R] [Algebra ℂ R] {D : Finset (Fin (n+1))}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R}
  {x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} {u : Fin (n+1) → ℕ} {c : Fin (n+1) → R}
  {p : Matching (JetWord.owner x)}

/-- The graph of a contributing matching is connected and tight, a letter is left, and the paired
letters have a nonzero pairing. -/
theorem orderedTerm_support (hn : orderedTerm D G A ℏ x u c p ≠ 0) :
    (graph p).Connected ∧ 0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D (graph p)
      (colors D (JetWord.owner x) (JetWord.labels x) p) h t r s ∧
        ∀ e ∈ p.val, pair G A D (JetWord.owner x) (JetWord.labels x) e ≠ 0 := by
  unfold orderedTerm at hn
  dsimp only at hn
  split at hn
  · rename_i hp
    refine ⟨hp.1, hp.2.1, hp.2.2, fun e he h0 => hn ?_⟩
    rw [wickFactor, Finset.prod_eq_zero he h0, mul_zero, mul_zero, zero_smul]
  · exact absurd rfl hn

/-- **Reflection.** If the defect has a topological normal direction, the matchings with an odd
number of bulk edges plus bulk vertices do not contribute. -/
theorem orderedTerm_reflection (hs : 0 < s)
    (ho : Odd ((colors D (JetWord.owner x) (JetWord.labels x) p)ᶜ.card + Dᶜ.card)) :
    orderedTerm D G A ℏ x u c p = 0 := by
  unfold orderedTerm
  dsimp only
  split
  · rename_i hp
    have h1 (Q : EdgeJets p.val.card (Fin (unused p).card) (h+r)) :
        contraction D (freeOwner p) (graph p) t s Q = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Graph.Defect.Intrinsic.relativePoly_reflection hs (hp.2.2.2.1 ▸ ho), map_zero, mul_zero,
        smul_zero]
    rw [h1, map_zero, zero_tmul, smul_zero]
  · rfl

end Support

section Edges

variable {ι κ : Type} {h t r s n l : ℕ} {D : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)}
  {a : Fin l → ι ⊕ κ} (p : Matching w) (hC : colors D w a p = (graph p).edgeSet D)

/-- The pairs which are bulk edges, as a matching. -/
def bulkPairs (D : Finset (Fin (n+1))) (p : Matching w) : Matching w :=
  ⟨p.val.filter fun f => ¬internal w D f,
    fun f hf => p.prop.ordered f (Finset.mem_filter.mp hf).1,
    fun f hf => p.prop.separate f (Finset.mem_filter.mp hf).1,
    fun f hf f' hf' => p.prop.unique f (Finset.mem_filter.mp hf).1 f' (Finset.mem_filter.mp hf').1⟩

include hC in
theorem bulkPairs_card : (bulkPairs D p).val.card = (colors D w a p)ᶜ.card := by
  rw [hC]
  exact cut_outer_card D p

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hpair : ∀ e ∈ p.val, pair G A D w a e ≠ 0) (β : ι → Prop)
  (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))

include hC hpair hβ in
/-- **There are at most as many bulk edges as vertices with a letter of type `β`.** Here `V` is a
set which contains all these vertices. -/
theorem edges_le_charged {V : Finset (Fin (n+1))} (hV : ∀ i c, a i = .inl c → β c → w i ∈ V)
    (hu : ∀ i j c c', w i = w j → a i = .inl c → β c → a j = .inl c' → β c' → i = j) :
    (colors D w a p)ᶜ.card ≤ V.card := by
  rw [← bulkPairs_card p hC]
  refine card_pairs_le (bulkPairs D p) (fun i => ∃ c, a i = .inl c ∧ β c) _ (fun f hf => ?_) ?_
  · obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
    have h1 := hpair f hf1
    have h2 : ∃ i ∈ ends f, ∃ c, a i = .inl c ∧ β c := by
      unfold pair at h1
      split at h1
      · exact absurd rfl h1
      · rcases h3 : a (ofLex f).1 with e | e <;> rcases h4 : a (ofLex f).2 with e' | e' <;>
          simp only [h3, h4] at h1
        · by_cases h5 : β e
          · exact ⟨_, by simp [ends], e, h3, h5⟩
          · exact ⟨_, by simp [ends], e', h4, not_not.mp (mt (hβ e e' h1).mpr h5)⟩
        all_goals exact absurd rfl h1
    obtain ⟨i, hi, c, h3, h4⟩ := h2
    exact ⟨i, hi, ⟨c, h3, h4⟩, hV i c h3 h4⟩
  · rintro i j hij ⟨c, h1, h2⟩ ⟨c', h3, h4⟩
    exact hu i j c c' hij h1 h2 h3 h4

end Edges

section Count

variable {n m : ℕ} {D : Finset (Fin (n+1))} {Γ : Graph (n+1) m} {C : Finset (Fin m)}

/-- **The number of bulk edges** of a tight graph with `a` vertices on the wall and `b` bulk
vertices is `2 b + a - 2`. -/
theorem wall_count (hl : Graph.Defect.Intrinsic.Laman D Γ C 1 0 0 1) (hd : D.Nonempty) :
    Cᶜ.card + 2 = 2 * Dᶜ.card + D.card := by
  have h0 := hl.1
  have h1 : (Γ.edgeList Finset.univ).length = m := by simp [edgeList]
  have h2 : Γ.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeSet, edgeList]
  have h3 := Finset.card_add_card_compl D
  have h4 := Finset.card_add_card_compl C
  have h5 := Finset.card_pos.mpr hd
  rw [Fintype.card_fin] at h3 h4
  rw [Graph.Defect.Intrinsic.tau, Graph.Defect.tau, Graph.tau, Graph.Defect.loss, h1, h2,
    Finset.univ_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h0
  zify [h5] at h0 h3 h4 ⊢
  linarith

/-- **Two different edges do not join the same two vertices**, if one of them is a bulk vertex. -/
theorem wall_simple (hl : Graph.Defect.Intrinsic.Laman D Γ C 1 0 0 1) {v v' : Fin (n+1)}
    (hv : v ∉ D) (hv' : v ≠ v') {e f : Fin m} (hf : e ≠ f)
    (he : e ∈ Γ.edgeSet {v, v'}) (hf' : f ∈ Γ.edgeSet {v, v'}) : False := by
  have h1 : 2 ≤ (Γ.edgeSet {v, v'}).card := Finset.one_lt_card.mpr ⟨e, he, f, hf', hf⟩
  have h2 := hl.2.2 {v, v'} (by rw [← Γ.edgeSet_card]; omega)
  have h3 : Γ.edgeSet {v, v'} ∩ C = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_inter.mp hi
    rw [hl.2.1, Γ.mem_edgeSet] at h4
    rw [Γ.mem_edgeSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton] at h3
    have h5 := Γ.src_ne_tgt i
    rcases h3 with ⟨h6 | h6, h7 | h7⟩ <;> rw [h6, h7] at h4 h5
    · exact h5 rfl
    · exact hv h4.1
    · exact hv h4.2
    · exact h5 rfl
  have h4 : (({v, v'} : Finset (Fin (n+1))) ∩ D).card ≤ 1 := by
    refine (Finset.card_le_card (t := {v'}) fun i hi => ?_).trans (Finset.card_singleton _).le
    obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hi
    rcases Finset.mem_insert.mp h4 with rfl | h6
    · exact absurd h5 hv
    · exact h6
  rw [Graph.Defect.Intrinsic.tau, Graph.Defect.tau, Graph.tau, Graph.Defect.loss, h3,
    ← Γ.edgeSet_card, Finset.card_pair hv', Nat.sub_eq_zero_of_le h4] at h2
  zify at h1
  norm_num at h2
  linarith

end Count

end HTProof.Pairing.Defect.Intrinsic
end
