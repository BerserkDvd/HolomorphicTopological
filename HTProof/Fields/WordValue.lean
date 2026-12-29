module

public import HTProof.Fields.MatchingTerm
public import HTProof.Fields.TreeLevel

/-!
# Brackets of words in dimension two

Layer F of `SPEC.md`, section 4.3, for `H+T = 2`. A Laman graph with `n+1` vertices has `2n-1` edges
and `n-1` loops. So the bracket of `n+1` words is one interaction, the sum of the values of all
matchings (`wordValue`), times `ħ^(n-1)` (`wordBracket_value`).

* With a topological direction it vanishes if the number of loops is odd (`wordValue_odd`).
* It does not change under permutations of words of even parity (`wordValue_permute`).
* Let a set of fields contain at least one of any two fields with a nonzero pairing. If the bracket
  of `n+1` words is not zero, the words have at least `2n-1` letters in this set
  (`wordValue_count`).
* No two pairs of a contributing matching join the same two words (`contribution_parallel`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Graph TensorProduct MvPolynomial Operator
open scoped Classical

variable {l n H T : ℕ} {w : Fin l → Fin (n + 1)}

/-- If every pair has an end in the set `S`, then `S` has at least as many letters as there are
pairs. -/
theorem card_le_ends (p : Matching w) (S : Finset (Fin l))
    (hS : ∀ e ∈ p.val, ∃ i ∈ ends e, i ∈ S) : p.val.card ≤ S.card := by
  rcases p.val.eq_empty_or_nonempty with h | ⟨e, he⟩
  · simp [h]
  have : Nonempty (Fin l) := ⟨(ofLex e).1⟩
  choose! s hs hs' using hS
  refine Finset.card_le_card_of_injOn s hs' fun e he f hf hef => ?_
  by_contra hne
  exact Finset.disjoint_left.mp (p.prop.unique e he f hf hne) (hs e he) (hef ▸ hs f hf)

/-- The product of coefficients of parity zero, written as complex multiples of parameters. -/
theorem Koszul.collect_even {R : Type} [Ring R] [Algebra ℂ R] (f : Fin (n + 1) → ℕ)
    (z : Fin (n + 1) → ℂ) (ρ : Fin (n + 1) → R) :
    collect f (fun _ => 0) (fun v => z v • ρ v) Finset.univ = (∏ v, z v) • (List.ofFn ρ).prod := by
  have h1 : koszulPairs (fun i j => interchange 0 (f j)) (indices (Finset.univ :
      Finset (Fin (n + 1)))) = 1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  have h2 : indices (Finset.univ : Finset (Fin (n + 1))) = List.ofFn id := by
    rw [indices]
    have h : ((Finset.univ : Finset (Fin (n + 1))).orderEmbOfFin (Finset.card_fin _) :
        Fin (n + 1) → Fin (n + 1)) = id :=
      (Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id).symm
    have h' {m : ℕ} (hm : Finset.univ.card = m) (hm' : m = n + 1) :
        List.ofFn ((Finset.univ : Finset (Fin (n + 1))).orderEmbOfFin hm) = List.ofFn id := by
      subst hm'
      exact congrArg List.ofFn h
    exact h' rfl (Finset.card_fin _)
  have h3 (l : List (Fin (n + 1))) : (l.map fun v => z v • ρ v).prod =
      (l.map z).prod • (l.map ρ).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, smul_mul_smul_comm]
  rw [collect, h1, one_smul, h3, h2, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

namespace Operator.PairingData

variable {ι : Type} (G : PairingData ι H T)

section Support

variable {G} {a : Fin l → ι} {P : Jets (Fin l) H} {p : Matching w} (h : G.contribution a P p ≠ 0)

include h

theorem contribution_output : G.output a 1 p P ≠ 0 := fun h0 => h (by
  rw [contribution, h0, map_zero])

theorem contribution_laman : (graph p).Laman H T :=
  (G.output_support _ p _ (contribution_output h)).1

/-- The two letters of a pair have a nonzero pairing. -/
theorem contribution_pair {e : Edge l} (he : e ∈ p.val) :
    G.pair (a (ofLex e).1) (a (ofLex e).2) ≠ 0 :=
  G.output_pairs a 1 p _ (contribution_output h) e he

/-- In dimension two there are `2n-1` pairs. -/
theorem contribution_card (hd : H + T = 2) : p.val.card + 1 = 2 * n := by
  have h1 := laman_degree _ (by omega) (contribution_laman h)
  rw [hd] at h1
  omega

/-- In dimension two no two pairs join the same two words. -/
theorem contribution_parallel (hd : H + T = 2) {e f : Edge l} (he : e ∈ p.val) (hf : f ∈ p.val)
    (h1 : ({w (ofLex e).1, w (ofLex e).2} : Finset (Fin (n + 1))) =
      {w (ofLex f).1, w (ofLex f).2}) : e = f := by
  obtain ⟨i, rfl⟩ := label_surj p e he
  obtain ⟨j, rfl⟩ := label_surj p f hf
  by_contra hij
  have hij : i ≠ j := fun h => hij (h ▸ rfl)
  have hc : ({w (ofLex (label p i)).1, w (ofLex (label p i)).2} : Finset (Fin (n + 1))).card = 2 :=
    Finset.card_pair (p.prop.separate _ he)
  have h2 := (contribution_laman h).2 _ hc.ge
  rw [Graph.tau, ← Graph.edgeSet_card, hc, hd] at h2
  have h3 : ({i, j} : Finset (Fin p.val.card)) ⊆ (graph p).edgeSet
      {w (ofLex (label p i)).1, w (ofLex (label p i)).2} := by
    intro k hk
    rw [Graph.mem_edgeSet]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [graph]
    · rw [Finset.mem_singleton.mp hk, h1]
      simp [graph]
  have h4 := Finset.card_le_card h3
  rw [Finset.card_pair hij] at h4
  push_cast at h2
  omega

end Support

/-- The sum of the values of all matchings of the letters of some words. -/
def wordValue (x : Fin (n + 1) → JetWord ι H) : In G.odd H :=
  ∑ p : Matching (JetWord.owner x),
    G.contribution (JetWord.labels x) (tensorJets (JetWord.jets x)) p

/-- The sum of the values of all matchings, for any increasing numbering of the letters. -/
theorem wordValue_letters (hw : Monotone w) {x : Fin (n + 1) → JetWord ι H} {a : Fin l → ι}
    {u : Fin l → MvPolynomial (Fin H) ℂ} (hx : ∀ i, JetWord.Reads w a u i (x i)) :
    G.wordValue x = ∑ p : Matching w, G.contribution a (tensorJets u) p :=
  (JetWord.reads_unique w a u x hw hx fun {_} v b z _ => ∑ p : Matching v,
    G.contribution b (tensorJets z) p).symm

/-- **The bracket of `n+1` words in dimension two** is of order `n-1` in the loop parameter. -/
theorem wordBracket_value {R : Type} [Ring R] [Algebra ℂ R] (hd : H + T = 2)
    (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (h : R) :
    G.wordBracket (by omega) x t r h = G.wordValue x ⊗ₜ[ℂ]
      (h ^ (n - 1) * collect (JetWord.degree G.odd ∘ x) t r Finset.univ) := by
  rw [G.wordBracket_sum, wordValue, sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  change G.contribution (JetWord.labels x) (tensorJets (JetWord.jets x)) p ⊗ₜ[ℂ] _ = _
  by_cases h0 : G.contribution (JetWord.labels x) (tensorJets (JetWord.jets x)) p = 0
  · rw [h0, zero_tmul, zero_tmul]
  · have h1 := contribution_card h0 hd
    rw [show loops (n + 1) p.val.card = n - 1 by unfold loops; omega]

/-- With a topological direction the bracket of an odd number of words vanishes, because the number
of loops is odd. -/
theorem wordValue_odd (hd : H + T = 2) (hT : 0 < T) (hn : Even n)
    (x : Fin (n + 1) → JetWord ι H) : G.wordValue x = 0 := by
  refine Finset.sum_eq_zero fun p _ => by_contra fun h0 => contribution_output h0 ?_
  have h1 := contribution_card h0 hd
  refine G.output_eq_zero _ _ p _ fun j K hj _ lam k q => K.I_odd hT ?_ lam 0 q
  rw [hj]
  obtain ⟨m, rfl⟩ := hn
  exact ⟨2 * m + m - 1, by omega⟩

/-- A permutation of words of even parity does not change the sum. -/
theorem wordValue_permute (hG : G.fields.Compatible) (hd : H + T = 2)
    (x : Fin (n + 1) → JetWord ι H) (hx : ∀ i, Even (JetWord.degree G.odd (x i)))
    (π : Equiv.Perm (Fin (n + 1))) : G.wordValue (x ∘ π) = G.wordValue x := by
  have h := G.wordBracket_permute (by omega) (1 : ℂ) x (fun _ => 0) (fun _ => 1) π.symm hG
    (fun i => by
      rw [add_zero, Function.comp_apply, (hx i).neg_one_pow, hd, even_two.neg_one_pow])
    (fun _ _ => by simp [interchange])
  have hc (f : Fin (n + 1) → ℕ) : collect f (fun _ => 0) (fun _ => (1 : ℂ)) Finset.univ = 1 := by
    simpa using collect_even f (fun _ => 1) fun _ => (1 : ℂ)
  rw [G.wordBracket_value hd, G.wordBracket_value hd, show ((fun _ => 0) ∘ π.symm.symm :
    Fin (n + 1) → ℕ) = fun _ => 0 from rfl, show ((fun _ => 1) ∘ π.symm.symm :
    Fin (n + 1) → ℂ) = fun _ => 1 from rfl, hc, hc, one_pow, one_mul] at h
  have h1 := congrArg (TensorProduct.rid ℂ _) h
  rwa [rid_tmul, rid_tmul, one_smul, one_smul] at h1

/-- **The count of letters.** Let the fields `S` contain at least one of any two fields with a
nonzero pairing, and let the word `v` have at most `s v` letters in `S`. If the bracket of `n+1`
words is not zero, then `2n-1` is at most the sum of the numbers `s v`. -/
theorem wordValue_count (hd : H + T = 2) {x : Fin (n + 1) → JetWord ι H} (h : G.wordValue x ≠ 0)
    (S : ι → Prop) (hS : ∀ i j, G.pair i j ≠ 0 → S i ∨ S j) (s : Fin (n + 1) → ℕ)
    (hs : ∀ v, (Finset.univ.filter fun j => S ((x v).label j)).card ≤ s v) :
    2 * n ≤ ∑ v, s v + 1 := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := card_le_ends p (Finset.univ.filter fun i => S (JetWord.labels x i)) fun e he => by
    have h := hS _ _ (contribution_pair hp he)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ends, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    exact h
  have h2 : (Finset.univ.filter fun i => S (JetWord.labels x i)).card =
      ∑ v, (Finset.univ.filter fun j => S ((x v).label j)).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun q _ => JetWord.place x q.1 q.2) (fun q hq => ?_)
      (fun q _ q' _ h => ?_) fun i hi => ?_
    · rw [Finset.mem_filter, JetWord.labels_place]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩
    · exact toLex.injective ((JetWord.index x).symm.injective h)
    · obtain ⟨j, hj⟩ := JetWord.place_surj x (rfl : JetWord.owner x i = _)
      refine ⟨⟨_, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩, hj⟩
      have hi := (Finset.mem_filter.mp hi).2
      rwa [← hj, JetWord.labels_place] at hi
  have h3 := contribution_card hp hd
  have h4 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hs v
  omega

end Operator.PairingData

end HTProof.Pairing
end
