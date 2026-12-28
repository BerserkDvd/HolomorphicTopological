module

public import HTProof.Fields.ClassicalBracket

/-!
# The term of one matching in the bracket of words

Layer F of `SPEC.md`, section 4.3. The letters of `n+1` words are numbered from `0` to `l-1`. The
function `w` gives the word of a letter, `a` its field, and `P` is a polynomial in the derivatives
of the letters. The value of a matching of the letters is an interaction (`contribution`): the
weight of its graph, applied to the letters which are not paired, modulo total derivatives. It is
zero if all letters are paired, because constants count as zero in the space of interactions.
The bracket of the words is the sum of these values with powers of the loop parameter
(`PairingData.wordBracket_sum`).

* Let a permutation of the letters move each word to a word. Then the value of a matching changes
  only by the sign of the new order of the odd letters in each word (`contribution_move`).
* The value can be computed from any list of the pairs in increasing order and any graph with these
  edges (`contribution_eval`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Graph TensorProduct MvPolynomial Operator
open scoped Classical

variable {l n H T : ℕ} {w : Fin l → Fin (n + 1)}

/-- A permutation `π` of the letters which moves the letters of the word `v` to the word `σ v`,
applied to a matching. -/
def moveLetters (π : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, w (π i) = σ (w i)) (p : Matching w) : Matching w :=
  (⟨h⟩ : Reindex (σ ∘ w) w π).move (relabel σ w p)

theorem unused_moveLetters (π : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i, w (π i) = σ (w i)) (p : Matching w) (i : Fin l) :
    π i ∈ unused (moveLetters π σ h p) ↔ i ∈ unused p :=
  (⟨h⟩ : Reindex (σ ∘ w) w π).mem_free (relabel σ w p) i

theorem withinSign_words (s : Finset (Fin l)) (π : Equiv.Perm (Fin l))
    (σ : Equiv.Perm (Fin (n + 1))) : withinSign s (σ ∘ w) π = withinSign s w π := by
  simp only [withinSign_eq, Function.comp_apply, σ.injective.eq_iff]

/-- The place of a letter in the list of the pairs `0, …, m-1`. The letters which are not paired
have the last place `m`. -/
def pairRank {m k : ℕ} : Letter m (Fin k) → Fin (m + 1) :=
  Sum.elim Fin.castSucc (Sum.elim Fin.castSucc fun _ => Fin.last m)

namespace Operator.PairingData

variable {ι : Type} (G : PairingData ι H T)

/-- The value of a matching of the letters `a`, with the polynomial `P` in their derivatives. -/
def contribution (a : Fin l → ι) (P : Jets (Fin l) H) (p : Matching w) : In G.odd H :=
  G.realizeClass (a ∘ freeLabel p) (G.output a 1 p P)

/-- The value of a matching is the class of the Wick contraction. -/
theorem contribution_eq (a : Fin l → ι) (P : Jets (Fin l) H) (p : Matching w) :
    G.contribution a P p = (totalsOp G.odd H).mkQ (remove G.odd H
      (wickTerm p (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) 1 T P)) := by
  rw [contribution, wickTerm_apply, one_pow, one_mul, map_smul, map_smul, output]
  split_ifs with h
  · rw [one_pow, one_smul, map_smul, realizeClass_apply]
    rfl
  · rw [map_zero]
    refine (smul_eq_zero_of_right _ ?_).symm
    by_cases hu : (unused p).Nonempty
    · have h0 : wickJet p T P = 0 := wickJet_off_laman p P fun h' => h ⟨h'.1, h'.2, hu⟩
      refine (congrArg (fun Q => (totalsOp G.odd H).mkQ (remove G.odd H
        ((freeLetters p (G.fields.letters a)).realize Q))) h0).trans ?_
      simp only [map_zero]
    · refine (congrArg _ (remove_empty _ ?_ _)).trans (map_zero _)
      rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero] at hu

/-- **Permutations of the letters and of the words.** If all words have the parity of `H+T`, the
value of a matching changes by the sign of the new order of the odd letters in each word. -/
theorem contribution_move (hG : G.fields.Compatible) (hd : 0 < H + T) (π : Equiv.Perm (Fin l))
    (σ : Equiv.Perm (Fin (n + 1))) (h : ∀ i, w (π i) = σ (w i)) (a : Fin l → ι)
    (ha : Koszul.Parity (oddPlaces G.odd a) w (H + T)) (P : Jets (Fin l) H) (p : Matching w) :
    G.contribution (a ∘ π.symm) (rename (Prod.map π id) P) (moveLetters π σ h p) =
      withinSign (oddPlaces G.odd a) w π • G.contribution a P p := by
  have h1 := (⟨h⟩ : Reindex (σ ∘ w) w π).term (relabel σ w p) hd (G.fields.pair_parity a)
    (G.fields.transports a hG π) (G.fields.super_letters a)
    (L' := G.fields.letters (a ∘ π.symm)) (by simp [Fields.letters]) 1 P
  have h2 := wickTerm_permute σ (G.fields.coeff a) (G.fields.letters a) (1 : Alg G.odd H) ha
    (fun i => by simpa using derivative_scalar G.odd i 1) p P
  rw [contribution_eq, contribution_eq, oddPlaces_move, moveLetters]
  refine (congrArg (fun x => (totalsOp G.odd H).mkQ (remove G.odd H x)) h1).trans ?_
  rw [withinSign_words, map_smul, map_smul]
  exact congrArg _ (congrArg (project G.odd H) ((Submodule.Quotient.eq _).mpr h2))

/-- **The value of a matching**, computed from the list `g` of its pairs, the list `f` of the other
letters, a graph `F` with the edges `g` and the places of the letters in the two lists. -/
theorem contribution_eval {m k : ℕ} (p : Matching w) {g : Fin m → Edge l} (hg : StrictMono g)
    (hp : ∀ e, e ∈ p.val ↔ ∃ i, g i = e) {f : Fin k → Fin l} (hf : StrictMono f)
    (hu : ∀ i, i ∈ unused p ↔ ∃ r, f r = i) (F : Graph (n + 1) m)
    (hs : ∀ i, F.src i = w (ofLex (g i)).1) (ht : ∀ i, F.tgt i = w (ofLex (g i)).2)
    (e : Fin l ≃ Letter m (Fin k)) (h1 : ∀ i, e.symm (.inl i) = (ofLex (g i)).1)
    (h2 : ∀ i, e.symm (.inr (.inl i)) = (ofLex (g i)).2) (h3 : ∀ r, e.symm (.inr (.inr r)) = f r)
    (hm : 0 < m) (hk : 0 < k) (hL : F.Laman H T) (a : Fin l → ι) (P : Jets (Fin l) H) :
    G.contribution a P p = (diagonal (H + T) (n + 1) *
      (signs (oddPlaces G.odd a) (grouped w) (grouped (pairRank ∘ e)) *
        ∏ i, G.fields.coeff a (g i))) • G.realizeClass (a ∘ f)
          (jetClass _ _ (applyI F T (w ∘ f) (rename (Prod.map e id) P))) := by
  have hc : p.val.card = m := by
    have h : p.val = Finset.univ.map ⟨g, hg.injective⟩ := by
      ext i
      simp [hp]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst hc
  obtain rfl : g = label p := Finset.orderEmbOfFin_unique rfl (fun i => (hp _).mpr ⟨i, rfl⟩) hg
  have hc : (unused p).card = k := by
    have h : unused p = Finset.univ.map ⟨f, hf.injective⟩ := by
      ext i
      simp [hu]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst hc
  obtain rfl : f = freeLabel p := Finset.orderEmbOfFin_unique rfl (fun i => (hu _).mpr ⟨i, rfl⟩) hf
  obtain rfl : F = graph p := by
    cases F
    simp only [graph, Graph.mk.injEq]
    exact ⟨funext hs, funext ht⟩
  obtain rfl : e = places p := by
    refine Equiv.symm_bijective.injective (Equiv.ext fun i => ?_)
    rcases i with i | i | i
    · exact h1 i
    · exact h2 i
    · exact h3 i
  rw [contribution, output, ite_eq_left ⟨Finset.card_pos.mp hm, hL, Finset.card_pos.mp hk⟩, one_pow,
    one_smul, map_smul, wickFactor, ← prod_labels]
  rfl

end Operator.PairingData

end HTProof.Pairing
end
