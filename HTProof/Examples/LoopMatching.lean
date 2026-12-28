module

public import HTProof.Examples.HolomorphicGauge
public import HTProof.Universal.GraphClosedLoop
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The matchings with a closed loop through all words

Layer D, statement D6 of `SPEC.md`; combinatorics for the anomaly at one loop. As in
`HolomorphicGauge.lean`, the terms with one loop in the bracket of `n+1` words `b c X` come from the
matchings in which the letter `b` of each word `v` is paired with the letter `X` of the word `σ v`,
for a permutation `σ` of the words (`HolomorphicGauge.Follows`).

* There is exactly one such matching for every `σ` without fixed points (`exists_follows`,
  `Follows.eq_of_eq`). Its free letters are the letters `c`, in the order of the words
  (`freeLabel_loop`).
* For `n = H` and `T = 0` its graph satisfies the Laman condition if and only if `σ` is a cycle
  through all words (`Graph.ClosedLoop.laman`, `loop_cycle`). So `H!` matchings contribute
  (`card_loops`).
* A permutation of the words does not change the class of a term of the bracket (`term_words`), and
  it conjugates `σ` (`Follows.conj`). So all these matchings can be brought to a standard form.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.HolomorphicGauge

open Operator Koszul TensorProduct
open Abelian (Place vertex kind site Joined vertex_site kind_site site_eq site_lt site_injective
  edge_ends)
open scoped Classical

section Cycles

variable {n : ℕ}

/-- There are `n!` cycles through all of `n+1` points. -/
theorem card_cycles (hn : 0 < n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => ∀ u v, σ.SameCycle u v).card =
      n.factorial := by
  have h := Equiv.Perm.card_of_cycleType_singleton (α := Fin (n + 1)) (n := n + 1) (by omega)
    (Fintype.card_fin _).ge
  rw [Fintype.card_fin, Nat.choose_self, mul_one, Nat.add_sub_cancel] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun σ _ => ⟨fun hσ => ?_, fun hσ u v => ?_⟩
  · have hv := sameCycle_ne hn hσ
    have hc : σ.IsCycle := ⟨0, hv 0, fun v _ => hσ 0 v⟩
    rw [hc.cycleType, Finset.eq_univ_of_forall fun v => Equiv.Perm.mem_support.mpr (hv v),
      Finset.card_univ, Fintype.card_fin]
  · have hc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hσ, Multiset.card_singleton])
    have hs : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_singleton, Fintype.card_fin])
    have hv (v : Fin (n + 1)) : σ v ≠ v := Equiv.Perm.mem_support.mp (hs ▸ Finset.mem_univ v)
    exact hc.sameCycle (hv u) (hv v)

end Cycles

section Matchings

variable {H n : ℕ} {p q : Pairings H n} {σ : Equiv.Perm (Fin (n + 1))}
  {J : Fin (n + 1) ≃ Fin p.val.card} {J' : Fin (n + 1) ≃ Fin q.val.card}

/-- The pair of the letter `0` of the word `v` and the letter `2` of the word `σ v`. -/
def loopPair (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1)) :
    Edge (JetWord.size (Abelian.shape H n)) :=
  if σ v < v then toLex (site (σ v) 2, site v 0) else toLex (site v 0, site (σ v) 2)

theorem loopPair_ends (v : Fin (n + 1)) (r : Place H n) :
    r ∈ ends (loopPair σ v) ↔ r = site v 0 ∨ r = site (σ v) 2 := by
  unfold loopPair
  split_ifs <;> simp [ends, or_comm]

namespace Follows

theorem mem_iff (hJ : Follows p σ J) (f) : f ∈ p.val ↔ ∃ v, loopPair σ v = f := by
  constructor
  · intro hf
    obtain ⟨j, rfl⟩ := label_surj p f hf
    obtain ⟨v, rfl⟩ := J.surjective j
    exact ⟨v, (hJ v).symm⟩
  · rintro ⟨v, rfl⟩
    have h := label_mem p (J v)
    rwa [hJ] at h

/-- A closed loop is determined by its permutation. -/
theorem eq_of_eq (hJ : Follows p σ J) (hJ' : Follows q σ J') : p = q :=
  Subtype.ext (Finset.ext fun f => (mem_iff hJ f).trans (mem_iff hJ' f).symm)

theorem perm_eq (hJ : Follows p σ J) {ρ : Equiv.Perm (Fin (n + 1))} (hJ' : Follows q ρ J')
    (h : p = q) : σ = ρ := by
  subst h
  ext1 v
  obtain ⟨u, hu⟩ := (mem_iff hJ' _).mp ((mem_iff hJ _).mpr ⟨v, rfl⟩)
  have h (r : Place H n) : r = site v 0 ∨ r = site (σ v) 2 ↔ r = site u 0 ∨ r = site (ρ u) 2 := by
    rw [← loopPair_ends, ← loopPair_ends, hu]
  have h0 := (h (site v 0)).mp (.inl rfl)
  have h2 := (h (site (σ v) 2)).mp (.inr rfl)
  obtain rfl : v = u := h0.elim (fun h => (site_injective h).1)
    fun h => absurd (site_injective h).2 (by decide)
  exact h2.elim (fun h => absurd (site_injective h).2 (by decide)) fun h => (site_injective h).1

theorem card (_ : Follows p σ J) : p.val.card = n + 1 := by simpa using (Fintype.card_congr J).symm

theorem joined (hJ : Follows p σ J) : Joined p := fun f hf => by
  obtain ⟨v, rfl⟩ := (mem_iff hJ f).mp hf
  unfold loopPair
  split_ifs
  · exact .inr ⟨kind_site _ _, kind_site _ _⟩
  · exact .inl ⟨kind_site _ _, kind_site _ _⟩

theorem ne (hJ : Follows p σ J) (v : Fin (n + 1)) : σ v ≠ v := fun h =>
  (graph p).src_ne_tgt (J v) <| by
    rcases edge_ends hJ v with h' | h' <;> rw [h'.1, h'.2, h]

/-- The graph of a closed loop through all words, if the permutation is one cycle. -/
theorem closedLoop (hJ : Follows p σ J) (hσ : ∀ u v, σ.SameCycle u v) : (graph p).ClosedLoop σ J :=
  ⟨hσ, edge_ends hJ⟩

end Follows

/-- For every permutation of the words without fixed points there is a closed loop. -/
theorem exists_follows (hσ : ∀ v, σ v ≠ v) :
    ∃ (p : Pairings H n) (J : Fin (n + 1) ≃ Fin p.val.card), Follows p σ J := by
  have hi : Function.Injective (loopPair (H := H) σ) := fun v u h => by
    have h0 := (loopPair_ends u _).mp (h ▸ (loopPair_ends (H := H) v _).mpr (.inl rfl))
    exact h0.elim (fun h => (site_injective h).1) fun h => absurd (site_injective h).2 (by decide)
  let p : Pairings H n := ⟨Finset.univ.image (loopPair σ), by
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf g hg hne => ?_⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hf
      unfold loopPair
      split_ifs with h
      · exact site_lt.mpr (.inl h)
      · exact site_lt.mpr (.inl (lt_of_le_of_ne (not_lt.mp h) (hσ v).symm))
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hf
      unfold loopPair
      split_ifs <;> simp [vertex_site, hσ v, (hσ v).symm]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hg
      have hvu : v ≠ u := fun h => hne (h ▸ rfl)
      refine Finset.disjoint_left.mpr fun r hr hr' => ?_
      rw [loopPair_ends] at hr hr'
      rcases hr with rfl | rfl <;> rcases hr' with h | h
      · exact hvu (site_injective h).1
      · exact absurd (site_injective h).2 (by decide)
      · exact absurd (site_injective h).2 (by decide)
      · exact hvu (σ.injective (site_injective h).1)⟩
  have hc : p.val.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have hm (v) : loopPair σ v ∈ p.val := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  choose J hJ using fun v => label_surj p _ (hm v)
  refine ⟨p, Equiv.ofBijective J ((Fintype.bijective_iff_injective_and_card J).mpr
    ⟨fun v u h => hi ((hJ v).symm.trans (h ▸ hJ u)), by simp [hc]⟩), hJ⟩

/-- The free letters of a closed loop are the letters `1`. -/
theorem mem_unused (hj : Joined p) (hc : p.val.card = n + 1) (r : Place H n) :
    r ∈ unused p ↔ ∃ v : Fin (n + 1), site v 1 = r := by
  rw [Mate.unused_iff, kind_one_iff hj hc]
  exact ⟨fun h => ⟨vertex r, h ▸ site_eq r⟩, fun ⟨v, h⟩ => h ▸ kind_site v 1⟩

/-- The free letters of a closed loop are the letters `1`, in the order of the words. -/
theorem freeLabel_loop (hj : Joined p) (hc : p.val.card = n + 1) {M : Sort*}
    (F : ∀ {k : ℕ}, (Fin k → Place H n) → M) :
    F (freeLabel p) = F fun v : Fin (n + 1) => site v 1 :=
  freeLabel_unique p (fun _ _ h => site_lt.mpr (.inl h)) (mem_unused hj hc) F

/-- **There are `H!` closed loops** through `H+1` words which satisfy the Laman condition. -/
theorem card_loops (hH : 0 < H) : (Finset.univ.filter fun p : Pairings H H =>
    (p.val.card = H + 1 ∧ Joined p) ∧ (graph p).Laman H 0).card = H.factorial := by
  choose P J hJ using fun (σ : Equiv.Perm (Fin (H + 1))) (hσ : ∀ u v, σ.SameCycle u v) =>
    exists_follows (H := H) (sameCycle_ne hH hσ)
  rw [← card_cycles hH]
  symm
  refine Finset.card_bij (fun σ hσ => P σ (Finset.mem_filter.mp hσ).2) (fun σ hσ => ?_)
    (fun σ hσ ρ hρ h => (hJ _ _).perm_eq (hJ _ _) h) fun p hp => ?_
  · have h := hJ σ (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h.card, h.joined⟩,
      (h.closedLoop (Finset.mem_filter.mp hσ).2).laman⟩
  · obtain ⟨-, ⟨hc, hj⟩, hL⟩ := Finset.mem_filter.mp hp
    obtain ⟨σ, K, hK⟩ := hj.exists_perm hc
    have hσ := loop_cycle hK (hL.connected hH (by omega))
    exact ⟨σ, by simpa using hσ, (hJ _ _).eq_of_eq hK⟩

end Matchings

section Words

variable {H n : ℕ} {p : Pairings H n} {σ : Equiv.Perm (Fin (n + 1))}
  {J : Fin (n + 1) ≃ Fin p.val.card} (τ : Equiv.Perm (Fin (n + 1)))

/-- The permutation `τ` of the words, with the letters in the same order in each word. -/
def moveWords : Equiv.Perm (Place H n) where
  toFun r := site (τ (vertex r)) (kind r)
  invFun r := site (τ.symm (vertex r)) (kind r)
  left_inv r := by simp only [vertex_site, kind_site, Equiv.symm_apply_apply, site_eq]
  right_inv r := by simp only [vertex_site, kind_site, Equiv.apply_symm_apply, site_eq]

theorem moveWords_site (v : Fin (n + 1)) (k : Fin 3) :
    moveWords τ (site v k : Place H n) = site (τ v) k := by
  change site _ _ = _
  rw [vertex_site, kind_site]

theorem reindexWords : Reindex (τ ∘ vertex) (vertex : Place H n → Fin (n + 1)) (moveWords τ) :=
  ⟨fun _ => vertex_site _ _⟩

variable (p) in
/-- The matching with the words permuted by `τ`. -/
def permuteWords : Pairings H n := (reindexWords τ).move (relabel τ vertex p)

/-- A permutation of the words conjugates the permutation of a closed loop. -/
theorem Follows.conj (hJ : Follows p σ J) :
    ∃ K, Follows (permuteWords p τ) (τ * σ * τ⁻¹) K := by
  refine ⟨τ⁻¹.trans (J.trans ((reindexWords τ).edges (relabel τ vertex p))), fun v => ?_⟩
  refine ((reindexWords τ).edges_apply (relabel τ vertex p) _).trans ?_
  obtain ⟨v, rfl⟩ := τ.surjective v
  have hv : τ (σ v) ≠ τ v := τ.injective.ne (hJ.ne v)
  refine (carry_ordered (p.prop.ordered _ (label_mem p (J (τ⁻¹ (τ v)))))).trans ?_
  have hi : τ⁻¹ (τ v) = v := τ.symm_apply_apply v
  rw [hi, hJ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi]
  rcases lt_or_gt_of_ne hv with h | h <;> by_cases h' : σ v < v <;>
    simp [h, h.not_gt, h', moveWords_site, site_lt, hv, hv.symm]

/-- The order of the letters in each word is not changed. -/
theorem withinSign_moveWords (s : Finset (Place H n)) :
    withinSign s (τ ∘ vertex) (moveWords τ) = 1 := by
  rw [withinSign_eq]
  refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun t _ => ite_eq_right ?_
  rintro ⟨hv, hrt, h⟩
  have hv : vertex r = vertex t := τ.injective hv
  rw [← site_eq r, ← site_eq t, hv] at hrt h
  rw [moveWords_site, moveWords_site, site_lt] at h
  rw [site_lt] at hrt
  simp only [lt_self_iff_false, true_and, false_or] at h hrt
  exact h.not_gt hrt

variable {ι : Type} {G : PairingData ι H 0}

/-- **A permutation of the words does not change the class of a term** of the bracket, if all words
have the parity of `H`. -/
theorem term_words (hG : G.fields.Compatible) (hH : 0 < H) (a : Place H n → ι)
    (ha : Koszul.Parity (oddPlaces G.odd a) vertex (H + 0)) :
    term G (a ∘ (moveWords τ).symm) (permuteWords p τ) = term G a p := by
  have h1 := (reindexWords τ).term (relabel τ vertex p) hH (G.fields.pair_parity a)
    (G.fields.transports a hG (moveWords τ)) (G.fields.super_letters a)
    (L' := G.fields.letters (a ∘ (moveWords τ).symm)) (by simp [Fields.letters]) 1 1
  have h2 := wickTerm_permute τ (G.fields.coeff a) (G.fields.letters a) (1 : Alg G.odd H) ha
    (fun i => by simpa using derivative_scalar G.odd i 1) p 1
  rw [withinSign_moveWords, one_smul, map_one] at h1
  rw [term, term, jets_one, realize_output, realize_output, oddPlaces_move]
  refine (congrArg (fun x => (totalsOp G.odd H).mkQ (remove G.odd H x)) h1).trans ?_
  exact congrArg (project G.odd H) ((Submodule.Quotient.eq _).mpr h2)

end Words

end HTProof.Pairing.Examples.HolomorphicGauge
end
