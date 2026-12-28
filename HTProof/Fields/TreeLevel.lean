module

public import HTProof.Fields.EtaField
public import HTProof.Universal.GraphOddLoops
public import HTProof.Universal.GraphLoopVanish

/-!
# Eta at tree level

Layers F and D, section 4.3 of `SPEC.md`. A family of words is at tree level
(`PairingData.TreeLevel`) if no matching with a loop contributes to the brackets of its words. A
connected Laman graph without a loop has two vertices and one edge. Hence eta of a coupling
presented by these words is one half of the sum over the ordered pairs of words of the terms with
one contraction, and it does not contain the loop parameter (`PairingData.finiteEta_tree`,
`PairingData.eta_tree`).

Each of the following conditions implies that the words are at tree level.

* There are at least two topological directions (`PairingData.treeLevel_of_two`).
* There is at least one topological direction, every nonzero pairing is between a letter of type
  `b` and a letter which is not of type `b`, and no word has two letters of type `b`
  (`PairingData.treeLevel_of_charge`). For a theory of BF type these are the letters `B`.
* The letters of type `b` are as before, in any dimension, and every letter has a height. Letters
  with a nonzero pairing have the same height. In each word the letter of type `b` is higher than
  the letters which are not of type `b` (`PairingData.treeLevel_of_height`).
* All pairings of letters which occur in the words are zero
  (`PairingData.treeLevel_of_isolated`). In this case eta vanishes
  (`PairingData.finiteEta_isolated`, `PairingData.eta_isolated`).

For the loop parameter `h = 0` the matchings with loops do not contribute either, and the formula
for eta at tree level holds for all words in every dimension (`PairingData.finiteEta_classical`).
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- Let the weights of a connected Laman graph vanish at given momenta and shifts for all words in
the derivatives with respect to the shifts. Then the linear functional `Graph.Iz` on the
polynomials in these derivatives vanishes. -/
theorem Graph.Iz_eq_zero {n m H T : ℕ} (F : Graph (n+1) (m+1)) (hc : F.Connected)
    (hl : F.Laman H T) (lam : Fin n → Fin H → ℂ) (z : Fin (m+1) → Fin H → ℂ)
    (h : ∀ (k : ℕ) (q : Fin k → Fin (m+1) × Fin H), F.I T lam z q = 0) :
    F.Iz hc hl lam z = 0 := by
  have key (R : MvPolynomial (Fin (m+1) × Fin H) ℂ) :
      ∀ (k : ℕ) (q : Fin k → Fin (m+1) × Fin H),
        F.Iz hc hl lam z (R * ∏ i, MvPolynomial.X (q i)) = 0 := by
    induction R using MvPolynomial.induction_on with
    | C a => intro k q; rw [← MvPolynomial.smul_eq_C_mul, map_smul, F.Iz_prod_X, h, smul_zero]
    | add P Q hP hQ => intro k q; rw [add_mul, map_add, hP, hQ, add_zero]
    | mul_X P i hP =>
      intro k q
      have hi := hP (k+1) (Fin.cons i q)
      rwa [Fin.prod_univ_succ, ← mul_assoc, Fin.cons_zero] at hi
  refine LinearMap.ext fun R => ?_
  simpa using key R 0 Fin.elim0

namespace Pairing

open Koszul TensorProduct
open scoped Classical

variable {n m l H T : ℕ}

/-- The contraction along a graph vanishes if the weights vanish for all connected graphs with the
same numbers of vertices and edges. -/
theorem applyI_eq_zero {κ : Type} [Fintype κ] (F : Graph (n+1) m) (r : κ → Fin (n+1))
    (P : Jets (Letter m κ) H)
    (h : ∀ (j : ℕ) (K : Graph (n+1) (j+1)), j+1 = m → K.Connected →
      ∀ (lam : Fin n → Fin H → ℂ) (k : ℕ) (q : Fin k → Fin (j+1) × Fin H), K.I T lam 0 q = 0) :
    applyI F T r P = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    by_cases hg : F.Connected ∧ F.Laman H T
    · rw [applyI_eq F hg.1 hg.2]
      apply MvPolynomial.funext
      intro x
      rw [eval_contract, amplitude, F.Iz_eq_zero hg.1 hg.2 _ _ (h m F rfl hg.1 _),
        LinearMap.zero_comp, LinearMap.zero_apply, map_zero]
    · simp [applyI, hg]

/-- A connected Laman graph without a loop has two vertices and one edge. -/
theorem laman_tree (F : Graph (n+1) m) (hd : 0 < H+T) (hc : F.Connected) (hL : F.Laman H T)
    (h0 : loops (n+1) m = 0) : n = 1 ∧ m = 1 := by
  have hb := edge_bound F hc
  have h := laman_degree F hd hL
  unfold loops at h0
  obtain rfl : m = n := by omega
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [hd', Nat.succ_sub_one] at h
  have hm : m = 1 := by linarith
  exact ⟨hm, hm⟩

section Count

variable {w : Fin l → Fin n} (p : Matching w) (b : Fin l → Prop)

/-- If each pair has an end of type `b` at a vertex in `V`, and no vertex has two letters of type
`b`, there are at most as many pairs as vertices in `V`. -/
theorem card_pairs_le (V : Finset (Fin n)) (hb : ∀ e ∈ p.val, ∃ i ∈ ends e, b i ∧ w i ∈ V)
    (hw : ∀ i j, w i = w j → b i → b j → i = j) : p.val.card ≤ V.card := by
  rcases p.val.eq_empty_or_nonempty with h | ⟨e, _⟩
  · simp [h]
  have : Nonempty (Fin l) := ⟨(ofLex e).1⟩
  choose! s hs hbs hV using hb
  refine Finset.card_le_card_of_injOn (fun e => w (s e)) hV fun e he f hf hef => ?_
  by_contra hne
  have hi := hw _ _ hef (hbs e he) (hbs f hf)
  exact Finset.disjoint_left.mp (p.prop.unique e he f hf hne) (hs e he) (hi ▸ hs f hf)

/-- Let each pair join a letter of type `b` to a letter of the same height which is not of type
`b`. Let each vertex have at most one letter of type `b`, higher than the letters of this vertex
which are not of type `b`. Then there are fewer pairs than vertices. Indeed the partner of the
highest paired letter of type `b` is at a vertex which has no paired letter of type `b`. -/
theorem card_pairs_lt (ht : Fin l → ℕ) (hn : 0 < n)
    (hb : ∀ e ∈ p.val, ∃ i ∈ ends e, ∃ j ∈ ends e, b i ∧ ¬b j ∧ ht i = ht j)
    (hw : ∀ i j, w i = w j → b i → b j → i = j)
    (hh : ∀ i j, w i = w j → b i → ¬b j → ht j < ht i) : p.val.card < n := by
  rcases p.val.eq_empty_or_nonempty with h | hp
  · rwa [h, Finset.card_empty]
  have : Nonempty (Fin l) := ⟨(ofLex hp.choose).1⟩
  choose! s hs t _ hst using hb
  obtain ⟨e, he, hm⟩ := Finset.exists_max_image p.val (fun e => ht (s e)) hp
  have h := card_pairs_le p b (Finset.univ.erase (w (t e))) (fun f hf =>
    ⟨s f, hs f hf, (hst f hf).1, Finset.mem_erase.mpr ⟨fun hft => ?_, Finset.mem_univ _⟩⟩) hw
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
    omega
  · have h1 := hh _ _ hft (hst f hf).1 (hst e he).2.1
    have h2 := hm f hf
    have h3 := (hst e he).2.2
    omega

end Count

namespace Operator

/-- Two letters with the same owner are letters of one word. -/
theorem JetWord.same_owner {ι : Type} (x : Fin n → JetWord ι H) {i j : Fin (size x)}
    (h : owner x i = owner x j) :
    ∃ (v : Fin n) (a b : Fin (x v).len), place x v a = i ∧ place x v b = j := by
  obtain ⟨a, ha⟩ := place_surj x h
  obtain ⟨b, hb⟩ := place_surj x (rfl : owner x j = owner x j)
  exact ⟨_, a, b, ha, hb⟩

namespace PairingData

open JetWord

variable {ι R β : Type} [Ring R] [Algebra ℂ R] (G : PairingData ι H T)

section Output

variable {w : Fin l → Fin (n+1)} (a : Fin l → ι) (c : ℂ) (p : Matching w) (P : Jets (Fin l) H)

/-- A contributing matching has at least one pair. -/
theorem output_nonempty (hn : G.output a c p P ≠ 0) : p.val.Nonempty := by
  by_contra h
  exact hn (ite_eq_right fun h' => h h'.1)

/-- The two letters of each pair of a contributing matching have a nonzero pairing. -/
theorem output_pairs (hn : G.output a c p P ≠ 0) (e : Edge l) (he : e ∈ p.val) :
    G.pair (a (ofLex e).1) (a (ofLex e).2) ≠ 0 := by
  intro hz
  have hw : wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p = 0 := by
    rw [wickFactor, Finset.prod_eq_zero he, mul_zero]
    change (if _ then 0 else G.pair _ _) = _
    rw [hz, ite_self]
  apply hn
  simp [output, hw]

/-- Let every nonzero pairing be between a letter of type `b` and a letter which is not of type
`b`. Then every pair of a contributing matching has one end of each kind. -/
theorem output_ends (b : ι → Prop) (hb : ∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j))
    (hn : G.output a c p P ≠ 0) (e : Edge l) (he : e ∈ p.val) :
    ∃ i ∈ ends e, ∃ j ∈ ends e, b (a i) ∧ ¬b (a j) ∧
      (G.pair (a i) (a j) ≠ 0 ∨ G.pair (a j) (a i) ≠ 0) := by
  have hp := G.output_pairs a c p P hn e he
  by_cases h : b (a (ofLex e).1)
  · exact ⟨_, by simp [ends], _, by simp [ends], h, (hb _ _ hp).mp h, .inl hp⟩
  · exact ⟨_, by simp [ends], _, by simp [ends], not_not.mp (mt (hb _ _ hp).mpr h), h, .inr hp⟩

/-- A summand of the bracket vanishes if the weights vanish for all connected graphs with the same
numbers of vertices and edges. -/
theorem output_eq_zero (h : ∀ (j : ℕ) (K : Graph (n+1) (j+1)), j+1 = p.val.card → K.Connected →
      ∀ (lam : Fin n → Fin H → ℂ) (k : ℕ) (q : Fin k → Fin (j+1) × Fin H), K.I T lam 0 q = 0) :
    G.output a c p P = 0 := by
  have hz : wickJet p T P = 0 := applyI_eq_zero (graph p) (freeOwner p) (arrange p P) h
  simp [output, hz]

end Output

variable (X : β → JetWord ι H)

/-- Only matchings without loops contribute to the brackets of the words `X`. -/
def TreeLevel : Prop :=
  ∀ (n : ℕ) (e : Fin (n+1) → β) (p : Matching (JetWord.owner (X ∘ e))),
    0 < loops (n+1) p.val.card →
      G.output (JetWord.labels (X ∘ e)) 1 p (tensorJets (JetWord.jets (X ∘ e))) = 0

/-- With at least two topological directions every family of words is at tree level, because the
weights of connected graphs with a loop vanish (`Graph.I_loop`). -/
theorem treeLevel_of_two (hT : 2 ≤ T) : G.TreeLevel X := by
  intro n e p hp
  refine G.output_eq_zero _ _ p _ fun j K hj hK lam k q => K.I_loop hK hT ?_ lam 0 q
  rw [← hj] at hp
  unfold loops at hp
  omega

/-- If every word has at most one letter of type `b`, so does every vertex. -/
theorem charge_unique (b : ι → Prop)
    (hX : ∀ r (i j : Fin (X r).len), b ((X r).label i) → b ((X r).label j) → i = j)
    (e : Fin n → β) (i j : Fin (size (X ∘ e)))
    (h : JetWord.owner (X ∘ e) i = JetWord.owner (X ∘ e) j)
    (hi : b (labels (X ∘ e) i)) (hj : b (labels (X ∘ e) j)) : i = j := by
  obtain ⟨v, i, j, rfl, rfl⟩ := same_owner (X ∘ e) h
  rw [labels_place] at hi hj
  rw [hX (e v) i j hi hj]

/-- Let every nonzero pairing be between a letter of type `b` and a letter which is not of type
`b`, and let every word have at most one letter of type `b`. Then a contributing matching has at
most one loop. The weights with one loop vanish if there is a topological direction
(`Graph.I_odd_loops`). So the words are at tree level. -/
theorem treeLevel_of_charge (hT : 1 ≤ T) (b : ι → Prop)
    (hb : ∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j))
    (hX : ∀ r (i j : Fin (X r).len), b ((X r).label i) → b ((X r).label j) → i = j) :
    G.TreeLevel X := by
  intro n e p hp
  by_contra hn
  have hc := card_pairs_le p (b ∘ labels (X ∘ e)) Finset.univ (fun f hf => by
    obtain ⟨i, hi, _, _, hbi, _⟩ := G.output_ends _ _ p _ b hb hn f hf
    exact ⟨i, hi, hbi, Finset.mem_univ _⟩) (charge_unique X b hX e)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  refine hn (G.output_eq_zero _ _ p _ fun j K hj _ lam k q => K.I_odd_loops hT ?_ lam 0 q)
  rw [hj, show loops (n+1) p.val.card = 1 by unfold loops at hp ⊢; omega]
  exact odd_one

/-- Let the letters of type `b` be as in `treeLevel_of_charge`, and let letters with a nonzero
pairing have the same height. In each word let the letter of type `b` be higher than the letters
which are not of type `b`. Then a contributing matching has no loop, in any dimension. So the
words are at tree level. -/
theorem treeLevel_of_height (b : ι → Prop) (hb : ∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j))
    (hX : ∀ r (i j : Fin (X r).len), b ((X r).label i) → b ((X r).label j) → i = j)
    (ht : ι → ℕ) (hp : ∀ i j, G.pair i j ≠ 0 → ht i = ht j)
    (hh : ∀ r (i j : Fin (X r).len), b ((X r).label i) → ¬b ((X r).label j) →
      ht ((X r).label j) < ht ((X r).label i)) : G.TreeLevel X := by
  intro n e p hl
  by_contra hn
  have hc := card_pairs_lt p (b ∘ labels (X ∘ e)) (ht ∘ labels (X ∘ e)) n.succ_pos (fun f hf => by
    obtain ⟨i, hi, j, hj, hbi, hbj, h⟩ := G.output_ends _ _ p _ b hb hn f hf
    exact ⟨i, hi, j, hj, hbi, hbj, h.elim (hp _ _) fun h => (hp _ _ h).symm⟩)
    (charge_unique X b hX e) (fun i j h hi hj => by
      obtain ⟨v, i, j, rfl, rfl⟩ := same_owner (X ∘ e) h
      simp only [Function.comp_apply, labels_place] at hi hj ⊢
      exact hh (e v) i j hi hj)
  unfold loops at hl
  omega

/-- If all pairings of letters which occur in the words are zero, no matching contributes to the
brackets of the words. -/
theorem output_isolated (hX : ∀ r s (i : Fin (X r).len) (j : Fin (X s).len),
      G.pair ((X r).label i) ((X s).label j) = 0)
    (e : Fin (n+1) → β) (c : ℂ) (p : Matching (JetWord.owner (X ∘ e)))
    (P : Jets (Fin (size (X ∘ e))) H) : G.output (labels (X ∘ e)) c p P = 0 := by
  by_contra hn
  obtain ⟨f, hf⟩ := G.output_nonempty _ c p P hn
  exact G.output_pairs _ c p P hn f hf (hX _ _ _ _)

/-- If all pairings of letters which occur in the words are zero, the words are at tree level. -/
theorem treeLevel_of_isolated (hX : ∀ r s (i : Fin (X r).len) (j : Fin (X s).len),
    G.pair ((X r).label i) ((X s).label j) = 0) : G.TreeLevel X :=
  fun _ e p _ => G.output_isolated X hX e 1 p _

/-- The bracket of two words with one contraction, without coefficients: the sum of the terms of
the matchings with one pair. -/
def single (x : Fin 2 → JetWord ι H) : In G.odd H :=
  ∑ p : Matching (JetWord.owner x) with p.val.card = 1,
    G.realizeClass (JetWord.labels x ∘ freeLabel p)
      (G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)))

section Reduction

variable {X} in
/-- At tree level a contributing matching is one pair between two words. -/
theorem TreeLevel.one_pair {G : PairingData ι H T} (hX : G.TreeLevel X) (hd : 0 < H+T)
    (e : Fin (n+1) → β) (p : Matching (JetWord.owner (X ∘ e)))
    (hn : G.output (labels (X ∘ e)) 1 p (tensorJets (jets (X ∘ e))) ≠ 0) :
    n = 1 ∧ p.val.card = 1 := by
  have hL := (G.output_support _ p _ hn).1
  have hp := Finset.card_pos.mpr (G.output_nonempty _ _ p _ hn)
  exact laman_tree (graph p) hd (hL.connected hd hp) hL
    (Nat.eq_zero_of_not_pos fun h => hn (hX n e p h))

/-- The bracket of words with coefficients, as a sum over the matchings. -/
theorem wordBracket_sum (hd : 0 < H+T) (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ)
    (r : Fin (n+1) → R) (h : R) :
    G.wordBracket hd x t r h = ∑ p : Matching (JetWord.owner x),
      G.realizeClass (labels x ∘ freeLabel p) (G.output (labels x) 1 p (tensorJets (jets x)))
        ⊗ₜ[ℂ] (h ^ loops (n+1) p.val.card * collect (degree G.odd ∘ x) t r Finset.univ) := by
  rw [wordBracket, gradedBracket_word]
  rfl

/-- At tree level the bracket of any number of words other than two vanishes. -/
theorem wordBracket_higher (hd : 0 < H+T) (hX : G.TreeLevel X) (hn : n ≠ 1)
    (e : Fin (n+1) → β) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) :
    G.wordBracket hd (X ∘ e) t r h = 0 := by
  rw [wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [not_not.mp fun hp => hn (hX.one_pair hd e p hp).1, map_zero, zero_tmul]

/-- At tree level the bracket of two words has only terms with one contraction. -/
theorem wordBracket_two (hd : 0 < H+T) (hX : G.TreeLevel X) (e : Fin 2 → β) (t : Fin 2 → ℕ)
    (r : Fin 2 → R) (h : R) :
    G.wordBracket hd (X ∘ e) t r h =
      G.single (X ∘ e) ⊗ₜ[ℂ] collect (degree G.odd ∘ X ∘ e) t r Finset.univ := by
  rw [wordBracket_sum, single, sum_tmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · rename_i hp
    rw [hp, show loops (1+1) 1 = 0 from rfl, pow_zero, one_mul]
  · rename_i hp
    rw [not_not.mp fun hn => hp (hX.one_pair hd e p hn).2, map_zero, zero_tmul]

variable [Fintype β]

/-- At tree level eta is one half of the sum over the ordered pairs of words of the terms with one
contraction. The terms of all orders greater than two vanish. In particular eta does not depend on
the loop parameter `h`. -/
theorem finiteEta_tree (hd : 0 < H+T) (hX : G.TreeLevel X) (h : R) (v : β → ℕ) (c : β → R)
    (m : ℕ) (hm : 3 ≤ m) :
    G.finiteEta hd h X v c m = (2 : ℂ)⁻¹ • ∑ e : Fin 2 → β,
      G.single (X ∘ e) ⊗ₜ[ℂ]
        Koszul.collect (JetWord.degree G.odd ∘ X ∘ e) (v ∘ e) (c ∘ e) Finset.univ := by
  rw [finiteEta, Finset.sum_eq_single 0]
  · rw [etaOrder, show Nat.factorial (0+2) = 2 from rfl, Nat.cast_ofNat]
    congr 1
    exact Finset.sum_congr rfl fun e _ => G.wordBracket_two X hd hX e _ _ h
  · intro k _ hk
    rw [etaOrder, Finset.sum_eq_zero, smul_zero]
    exact fun e _ => G.wordBracket_higher X hd hX (by omega) e _ _ h
  · exact fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0

/-- The formula of `finiteEta_tree` for coefficients in an ideal with `I^m = 0` and for any such
`m`. If `m ≤ 2` both sides are zero. -/
theorem finiteEta_tree_ideal (hd : 0 < H+T) (hX : G.TreeLevel X) (h : R) (v : β → ℕ) (c : β → R)
    {I : Ideal R} {m : ℕ} (hm : I^m = ⊥) (hc : ∀ i, c i ∈ I) :
    G.finiteEta hd h X v c m = (2 : ℂ)⁻¹ • ∑ e : Fin 2 → β,
      G.single (X ∘ e) ⊗ₜ[ℂ]
        Koszul.collect (JetWord.degree G.odd ∘ X ∘ e) (v ∘ e) (c ∘ e) Finset.univ := by
  rw [G.finiteEta_stable hd h X v c hm hc (le_max_left m 3)]
  exact G.finiteEta_tree X hd hX h v c _ (le_max_right m 3)

omit [Fintype β] in
/-- At loop parameter zero a summand of the bracket has one pair of two words. -/
theorem output_loopless (hd : 0 < H+T) (x : Fin (n+1) → JetWord ι H)
    (p : Matching (JetWord.owner x)) (h0 : loops (n+1) p.val.card = 0)
    (hp : G.output (labels x) 1 p (tensorJets (jets x)) ≠ 0) : n = 1 ∧ p.val.card = 1 := by
  have hL := (G.output_support _ p _ hp).1
  exact laman_tree (graph p) hd
    (hL.connected hd (Finset.card_pos.mpr (G.output_nonempty _ _ p _ hp))) hL h0

/-- **The classical limit.** At loop parameter zero eta is one half of the sum over the ordered
pairs of words of the terms with one contraction, for all words. -/
theorem finiteEta_classical (hd : 0 < H+T) (v : β → ℕ) (c : β → R) (m : ℕ) (hm : 3 ≤ m) :
    G.finiteEta hd 0 X v c m = (2 : ℂ)⁻¹ • ∑ e : Fin 2 → β,
      G.single (X ∘ e) ⊗ₜ[ℂ]
        Koszul.collect (JetWord.degree G.odd ∘ X ∘ e) (v ∘ e) (c ∘ e) Finset.univ := by
  rw [finiteEta,Finset.sum_eq_single 0]
  · rw [etaOrder,show Nat.factorial (0+2) = 2 from rfl,Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [wordBracket_sum,single,sum_tmul,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split
    · rename_i hp
      rw [hp,show loops (1+1) 1 = 0 from rfl,pow_zero,one_mul]
    · rename_i hp
      by_cases h0 : loops (0+2) p.val.card = 0
      · rw [not_not.mp fun hn => hp (G.output_loopless hd _ p h0 hn).2,map_zero,zero_tmul]
      · rw [zero_pow h0,zero_mul,tmul_zero]
  · intro k _ hk
    rw [etaOrder,Finset.sum_eq_zero,smul_zero]
    intro e _
    rw [wordBracket_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h0 : loops (k+2) p.val.card = 0
    · rw [not_not.mp fun hn => (show k+1 ≠ 1 by omega) (G.output_loopless hd _ p h0 hn).1,
        map_zero,zero_tmul]
    · rw [zero_pow h0,zero_mul,tmul_zero]
  · exact fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0

/-- If all pairings of letters which occur in the words are zero, eta vanishes for all
coefficients and in all orders. -/
theorem finiteEta_isolated (hd : 0 < H+T)
    (hX : ∀ r s (i : Fin (X r).len) (j : Fin (X s).len),
      G.pair ((X r).label i) ((X s).label j) = 0)
    (h : R) (v : β → ℕ) (c : β → R) (m : ℕ) : G.finiteEta hd h X v c m = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [etaOrder, Finset.sum_eq_zero, smul_zero]
  intro e _
  rw [wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [G.output_isolated X hX, map_zero, zero_tmul]

variable (hd : 0 < H+T) (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H+T))
  (v : β → ℕ) (c : β → R)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
  (he : G.present X c = g.val)

include hp hc ht he

/-- Eta of a coupling class with a presentation by words at tree level is one half of the sum over
the ordered pairs of words of the terms with one contraction. The conditions on the presentation
are those of `eta_eq`. -/
theorem eta_tree (hX : G.TreeLevel X) :
    (G.eta hd hG P g).val = (2 : ℂ)⁻¹ • ∑ e : Fin 2 → β,
      G.single (X ∘ e) ⊗ₜ[ℂ]
        Koszul.collect (JetWord.degree G.odd ∘ X ∘ e) (v ∘ e) (c ∘ e) Finset.univ := by
  rw [G.eta_eq hd hG P g X v c P.nil hp hc ht he]
  exact G.finiteEta_tree_ideal X hd hX P.hbar v c P.nil hc

/-- Eta of a coupling class vanishes if the class is presented by words such that all pairings of
letters which occur in the words are zero. -/
theorem eta_isolated (hX : ∀ r s (i : Fin (X r).len) (j : Fin (X s).len),
    G.pair ((X r).label i) ((X s).label j) = 0) : G.eta hd hG P g = 0 := by
  apply Subtype.ext
  rw [G.eta_eq hd hG P g X v c P.nil hp hc ht he]
  exact G.finiteEta_isolated X hd hX P.hbar v c P.bound

end Reduction

end PairingData
end Operator
end Pairing
end HTProof
end
