module

public import HTProof.Fields.AffineFamilies
public import HTProof.Fields.DefectCharge
public import HTProof.Fields.JointWord
public import HTProof.Fields.LetterPairs
public import HTProof.Fields.PinnedCouplings
public import HTProof.Fields.PlaneWaveBulk

/-!
# Words on the defect which are joined to nothing

Layer F, for statements D12, D13 and D21 of `SPEC.md`. Let all letters of the bulk in the words of
the couplings be from a set `S`. Consider words on the defect which have only restrictions of
letters which are not paired with a letter from `S` (`IsolatedIn`). In a graph a vertex with such a
word has no edges (`Finite.isolated_support`). So the vector field on the coupling of the defect
does not depend on the coefficients of these words (`Finite.eta_isolated`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul JetWord
open scoped Classical

variable {ι κ R : Type} {h t r s : ℕ}

/-- **Some words on the defect are joined to nothing.** All letters of the bulk in the words of the
families are from the set `S`. The words of `y` with the property `T` have only restrictions of
letters of the bulk which are not paired with a letter from `S`. -/
structure IsolatedIn (G : PairingData ι (h+r) (t+s)) (S : Set ι) (b : Family ι (h+r) R)
    (y : Family (Label ι κ r) h R) (T : y.Index → Prop) : Prop where
  bulk : ∀ k l, (b.word k).label l ∈ S
  wall : ∀ k l c, (y.word k).label l = .inl c → c.1 ∈ S
  null : ∀ k, T k → ∀ l, ∃ c, (y.word k).label l = .inl c ∧
    ∀ j ∈ S, G.pair c.1 j = 0 ∧ G.pair j c.1 = 0

variable [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R}
  {S : Set ι} {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R} {T : y.Index → Prop}

namespace Finite

omit [Ring R] [Algebra ℂ R] in
/-- A connected graph with a nonzero Wick factor and at least two vertices has no vertex with a word
which is joined to nothing. -/
theorem isolated_support (hz : IsolatedIn G S b y T) {n : ℕ} (e : Fin (n+2) → b.Index ⊕ y.Index)
    {V : Fin (n+2)} {m : y.Index} (hV : e V = .inr m) (hm : T m)
    (q : Matching (JetWord.owner (jointWord b y ∘ e))) (hg : (graph q).Connected)
    (hp : ∀ f ∈ q.val, pair G A (marked e) (JetWord.owner (jointWord b y ∘ e))
      (JetWord.labels (jointWord b y ∘ e)) f ≠ 0) : False := by
  let X : Fin (n+2) → JetWord (ι ⊕ κ) (h+r) := jointWord b y ∘ e
  obtain ⟨V', h1⟩ := exists_ne V
  obtain ⟨f, hf, l, hl, hw⟩ := exists_paired q hg h1.symm
  -- the letter `l` is a letter of the word `m`
  have h2 (x) (hx : e V = x) (a) : ∃ a', (X V).label a = (jointWord b y x).label a' := by
    subst hx
    exact ⟨a, rfl⟩
  have h3 (l : Fin (JetWord.size X)) : ∃ a, JetWord.labels X l = (X (JetWord.owner X l)).label a :=
    ⟨_, rfl⟩
  obtain ⟨c, hc, h4⟩ : ∃ c : Jet ι r, JetWord.labels X l = .inl c.1 ∧
      ∀ j ∈ S, G.pair c.1 j = 0 ∧ G.pair j c.1 = 0 := by
    have h5 : ∃ a, JetWord.labels X l = (X V).label a :=
      (show JetWord.owner X l = V from hw) ▸ h3 l
    obtain ⟨a, ha⟩ := h5
    obtain ⟨a', ha'⟩ := h2 _ hV a
    obtain ⟨c, hc, h4⟩ := hz.null m hm a'
    refine ⟨c, (ha.trans ha').trans ?_, h4⟩
    exact congrArg (fun x => (asJet x).1) hc
  obtain ⟨l', hl'⟩ := exists_partner (p := q) (i := l) fun hu =>
    (Finset.mem_filter.mp hu).2 f hf hl
  obtain ⟨c', hc', h5⟩ := partners_pair hp hl' hc
  -- the partner of `l` is a letter from `S`
  have h6 (x) (a) (hx : (jointWord b y x).label a = .inl c') : c' ∈ S := by
    rcases x with k | k
    · exact Sum.inl.inj hx ▸ hz.bulk k a
    · change (asJet ((y.word k).label a)).1 = .inl c' at hx
      rcases h7 : (y.word k).label a with x' | x' <;> rw [h7] at hx
      · exact Sum.inl.inj hx ▸ hz.wall k a x' h7
      · exact absurd hx (by simp [asJet])
  obtain ⟨a, ha⟩ := h3 l'
  have h7 := h4 c' (h6 _ a (ha.symm.trans hc'))
  exact h5.elim (fun h => h h7.1) fun h => h h7.2

/-- **Words which are joined to nothing do not contribute to the vector field on the defect.** The
vector field does not depend on the coefficients of these words. -/
theorem eta_isolated (hz : IsolatedIn G S b y T) (hd : 0 < h+t) (hc : 0 < r+s) {c c' : y.Index → R}
    (h1 : ∀ k, ¬T k → c k = c' k) (N : ℕ) :
    eta (G := G) (A := A) ℏ b (y.withCoeff c) hd hc N =
      eta (G := G) (A := A) ℏ b (y.withCoeff c') hd hc N := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) (congrArg _
    (Finset.sum_congr rfl fun k _ => ?_))
  · rw [PairingData.etaOrder, PairingData.etaOrder]
    refine congrArg _ (Finset.sum_congr rfl fun (e : Fin (k+2) → y.Index) _ => ?_)
    by_cases he : ∃ a, T (e a)
    · obtain ⟨a, ha⟩ := he
      have h2 (l) : Unpaired (theory G.odd A r) ((y.word (e a)).label l) := by
        obtain ⟨c, hc, -⟩ := hz.null _ ha l
        rw [hc]
        exact unpaired_bulk c
      rw [(theory G.odd A r).wordBracket_unpaired (v := a) h2 _ _ _ hd,
        (theory G.odd A r).wordBracket_unpaired (v := a) h2 _ _ _ hd]
    · push Not at he
      exact congrArg (fun c => (theory G.odd A r).wordBracket hd (y.word ∘ e) (y.parity ∘ e) c _)
        (funext fun a => h1 _ (he a))
  · refine congrArg _ (Finset.sum_congr rfl fun (e : Fin (k+2) → b.Index ⊕ y.Index) _ => ?_)
    by_cases hD : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty
    · have h2 (c : y.Index → R) : etaTuple (G := G) (A := A) ℏ b (y.withCoeff c)
          (masterOrientation h t r s) hc e = ∑ p, pairTerm G A (marked e) hD.1 hD.2 hc
            (masterOrientation h t r s) (JetWord.owner (jointWord b y ∘ e))
              (JetWord.labels (jointWord b y ∘ e)) (JetWord.jets (jointWord b y ∘ e)) p ⊗ₜ[ℂ]
                (ℏ ^ loops (k+2) p.val.card * collect (JetWord.degree (Sum.elim G.odd A.odd) ∘
                  jointWord b y ∘ e) (Sum.elim b.parity y.parity ∘ e)
                    (Sum.elim b.coeff c ∘ e) Finset.univ) :=
        (dite_eq_left hD).trans
          (Finset.sum_congr rfl fun p _ => etaTerm_pair G A _ _ _ _ _ _ _ _ _ p)
      rw [h2, h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases he : ∃ a m, e a = .inr m ∧ T m
      · obtain ⟨a, m, ha, hm⟩ := he
        have h2 : pairTerm G A (marked e) hD.1 hD.2 hc (masterOrientation h t r s)
            (JetWord.owner (jointWord b y ∘ e)) (JetWord.labels (jointWord b y ∘ e))
              (JetWord.jets (jointWord b y ∘ e)) p = 0 := by
          by_contra hn
          obtain ⟨hg, -, hp, -⟩ := pairTerm_support _ _ _ _ _ _ _ _ p hn
          exact isolated_support hz e ha hm p hg hp
        rw [h2, zero_tmul, zero_tmul]
      · push Not at he
        have h2 (a) : Sum.elim b.coeff c (e a) = Sum.elim b.coeff c' (e a) := by
          rcases h3 : e a with m | m
          · rfl
          · exact h1 m (he a m h3)
        rw [show Sum.elim b.coeff c ∘ e = Sum.elim b.coeff c' ∘ e from funext h2]
    · have h2 (c : y.Index → R) : etaTuple (G := G) (A := A) ℏ b (y.withCoeff c)
          (masterOrientation h t r s) hc e = 0 := dite_eq_right hD
      rw [h2, h2]

end Finite

end HTProof.Pairing.Defect.Intrinsic
end
