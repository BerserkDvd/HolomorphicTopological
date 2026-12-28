module

public import HTProof.Fields.FiniteCouplingBound
public import HTProof.Fields.Wall.StepPresentations

/-!
# The vector field does not contain the additional letter `f`

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f` let
the couplings be sums of words without `f`, and of sources. A source is a word on the wall with a
single letter, which is a letter of the bulk, for example `f`. Then the vector field contains no
letter `f`, neither in the bulk (`eta_partnerFree`) nor on the wall (`Finite.eta_partnerFree`). For
in a connected graph with at least two vertices the only letter of a source is joined to another
vertex, so it is not a letter of the output (`free_partnerFree`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator TensorProduct JetWord Graph
open scoped Classical

/-! ### The bulk -/

section Bulk

variable {μ ν R : Type} {H T : ℕ} [Ring R] [Algebra ℂ R] {F : PairingData μ H T}
  {P : Parameters R} {c : μ → ν ⊕ Bool}

/-- The bracket of words without the letter `f` is a sum of such words. -/
theorem wordBracket_partnerFree (hd : 0 < H+T) {n : ℕ} {x : Fin (n+1) → JetWord μ H}
    (hx : ∀ v, x v ∈ StepLabels.partnerFree c H) (t : Fin (n+1) → ℕ) {r : Fin (n+1) → R}
    (hr : ∀ v, r v ∈ P.ideal) (h : R) :
    F.wordBracket hd x t r h ∈ smallSpan F P (StepLabels.partnerFree c H) := by
  rw [← F.present_bracket x t r h hd]
  exact Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨F.matchWord x s,
    fun j => hx _ _, _, Ideal.pow_le_self (Nat.succ_ne_zero n) (F.match_mem x t r h hr s), rfl⟩

/-- The eta function of a small coupling without the letter `f` does not contain `f`. -/
theorem eta_partnerFree (hF : F.fields.Compatible) (hd : 0 < H+T) (z : ℂ)
    {g : F.SpaceAt P (H+T)} {f : Family μ H R} (h1 : f.Homogeneous F P (H+T)) (h2 : f.Small P)
    (h3 : f.value F = g.val) (h4 : ∀ k, f.word k ∈ StepLabels.partnerFree c H) :
    (F.eta hd hF (P.withLoop z) g).val ∈ smallSpan F P (StepLabels.partnerFree c H) := by
  rw [F.eta_eq hd hF (P.withLoop z) g f.word f.parity f.coeff P.nil (fun k => (h1 k).1) h2
    (fun k => (h1 k).2) h3]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ =>
    wordBracket_partnerFree hd (fun v => h4 (e v)) _ (fun v => h2 (e v)) _)

end Bulk

namespace Defect.Intrinsic

variable {ι κ R : Type} {h t : ℕ} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-! ### The labels in the bulk and on the wall -/

/-- The labels of the bulk theory with the additional letters. -/
theorem bulkLabels {H T : ℕ} (G : PairingData ι H T) :
    StepLabels G.withStep G id .inl (.inr false) where
  old _ := rfl
  new := rfl
  of_old _ _ h := h.symm
  of_new _ h := h
  odd_old _ := rfl
  even := rfl

/-- The kind of a letter on the wall: a letter of the given theory, or the restriction of `e` or
`f`. -/
def wallKind : Label (ι ⊕ Bool) κ 0 → Label ι κ 0 ⊕ Bool
  | .inl (.inl i, q) => .inl (.inl (i, q))
  | .inl (.inr x, _) => .inr x
  | .inr k => .inl (.inr k)

/-- The labels on the wall with the additional letters. -/
theorem wallLabels {H T : ℕ} (G : PairingData ι H T) (A : PairingData κ h t) :
    StepLabels (theory G.withStep.odd A 0) (theory G.odd A 0) wallKind stepWallLabel
      (.inl (.inr false, 0)) where
  old a := by rcases a with ⟨i, q⟩ | k <;> rfl
  new := rfl
  of_old m a hm := by
    rcases m with ⟨i | x, q⟩ | k
    · exact (Sum.inl.inj hm) ▸ rfl
    · exact (Sum.inr_ne_inl hm).elim
    · exact (Sum.inl.inj hm) ▸ rfl
  of_new m hm := by
    rcases m with ⟨i | x, q⟩ | k
    · exact (Sum.inl_ne_inr hm).elim
    · rw [show x = false from Sum.inr.inj hm, Subsingleton.elim q 0]
    · exact (Sum.inl_ne_inr hm).elim
  odd_old a := by rcases a with ⟨i, q⟩ | k <;> rfl
  even := rfl

/-! ### The wall -/

/-- A source: a word on the wall with a single letter, which is a letter of the bulk. -/
def IsSource (x : JetWord (Label (ι ⊕ Bool) κ 0) h) : Prop :=
  x.len = 1 ∧ ∀ j, (x.label j).isLeft

/-- The words at the vertices of a graph: a word contains no letter `f`, or it has only one
letter. -/
theorem tuple_partnerFree {β γ : Type} {b : β → JetWord (ι ⊕ Bool) (h+0)}
    {y : γ → JetWord (Label (ι ⊕ Bool) κ 0) h}
    (hb : ∀ k, b k ∈ StepLabels.partnerFree id (h+0))
    (hy : ∀ k, y k ∈ StepLabels.partnerFree wallKind h ∨ IsSource (y k)) (k : β ⊕ γ) :
    (∀ j, (Sum.elim (bulkWord κ ∘ b) (defectWord ∘ y) k).label j ≠ .inl (.inr true)) ∨
      (Sum.elim (bulkWord κ ∘ b) (defectWord ∘ y) k).len = 1 := by
  rcases k with k | k
  · exact .inl fun j hj => hb k j (Sum.inl.inj hj)
  refine (hy k).imp (fun h1 j hj => h1 j ?_) fun h1 => h1.1
  change (asJet ((y k).label j)).1 = _ at hj
  rcases h2 : (y k).label j with ⟨i | x, q⟩ | k'
  · rw [h2] at hj
    exact (Sum.inl_ne_inr (Sum.inl.inj hj)).elim
  · rw [h2] at hj
    exact congrArg _ (Sum.inr.inj (Sum.inl.inj hj))
  · rw [h2] at hj
    exact (Sum.inr_ne_inl hj).elim

/-- In a connected graph the free letters are not letters of sources. -/
theorem free_partnerFree {κ' : Type} {n : ℕ} {x : Fin (n+1) → JetWord ((ι ⊕ Bool) ⊕ κ') (h+0)}
    (hx : ∀ v, (∀ j, (x v).label j ≠ .inl (.inr true)) ∨ (x v).len = 1) (hn : 0 < n)
    (p : Matching (JetWord.owner x)) (hp : (graph p).Connected) (r : Fin (unused p).card) :
    JetWord.labels x (freeLabel p r) ≠ .inl (.inr true) := by
  obtain ⟨v, hv⟩ : ∃ v, JetWord.owner x (freeLabel p r) = v := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := place_surj x hv
  rcases hx v with h1 | h1
  · rw [← hj, labels_place]
    exact h1 j
  -- the only letter of `v` is joined to another vertex
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨z, hz⟩ := exists_ne v
  obtain ⟨d, hd, l, hl, hw⟩ := exists_paired p hp hz.symm
  obtain ⟨j', hj'⟩ := place_surj x hw
  have : Subsingleton (Fin (x v).len) := h1 ▸ inferInstance
  rw [Subsingleton.elim j' j, hj] at hj'
  exact ((Finset.mem_filter.mp (freeLabel_mem p r)).2 d hd (hj' ▸ hl)).elim

/-- The polynomial in the free letters of a graph gives words with these letters. -/
theorem realize_partnerFree {G : PairingData ι (h+0) (t+1)} (A : PairingData κ h t) {k : ℕ}
    {a : Fin k → (ι ⊕ Bool) ⊕ κ} (ha : ∀ j, a j ≠ .inl (.inr true)) (hk : 0 < k)
    (Q : Graph.Defect.Momenta k h 0) : realize A a hk G.withStep.odd Q ∈
      Submodule.span ℂ ((theory G.withStep.odd A 0).wordClass ''
        StepLabels.partnerFree (wallKind (ι := ι)) h) := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | monomial p z =>
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, realize_monomial]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    unfold projectWord
    split
    · refine Submodule.subset_span ⟨_, fun j => ?_, rfl⟩
      change wallKind (project (a j, _)) ≠ _
      have h1 := ha j
      rcases h2 : a j with (i | _ | _) | i
      · exact Sum.inl_ne_inr
      · exact fun h => Bool.false_ne_true (Sum.inr.inj h)
      · exact (h1 h2).elim
      · exact Sum.inl_ne_inr
    · exact Submodule.zero_mem _

namespace Finite

variable {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t} {n N : ℕ}
  {b : Family (ι ⊕ Bool) (h+0) R} {y : Family (Label (ι ⊕ Bool) κ 0) h R}
  (hb : b.Small P) (hy : SmallOnDefect P y)
  (hb' : ∀ k, b.word k ∈ StepLabels.partnerFree id (h+0))
  (hy' : ∀ k, y.word k ∈ StepLabels.partnerFree wallKind h ∨ IsSource (y.word k))

include hb hy hb' hy'

/-- The contribution of a tuple of words to the vector field contains no letter `f`. -/
theorem etaTuple_partnerFree (χ : Orientation) (hc : 0 < 0+1) (ℏ : R)
    (e : Fin (n+1) → b.Index ⊕ y.Index) :
    etaTuple (G := G.withStep) (A := A) ℏ b y χ hc e ∈
      smallSpan (theory G.withStep.odd A 0) P (StepLabels.partnerFree wallKind h) := by
  unfold etaTuple
  split
  swap
  · exact Submodule.zero_mem _
  rename_i he
  have hn : 0 < n := by
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := he
    refine Nat.pos_of_ne_zero fun hn => ?_
    subst hn
    exact Finset.mem_compl.mp hv' ((Fin.ext (by omega) : v = v') ▸ hv)
  refine Submodule.sum_mem _ fun p _ => ?_
  unfold etaTerm
  split
  · rename_i hp
    exact Submodule.smul_mem _ _ (tmul_mem_smallSpan (realize_partnerFree A
      (free_partnerFree (fun v => tuple_partnerFree hb' hy' (e v)) hn p hp.1) hp.2 _)
        (Ideal.mul_mem_left _ _ (tuple_collect hb hy e he.2 _)))
  · exact Submodule.zero_mem _

/-- **The vector field on the coupling of the wall contains no letter `f`.** -/
theorem eta_partnerFree (hd : 0 < h+t) (hc : 0 < 0+1) (ℏ : R) :
    eta (G := G.withStep) (A := A) ℏ b y hd hc N ∈
      smallSpan (theory G.withStep.odd A 0) P (StepLabels.partnerFree wallKind h) := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun e _ => ?_)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ =>
        etaTuple_partnerFree hb hy hb' hy' _ hc ℏ e)))
  -- a word with only letters of the bulk is unpaired in the theory on the wall
  by_cases h1 : ∃ v, ∀ j, Unpaired (theory G.withStep.odd A 0) (((y.word ∘ e) v).label j)
  · obtain ⟨v, hv⟩ := h1
    rw [PairingData.wordBracket_unpaired _ hv _ _ _ hd]
    exact Submodule.zero_mem _
  · have h2 (v) : ¬ ∀ j, ((y.word (e v)).label j).isLeft := fun h => h1 ⟨v, fun j => by
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (h j)
      exact (congrArg (Unpaired _) ha).mpr (unpaired_bulk a)⟩
    exact wordBracket_partnerFree hd (fun v => (hy' (e v)).resolve_right fun h => h2 v h.2) _
      (fun v => (hy (e v)).resolve_right (h2 v)) _

end Finite

end Defect.Intrinsic
end HTProof.Pairing
end
