module

public import HTProof.Fields.CoefficientFactors
public import HTProof.Fields.PlaneWaveBodies

/-!
# Perturbations which do not interact

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Let `A`, `U` and `V` be couplings
with plane waves. Let the coefficients of `U` lie in a left ideal `J` of the parameters and those of
`V` in a left ideal `J'` (`WaveSum.CoeffIn`), such that `x y = 0` and `y x = 0` for all `x` in `J`
and `y` in `J'`. Then the vector field satisfies `η(A + U + V) + η(A) = η(A + U) + η(A + V)`. This
is proved for a theory without a defect (`WaveSum.eta_additive`) and for the vector field on a
defect (`WaveSum.lineEta_additive`), where each of `A`, `U`, `V` consists of a coupling in the bulk
and a coupling on the defect. If `J² = 0`, one can take `J' = J`. Then the identity says that
`η(A + U) - η(A)` is additive in the perturbation `U`.

The proof. The vector field is a sum over tuples of words. The term of a tuple contains the product
of the coefficients of its words. So it is zero if the tuple contains a word of `U` and a word of
`V` (`Koszul.collect_eq_zero`). The other tuples contain no word of `V` or no word of `U`, and those
which contain neither are counted twice on the right side (`Overlap.sum_tuples`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

section Tuples

variable {I I₀ I₁ I₂ : Type*}

/-- The set `I` is the union of the subsets `I₁` and `I₂`, and `I₀` is their intersection. The
subsets are given by injections. -/
structure Overlap (a : I₁ → I) (b : I₂ → I) (c : I₀ → I) : Prop where
  left : Function.Injective a
  right : Function.Injective b
  both : Function.Injective c
  cover : ∀ x, x ∈ Set.range a ∨ x ∈ Set.range b
  inter : ∀ x, x ∈ Set.range c ↔ x ∈ Set.range a ∧ x ∈ Set.range b

/-- The sum over the tuples in a subset, which is given by an injection. -/
theorem sum_tuples_range {K M : Type*} [Fintype I] [Fintype K] [AddCommMonoid M] {g : K → I}
    (hg : Function.Injective g) {n : ℕ} (f : (Fin n → I) → M) :
    ∑ e : Fin n → K, f (g ∘ e) = ∑ e with ∀ i, e i ∈ Set.range g, f e := by
  refine (Finset.sum_map Finset.univ ⟨(g ∘ ·), hg.comp_left⟩ f).symm.trans
    (Finset.sum_congr ?_ fun _ _ => rfl)
  ext e
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨e, rfl⟩ i
    exact ⟨e i, rfl⟩
  · intro he
    choose e' he' using he
    exact ⟨e', funext he'⟩

/-- **Inclusion and exclusion for tuples.** Let `f` vanish on the tuples which have an entry outside
`I₁` and an entry outside `I₂`. Then the sum of `f` over all tuples plus the sum over the tuples in
`I₁ ∩ I₂` is the sum over the tuples in `I₁` plus the sum over the tuples in `I₂`. -/
theorem Overlap.sum_tuples {M : Type*} [Fintype I] [Fintype I₀] [Fintype I₁] [Fintype I₂]
    [AddCommMonoid M] {a : I₁ → I} {b : I₂ → I} {c : I₀ → I} (h : Overlap a b c) {n : ℕ}
    (f : (Fin n → I) → M)
    (hf : ∀ e i j, i ≠ j → e i ∉ Set.range a → e j ∉ Set.range b → f e = 0) :
    ∑ e, f e + ∑ e, f (c ∘ e) = ∑ e, f (a ∘ e) + ∑ e, f (b ∘ e) := by
  rw [sum_tuples_range h.left, sum_tuples_range h.right, sum_tuples_range h.both]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_subset (Finset.subset_univ _)
    fun e _ he => ?_).symm (Finset.sum_congr ?_ fun _ _ => rfl)) Finset.sum_union_inter
  · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_forall] at he
    obtain ⟨⟨i, hi⟩, j, hj⟩ := he
    refine hf e i j (fun hij => ?_) hi hj
    subst hij
    exact (h.cover (e i)).elim hi hj
  · ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, h.inter, forall_and]

/-- The subsets `α ⊕ β` and `α ⊕ γ` of `α ⊕ β ⊕ γ`. -/
theorem overlap_sum (α β γ : Type*) : Overlap (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ γ)
    (Sum.map Sum.inl id : α ⊕ γ → (α ⊕ β) ⊕ γ) (Sum.inl ∘ Sum.inl : α → (α ⊕ β) ⊕ γ) where
  left := Sum.inl_injective
  right := Sum.inl_injective.sumMap Function.injective_id
  both := Sum.inl_injective.comp Sum.inl_injective
  cover x := by rcases x with (x | x) | x <;> simp
  inter x := by rcases x with (x | x) | x <;> simp

/-- The disjoint union of two sets with such subsets. -/
theorem Overlap.sumMap {I' I₀' I₁' I₂' : Type*} {a : I₁ → I} {b : I₂ → I} {c : I₀ → I}
    {a' : I₁' → I'} {b' : I₂' → I'} {c' : I₀' → I'} (h : Overlap a b c) (h' : Overlap a' b' c') :
    Overlap (Sum.map a a') (Sum.map b b') (Sum.map c c') where
  left := h.left.sumMap h'.left
  right := h.right.sumMap h'.right
  both := h.both.sumMap h'.both
  cover x := by
    rcases x with x | x
    · simpa using h.cover x
    · simpa using h'.cover x
  inter x := by
    rcases x with x | x
    · simpa using h.inter x
    · simpa using h'.inter x

end Tuples

/-- The bracket is zero if the ordered product of the coefficients is zero. -/
theorem Operator.PairingData.waveBracket_eq_zero {ι R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ}
    (G : PairingData ι H T) (y : Fin (n+1) → JetWord ι H) (μ : Fin (n+1) → Mom H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (ℏ : R)
    (h : collect (degree G.odd ∘ y) t r Finset.univ = 0) : G.waveBracket y μ t r ℏ = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [h, mul_zero, tmul_zero]

/-- The same for the graphs with vertices in the bulk and on the defect. -/
theorem Defect.Intrinsic.mixedWave_eq_zero {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
    (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (ω : Orientation) (ℏ : R)
    (y : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (μ : Fin (n+1) → Mom (h+r))
    (hz : collect (degree (Sum.elim G.odd A.odd) ∘ y) u c Finset.univ = 0) :
    mixedWave G A D hm hu hc ω ℏ y u c μ = 0 := by
  have h0 : Momentum.representative D hm hu hc G A ω ℏ y u c μ = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold Momentum.piece
    split_ifs
    · dsimp only
      rw [hz, mul_zero, tmul_zero, smul_zero]
    · rfl
  rw [mixedWave, Momentum.bracket, h0, map_zero, map_zero]

namespace WaveSum
open Wave Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- All coefficients of the sum lie in `J`. -/
def CoeffIn {H T d : ℕ} {G : PairingData ι H T} (X : WaveSum G P d) (J : Ideal R) : Prop :=
  ∀ i, X.coeff i ∈ J

section Parts

variable {H T d : ℕ} {G : PairingData ι H T}

/-- The words of `X`, with their momenta and coefficients, are the words of `W` with the indices
`a i`. -/
structure Part (X W : WaveSum G P d) (a : X.Index → W.Index) : Prop where
  word : W.word ∘ a = X.word
  momentum : W.momentum ∘ a = X.momentum
  parity : W.parity ∘ a = X.parity
  coeff : W.coeff ∘ a = X.coeff

variable (A U V : WaveSum G P d)

/-- The words of `A + U` as words of `A + U + V`. -/
def inLeft : (A.append U).Index → ((A.append U).append V).Index := Sum.inl

/-- The words of `A + V` as words of `A + U + V`. -/
def inRight : (A.append V).Index → ((A.append U).append V).Index := Sum.map Sum.inl id

/-- The words of `A` as words of `A + U + V`. -/
def inBoth : A.Index → ((A.append U).append V).Index := Sum.inl ∘ Sum.inl

theorem overlap_append : Overlap (inLeft A U V) (inRight A U V) (inBoth A U V) :=
  overlap_sum A.Index U.Index V.Index

theorem part_left : Part (A.append U) ((A.append U).append V) (inLeft A U V) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem part_right : Part (A.append V) ((A.append U).append V) (inRight A U V) := by
  constructor <;> · funext i; rcases i with i | i <;> rfl

theorem part_both : Part A ((A.append U).append V) (inBoth A U V) := ⟨rfl, rfl, rfl, rfl⟩

variable {A U V} {J J' : Ideal R}

/-- The words of `A + U + V` which are not words of `A + U` are the words of `V`. -/
theorem coeff_not_left (hV : V.CoeffIn J') {i : ((A.append U).append V).Index}
    (hi : i ∉ Set.range (inLeft A U V)) : ((A.append U).append V).coeff i ∈ J' := by
  rcases i with i | i
  · exact (hi ⟨i, rfl⟩).elim
  · exact hV i

/-- The words of `A + U + V` which are not words of `A + V` are the words of `U`. -/
theorem coeff_not_right (hU : U.CoeffIn J) {i : ((A.append U).append V).Index}
    (hi : i ∉ Set.range (inRight A U V)) : ((A.append U).append V).coeff i ∈ J := by
  rcases i with (i | i) | i
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact hU i
  · exact (hi ⟨.inr i, rfl⟩).elim

end Parts

section Bulk
variable {H T : ℕ} {G : PairingData ι H T}

/-- The term of the vector field for one tuple of words, without the factor `1/n!`. -/
def bracketTuple {n d : ℕ} (X : WaveSum G P d) (ℏ : R) (e : Fin (n+1) → X.Index) :
    WaveIn G.odd H ⊗[ℂ] R :=
  G.waveBracket (X.word ∘ e) (X.momentum ∘ e) (X.parity ∘ e) (X.coeff ∘ e) ℏ

theorem etaOrder_eq {d : ℕ} (X : WaveSum G P d) (ℏ : R) (k : ℕ) : X.etaOrder ℏ k =
    (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → X.Index, X.bracketTuple ℏ e := rfl

/-- The term of a tuple depends only on its words, with their momenta and coefficients. -/
theorem bracketTuple_part {n d : ℕ} {X W : WaveSum G P d} {a : X.Index → W.Index} (h : Part X W a)
    (ℏ : R) (e : Fin (n+1) → X.Index) : W.bracketTuple ℏ (a ∘ e) = X.bracketTuple ℏ e := by
  rw [bracketTuple, bracketTuple, ← h.word, ← h.momentum, ← h.parity, ← h.coeff]
  rfl

/-- The terms of the vector field with `k+2` inputs. -/
theorem etaOrder_additive {d : ℕ} {J J' : Ideal R} (h1 : ∀ x ∈ J, ∀ y ∈ J', x * y = 0)
    (h2 : ∀ x ∈ J, ∀ y ∈ J', y * x = 0) {A U V : WaveSum G P d} (hU : U.CoeffIn J)
    (hV : V.CoeffIn J') (ℏ : R) (k : ℕ) :
    ((A.append U).append V).etaOrder ℏ k + A.etaOrder ℏ k =
      (A.append U).etaOrder ℏ k + (A.append V).etaOrder ℏ k := by
  simp only [etaOrder_eq, ← smul_add, ← bracketTuple_part (part_left A U V),
    ← bracketTuple_part (part_right A U V), ← bracketTuple_part (part_both A U V)]
  refine congrArg _ ((overlap_append A U V).sum_tuples _ fun e i j hij hi hj => ?_)
  exact G.waveBracket_eq_zero _ _ _ _ _ (collect_eq_zero h1 h2 _ _ hij.symm (coeff_not_right hU hj)
    (coeff_not_left hV hi))

/-- **Two perturbations whose coefficients have product zero do not interact.** Let `U` have
coefficients in `J` and `V` in `J'`, where `J J' = 0` and `J' J = 0`. Then the vector field at
`A + U + V` plus the vector field at `A` is the sum of the vector fields at `A + U` and `A + V`. -/
theorem eta_additive {J J' : Ideal R} (h1 : ∀ x ∈ J, ∀ y ∈ J', x * y = 0)
    (h2 : ∀ x ∈ J, ∀ y ∈ J', y * x = 0) (A U V : WaveSum G P (H+T)) (hU : U.CoeffIn J)
    (hV : V.CoeffIn J') :
    ((A.append U).append V).eta + A.eta = (A.append U).eta + (A.append V).eta := by
  unfold eta
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => etaOrder_additive h1 h2 hU hV _ k

end Bulk

section Line
variable {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The same for the graphs with vertices in the bulk and on the defect: the term of a tuple depends
only on its words, with their momenta and coefficients. -/
theorem mixedTuple_part {n d p : ℕ} {X W : WaveSum G P d} {X' W' : WaveSum (theory G.odd A r) P p}
    {a : X.Index → W.Index} {a' : X'.Index → W'.Index} (ha : Part X W a) (ha' : Part X' W' a')
    (χ : Orientation) (hc : 0 < r+s) (e : Fin (n+1) → X.Index ⊕ X'.Index) :
    mixedTuple W W' χ hc (Sum.map a a' ∘ e) = mixedTuple X X' χ hc e := by
  have hs {M : Type} (f : W.Index → M) (f' : W'.Index → M) :
      Sum.elim f f' ∘ Sum.map a a' ∘ e = Sum.elim (f ∘ a) (f' ∘ a') ∘ e :=
    congrArg (· ∘ e) (Sum.elim_comp_map ..)
  unfold mixedTuple
  simp only [Defect.Oriented.marked_map, hs, Function.comp_assoc, ha.word, ha.momentum, ha.parity,
    ha.coeff, ha'.word, ha'.momentum, ha'.parity, ha'.coeff]

/-- The sums over the graphs with vertices in the bulk and on the defect. -/
theorem mixedEta_additive {d p : ℕ} {J J' : Ideal R} (h1 : ∀ x ∈ J, ∀ y ∈ J', x * y = 0)
    (h2 : ∀ x ∈ J, ∀ y ∈ J', y * x = 0) (χ : Orientation) (hc : 0 < r+s)
    {B U V : WaveSum G P d} (hU : U.CoeffIn J) (hV : V.CoeffIn J')
    {B' U' V' : WaveSum (theory G.odd A r) P p} (hU' : U'.CoeffIn J) (hV' : V'.CoeffIn J') :
    mixedEta ((B.append U).append V) ((B'.append U').append V') χ hc + mixedEta B B' χ hc =
      mixedEta (B.append U) (B'.append U') χ hc + mixedEta (B.append V) (B'.append V') χ hc := by
  unfold mixedEta
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← smul_add, ← mixedTuple_part (part_left B U V) (part_left B' U' V'),
    ← mixedTuple_part (part_right B U V) (part_right B' U' V'),
    ← mixedTuple_part (part_both B U V) (part_both B' U' V')]
  refine congrArg _ (((overlap_append B U V).sumMap (overlap_append B' U' V')).sum_tuples _
    fun e i j hij hi hj => ?_)
  unfold mixedTuple
  split_ifs
  · refine mixedWave_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ (collect_eq_zero h1 h2 _ _ hij.symm ?_ ?_)
    · rw [Function.comp_apply]
      rcases he : e j with l | l
      · exact coeff_not_right hU fun ⟨q, hq⟩ => hj ⟨.inl q, (congrArg Sum.inl hq).trans he.symm⟩
      · exact coeff_not_right hU' fun ⟨q, hq⟩ => hj ⟨.inr q, (congrArg Sum.inr hq).trans he.symm⟩
    · rw [Function.comp_apply]
      rcases he : e i with l | l
      · exact coeff_not_left hV fun ⟨q, hq⟩ => hi ⟨.inl q, (congrArg Sum.inl hq).trans he.symm⟩
      · exact coeff_not_left hV' fun ⟨q, hq⟩ => hi ⟨.inr q, (congrArg Sum.inr hq).trans he.symm⟩
  · rfl

/-- **Two perturbations whose coefficients have product zero do not interact**, for a theory with a
defect. The couplings `A`, `U`, `V` of `eta_additive` are here the pairs `(B, B')`, `(U, U')`,
`(V, V')` of a coupling in the bulk and a coupling on the defect. -/
theorem lineEta_additive {J J' : Ideal R} (h1 : ∀ x ∈ J, ∀ y ∈ J', x * y = 0)
    (h2 : ∀ x ∈ J, ∀ y ∈ J', y * x = 0) (hc : 0 < r+s)
    (B U V : WaveSum G P (h+r+(t+s))) (hU : U.CoeffIn J) (hV : V.CoeffIn J')
    (B' U' V' : WaveSum (theory G.odd A r) P (h+t)) (hU' : U'.CoeffIn J) (hV' : V'.CoeffIn J') :
    ((B.append U).append V).lineEta hc ((B'.append U').append V') + B.lineEta hc B' =
      (B.append U).lineEta hc (B'.append U') + (B.append V).lineEta hc (B'.append V') := by
  unfold lineEta
  rw [add_add_add_comm, ← smul_add, eta_additive h1 h2 B' U' V' hU' hV',
    mixedEta_additive h1 h2 _ hc hU hV hU' hV', smul_add, add_add_add_comm]

end Line
end WaveSum
end HTProof.Pairing
end
