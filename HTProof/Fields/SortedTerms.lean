module

public import HTProof.Analysis.FirstOrderSums
public import HTProof.Fields.FiniteCouplingOrdered
public import HTProof.Fields.JointWord
public import HTProof.Fields.TupleTerm

/-!
# The terms of the vector field for given words of the bulk and on the defect

Layer F, for statements D12, D13 and D21 of `SPEC.md`. Let the couplings be given by families of
words. Then `Finite.orderedEta` is a sum over tuples of `i` words of the bulk and `j` words on the
defect, with the factor `1/(i! j!)` (`orderedEta_sorted`). The term of a tuple is `sortedTerm`, the
sum over all matchings of the letters. It is the term `tupleTerm` of the words, listed in the order
in which the words on the defect come last (`sortedTerm_tuple`).

* `sortedTerm_perm`, `sortedTerm_perm_bulk`: a term does not depend on the order of the words on the
  defect and on the order of the words of the bulk.
* `sortedTerm_listed`: a term is the sum over the matchings of the letters, listed in any order in
  which the letters of each word keep their order (`ListedJets.lean`).
* `sum_first_defect`, `sum_first_bulk`: let the coefficients of a second family of words be
  multiples of an even parameter whose square is zero. Then only the tuples with at most one word of
  the second family contribute.
* `orderedEta_add`: for two families of words on the defect `orderedEta` is the sum of `orderedEta`
  for the first family and of `orderedRest`, the terms with at least one word of the second family.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Finite

open Function Operator Koszul TensorProduct
open JetWord (Reads degree)
open scoped Classical

/-! ### The places of the words of a sorted tuple -/

section Places

variable {i j : ℕ}

/-- The vertices on the defect of a sorted tuple with `i` words in the bulk and `j+1` words on the
defect. -/
def lastPlaces (i j : ℕ) : Finset (Fin (i+j+1)) :=
  Finset.univ.map (Fin.natAddEmb i : Fin (j+1) ↪ Fin (i+j+1))

theorem mem_lastPlaces {k : Fin (i+j+1)} : k ∈ lastPlaces i j ↔ i ≤ k.val := by
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp h
    exact Nat.le_add_right i _
  · intro h
    exact Finset.mem_map.mpr ⟨⟨k.val - i, by omega⟩, Finset.mem_univ _, Fin.ext
      (Nat.add_sub_cancel' h)⟩

/-- The sum over the vertices in the bulk. -/
theorem sum_firstPlaces {M : Type} [AddCommMonoid M] (f : Fin (i+j+1) → M) :
    ∑ k ∈ (lastPlaces i j)ᶜ, f k = ∑ k : Fin i, f (Fin.castAdd (j+1) k) := by
  symm
  refine Finset.sum_of_injOn (Fin.castAdd (j+1)) (Fin.castAdd_injective _ _).injOn (fun k _ => ?_)
    (fun k hk hn => ?_) fun _ _ => rfl
  · refine Finset.mem_coe.mpr (Finset.mem_compl.mpr fun h => ?_)
    exact absurd (mem_lastPlaces.mp h) (not_le.mpr k.isLt)
  · have h1 := mem_lastPlaces.not.mp (Finset.mem_compl.mp hk)
    exact absurd ⟨⟨k.val, not_le.mp h1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩ hn

end Places

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}

/-! ### Sorted tuples -/

section Terms

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (ℏ : R) (b : Family ι (h+r) R)
  (y : Family (Label ι κ r) h R) {i j : ℕ}

/-- The tuple of `i` words of the bulk and `j+1` words on the defect. -/
abbrev sortedTuple {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R} (u : Fin i → b.Index)
    (v : Fin (j+1) → y.Index) : Fin (i+j+1) → b.Index ⊕ y.Index :=
  Fin.append (n := j+1) (Sum.inl ∘ u) (Sum.inr ∘ v)

/-- **The sum over the matchings** for the words `u` of the bulk and the words `v` on the defect, in
this order, with all signs. -/
def sortedTerm (u : Fin i → b.Index) (v : Fin (j+1) → y.Index) : Local G.odd A r ⊗[ℂ] R :=
  ∑ q, orderedTerm (marked (sortedTuple u v)) G A ℏ (jointWord b y ∘ sortedTuple u v)
    (Sum.elim b.parity y.parity ∘ sortedTuple u v) (Sum.elim b.coeff y.coeff ∘ sortedTuple u v) q

/-- The sum over graphs in terms of the words of the bulk and the words on the defect. -/
theorem orderedEta_sorted (N : ℕ) : orderedEta G A ℏ b y N =
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((Nat.factorial (i+1) : ℂ) * Nat.factorial (j+1))⁻¹ •
        ∑ u : Fin (i+1) → b.Index, ∑ v : Fin (j+1) → y.Index, sortedTerm G A ℏ b y u v := rfl

variable {G A ℏ b y}

/-- The term of a sorted tuple as a function of the words, the parities and the coefficients. -/
theorem sortedTerm_tuple (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R)
    (u : Fin i → b.Index) (v : Fin (j+1) → y.Index) : sortedTerm G A ℏ b y u v =
      tupleTerm (lastPlaces i j) G A ℏ
        (Fin.append (n := j+1) (bulkWord κ ∘ b.word ∘ u) (defectWord ∘ y.word ∘ v))
        (Fin.append (n := j+1) (b.parity ∘ u) (y.parity ∘ v))
        (Fin.append (n := j+1) (b.coeff ∘ u) (y.coeff ∘ v)) := by
  have h1 {α : Type} (f : b.Index ⊕ y.Index → α) : f ∘ sortedTuple u v =
      Fin.append (n := j+1) (f ∘ Sum.inl ∘ u) (f ∘ Sum.inr ∘ v) :=
    funext (Fin.addCases (m := i) (n := j+1) (fun k => by simp) fun k => by simp)
  have h2 : marked (sortedTuple u v) = lastPlaces i j := marked_sorted u v
  rw [sortedTerm, h2, h1, h1, h1]
  rfl

/-- For words of the first of two families on the defect the second one can be omitted. -/
theorem sortedTerm_inl (y' : Family (Label ι κ r) h R) (u : Fin i → b.Index)
    (v : Fin (j+1) → y.Index) :
    sortedTerm G A ℏ b (y.add y') u (Sum.inl ∘ v) = sortedTerm G A ℏ b y u v := by
  rw [sortedTerm_tuple, sortedTerm_tuple]
  rfl

/-- For words of the first of two families in the bulk the second one can be omitted. -/
theorem sortedTerm_inl_bulk (b' : Family ι (h+r) R) (u : Fin i → b.Index)
    (v : Fin (j+1) → y.Index) :
    sortedTerm G A ℏ (b.add b') y (Sum.inl ∘ u) v = sortedTerm G A ℏ b y u v := by
  rw [sortedTerm_tuple, sortedTerm_tuple]
  rfl

/-- A term in which the coefficient of one word is zero is zero. -/
theorem sortedTerm_zero (u : Fin i → b.Index) (v : Fin (j+1) → y.Index) {a : Fin (j+1)}
    (ha : y.coeff (v a) = 0) : sortedTerm G A ℏ b y u v = 0 := by
  rw [sortedTerm_tuple]
  exact tupleTerm_zero fun _ => collect_of_zero _ _ (Finset.mem_univ (Fin.natAdd i a))
    ((Fin.append_right _ _ a).trans ha)

/-- **The order of the words does not matter**, neither in the bulk nor on the defect. -/
theorem sortedTerm_perm_both {P : Parameters R} (hG : G.fields.Compatible)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : y.Homogeneous (theory G.odd A r) P (h+t))
    (u : Fin (i+1) → b.Index) (v : Fin (j+1) → y.Index) (τ : Equiv.Perm (Fin (i+1)))
    (σ : Equiv.Perm (Fin (j+1))) :
    sortedTerm G A ℏ b y (u ∘ τ) (v ∘ σ) = sortedTerm G A ℏ b y u v := by
  let π : Equiv.Perm (Fin (i+1+(j+1))) := finSumFinEquiv.permCongr (Equiv.sumCongr τ σ)
  have h3 : sortedTuple (u ∘ τ) (v ∘ σ) = sortedTuple u v ∘ π := by
    have h4 : ∀ c : Fin (i+1+(j+1)), Fin.append (Sum.inl ∘ u ∘ τ) (Sum.inr ∘ v ∘ σ) c =
        Fin.append (α := b.Index ⊕ y.Index) (Sum.inl ∘ u) (Sum.inr ∘ v) (π c) :=
      Fin.addCases (fun a => by simp [π, Equiv.permCongr_apply])
        (fun a => by simp [π, Equiv.permCongr_apply])
    exact funext h4
  have h4 (u : Fin (i+1) → b.Index) (v : Fin (j+1) → y.Index) : sortedTerm G A ℏ b y u v =
      etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc
        (sortedTuple (i := i+1) u v) := (etaTuple_sorted ℏ hc u v).symm
  rw [h4, h4, h3]
  exact etaTuple_perm (master_counted h t r s) hG hA hd hc h1 h2 ℏ (sortedTuple (i := i+1) u v)
    π.symm

/-- **The order of the words on the defect does not matter.** -/
theorem sortedTerm_perm {P : Parameters R} (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) (hc : 0 < r+s) (h1 : b.Homogeneous G P (h+r+(t+s)))
    (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (u : Fin (i+1) → b.Index)
    (v : Fin (j+1) → y.Index) (σ : Equiv.Perm (Fin (j+1))) :
    sortedTerm G A ℏ b y u (v ∘ σ) = sortedTerm G A ℏ b y u v :=
  sortedTerm_perm_both hG hA hd hc h1 h2 u v 1 σ

/-- **The order of the words of the bulk does not matter.** -/
theorem sortedTerm_perm_bulk {P : Parameters R} (hG : G.fields.Compatible)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : y.Homogeneous (theory G.odd A r) P (h+t))
    (u : Fin (i+1) → b.Index) (v : Fin (j+1) → y.Index) (σ : Equiv.Perm (Fin (i+1))) :
    sortedTerm G A ℏ b y (u ∘ σ) v = sortedTerm G A ℏ b y u v :=
  sortedTerm_perm_both hG hA hd hc h1 h2 u v σ 1

/-- **The sum over the matchings of listed letters.** Let the letters `a c` with the derivatives
`z c` at the vertices `w c`, read in increasing order at each vertex, be the words `u` and `v`, and
let the coefficients be even. Then the term is the sum over the matchings of the listed letters. -/
theorem sortedTerm_listed (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) (hb : ∀ k, b.parity k = 0) (hy : ∀ k, y.parity k = 0) (hi : 0 < i) {l : ℕ}
    (u : Fin i → b.Index) (v : Fin (j+1) → y.Index) {D : Finset (Fin (i+j+1))}
    (hD : ∀ c, c ∈ D ↔ i ≤ c.val) {a : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ}
    {w : Fin l → Fin (i+j+1)} (hr : ∀ c, Reads w a z c (jointWord b y (sortedTuple u v c))) :
    sortedTerm G A ℏ b y u v = ∑ p : Matching w, listedJets D G A ℏ
      ((List.ofFn fun a => b.coeff (u a)).prod * (List.ofFn fun a => y.coeff (v a)).prod)
        a z p := by
  have h0 : lastPlaces i j = D := Finset.ext fun c => mem_lastPlaces.trans (hD c).symm
  have h1 : Fin.last (i+j) ∈ D := (hD _).mpr (Nat.le_add_right i j)
  have h2 : Dᶜ.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_compl.mpr fun h =>
    absurd ((hD _).mp h) (by simpa using hi.ne')⟩
  have h3 (c) : jointWord b y (sortedTuple u v c) = Fin.append (n := j+1)
      (bulkWord κ ∘ b.word ∘ u) (defectWord ∘ y.word ∘ v) c :=
    Fin.addCases (m := i) (n := j+1) (fun k => by simp) (fun k => by simp) c
  have h4 : Fin.append (n := j+1) (b.parity ∘ u) (y.parity ∘ v) = fun _ => 0 :=
    funext (Fin.addCases (m := i) (n := j+1) (fun k => (Fin.append_left _ _ _).trans (hb _))
      fun k => (Fin.append_right _ _ _).trans (hy _))
  have h5 (f : Fin (i+j+1) → ℕ) : collect f (fun _ => 0)
      (Fin.append (n := j+1) (b.coeff ∘ u) (y.coeff ∘ v)) Finset.univ =
        (List.ofFn fun a => b.coeff (u a)).prod * (List.ofFn fun a => y.coeff (v a)).prod :=
    (collect_parity_zero _ _).trans
      ((congrArg List.prod (List.ofFn_fin_append (n := j+1) _ _)).trans List.prod_append)
  rw [sortedTerm_tuple, h0, h4, ← h5]
  exact sum_orderedTerm_jets (G := G) (A := A) ℏ a z h1 ⟨_, h1⟩ h2 hc hG hA hd _ _ _
    fun c => h3 c ▸ hr c

end Terms

/-! ### The terms of first order in a second family -/

section Expansion

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R} {i j : ℕ}

variable {a : R} (ha : ∀ s, Commute a s) (h2 : a * a = 0) {b b' : Family ι (h+r) R}
  {y y' : Family (Label ι κ r) h R}

include ha h2

/-- **The terms of first order in a second family on the defect.** The coefficients of this family
are multiples of an even parameter whose square is zero. -/
theorem sum_first_defect (hy : ∀ k, ∃ x, y'.coeff k = a * x) (π : y'.Index → y.Index)
    (u : Fin i → b.Index) : ∑ v : Fin (j+1) → (y.add y').Index, sortedTerm G A ℏ b (y.add y') u v =
      ∑ v : Fin (j+1) → y.Index, (sortedTerm G A ℏ b y u v + ∑ d, ∑ z with π z = v d,
        sortedTerm G A ℏ b (y.add y') u (update (Sum.inl ∘ v) d (.inr z))) := by
  refine (sum_single_choice (Y := y.Index) (Z := y'.Index) π
    (fun v => sortedTerm G A ℏ b (y.add y') u v) fun v d d' hd h3 h4 => ?_).trans
      (Finset.sum_congr rfl fun v _ => ?_)
  · obtain ⟨k, hk⟩ := Sum.isRight_iff.mp h3
    obtain ⟨k', hk'⟩ := Sum.isRight_iff.mp h4
    obtain ⟨x, hx⟩ := hy k
    obtain ⟨x', hx'⟩ := hy k'
    refine (sortedTerm_tuple b (y.add y') u v).trans ?_
    refine tupleTerm_zero fun f => collect_square_zero ha h2 _ _ (i := Fin.natAdd i d)
      (j := Fin.natAdd i d') (fun h => hd (Fin.natAdd_injective _ _ h)) (y := x) (y' := x') ?_ ?_
    · exact (Fin.append_right _ _ _).trans ((congrArg (y.add y').coeff hk).trans hx)
    · exact (Fin.append_right _ _ _).trans ((congrArg (y.add y').coeff hk').trans hx')
  · exact congrArg₂ (· + ·) (sortedTerm_inl y' u v) rfl

/-- **The terms of first order in a second family in the bulk.** The coefficients of this family are
multiples of an even parameter whose square is zero. -/
theorem sum_first_bulk (hb : ∀ k, ∃ x, b'.coeff k = a * x) (π : b'.Index → b.Index)
    (v : Fin (j+1) → y.Index) : ∑ u : Fin i → (b.add b').Index, sortedTerm G A ℏ (b.add b') y u v =
      ∑ u : Fin i → b.Index, (sortedTerm G A ℏ b y u v + ∑ d, ∑ z with π z = u d,
        sortedTerm G A ℏ (b.add b') y (update (Sum.inl ∘ u) d (.inr z)) v) := by
  refine (sum_single_choice (Y := b.Index) (Z := b'.Index) π
    (fun u => sortedTerm G A ℏ (b.add b') y u v) fun u d d' hd h3 h4 => ?_).trans
      (Finset.sum_congr rfl fun u _ => ?_)
  · obtain ⟨k, hk⟩ := Sum.isRight_iff.mp h3
    obtain ⟨k', hk'⟩ := Sum.isRight_iff.mp h4
    obtain ⟨x, hx⟩ := hb k
    obtain ⟨x', hx'⟩ := hb k'
    refine (sortedTerm_tuple (b.add b') y u v).trans ?_
    refine tupleTerm_zero fun f => collect_square_zero ha h2 _ _ (i := Fin.castAdd (j+1) d)
      (j := Fin.castAdd (j+1) d') (fun h => hd (Fin.castAdd_injective _ _ h)) (y := x)
        (y' := x') ?_ ?_
    · exact (Fin.append_left _ _ _).trans ((congrArg (b.add b').coeff hk).trans hx)
    · exact (Fin.append_left _ _ _).trans ((congrArg (b.add b').coeff hk').trans hx')
  · exact congrArg₂ (· + ·) (sortedTerm_inl_bulk b' u v) rfl

end Expansion

/-! ### Two families of words on the defect -/

section Sources

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (ℏ : R) (b : Family ι (h+r) R)
  (y y' : Family (Label ι κ r) h R)

/-- **The terms with a word of the second family**: the part of `orderedEta` for the words `y` and
`y'` on the defect, with at least one word of `y'`. -/
def orderedRest (N : ℕ) : Local G.odd A r ⊗[ℂ] R :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    ((Nat.factorial (i+1) : ℂ) * Nat.factorial (j+1))⁻¹ •
      ∑ u : Fin (i+1) → b.Index, ∑ v : Fin (j+1) → (y.add y').Index with ∃ a, (v a).isRight = true,
        sortedTerm G A ℏ b (y.add y') u v

/-- **Two families on the defect.** The terms without words of the second family are those for the
first family alone. -/
theorem orderedEta_add (N : ℕ) : orderedEta G A ℏ b (y.add y') N =
    orderedEta G A ℏ b y N + orderedRest G A ℏ b y y' N := by
  rw [orderedEta_sorted, orderedEta_sorted, orderedRest, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [← Finset.sum_filter_not_add_sum_filter _
    fun v : Fin (j+1) → (y.add y').Index => ∃ a, (v a).isRight = true]
  refine congrArg (· + _) ?_
  symm
  refine Finset.sum_of_injOn (fun v : Fin (j+1) → y.Index => Sum.inl ∘ v)
    (Sum.inl_injective.comp_left.injOn) (fun v _ => ?_) (fun v hv hn => ?_) fun v _ => ?_
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rintro ⟨a, ha⟩
    exact Bool.false_ne_true ha
  · have h1 (a) : (v a).isLeft = true := by
      by_contra h2
      exact (Finset.mem_filter.mp hv).2 ⟨a, Sum.not_isLeft.mp h2⟩
    exact absurd ⟨fun a => (v a).getLeft (h1 a), Finset.mem_coe.mpr (Finset.mem_univ _),
      funext fun a => Sum.inl_getLeft _ (h1 a)⟩ hn
  · exact (sortedTerm_inl y' u v).symm

/-- If the coefficients of the second family are zero, there is no contribution. -/
theorem orderedRest_zero (N : ℕ) (hy : ∀ k, y'.coeff k = 0) : orderedRest G A ℏ b y y' N = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_, smul_zero]
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hv).2
  refine sortedTerm_zero u v (a := a) ?_
  rcases hc : v a with c | c
  · rw [hc] at ha
    exact absurd ha Bool.false_ne_true
  · exact hy c

end Sources

end HTProof.Pairing.Defect.Intrinsic.Finite
end
