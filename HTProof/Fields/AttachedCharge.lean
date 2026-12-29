module

public import HTProof.Fields.FiniteCouplingOrdered
public import HTProof.Fields.InteractionMaps
public import HTProof.Fields.MonomialWords
public import HTProof.Fields.PendantWords
public import HTProof.Fields.SortedTerms
public import HTProof.Fields.Wall.DifferenceTuples
public import HTProof.Fields.Wall.Independence

/-!
# The vector field for a bulk coupling which can be joined only once

Layer D, for statements D12 and D21 of `SPEC.md`. Let `V` be a density of the bulk, and let `b` be a
type of fields of the bulk, such that the words of `V` have at most one letter of type `b` and every
pairing of one of their letters contains a letter of type `b` (`AttachedLetters`). Let the coupling
`δ` of the defect have no letters of type `b`. Then only graphs with one edge between a word of `V`
and a word of `δ` contribute (`Finite.orderedEta_singles`, `Finite.sortedTerm_single`), and the
vector field on the coupling of the defect for the bulk coupling `V ⊗ x` is

`η_Y(V ⊗ x, δ) = η_Y(0, δ) + (-1)^d x {V, δ}`   (`FiniteCoupling.eta_charge`),

where `d` is the dimension of the bulk and `{V, ·}` is the charge of `V` on the interactions on the
defect, that is, on operators modulo total derivatives and constants (`chargeClass`). The parameter
`x` is small and even, and `δ` need not be small.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

namespace Defect.Intrinsic

variable {ι κ R : Type} {h t r s : ℕ}

section Charge

variable [Fintype ι] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (hc : 0 < r+s)
  {V : Alg G.odd (h+r)} (hV : Homogeneous G.odd (h+r+(t+s)) V)

/-- **The charge `{V, ·}` on the interactions on the defect.** -/
def chargeClass : Local G.odd A r →ₗ[ℂ] Local G.odd A r :=
  descendLinear (bulkCharge G A hc hV) fun a x => by
    rw [← iterD_single, bulkCharge_iterD, iterD_single]

/-- The charge of a class is the class of the charge of a representative. -/
theorem chargeClass_class (x : Alg (theory G.odd A r).odd h) :
    chargeClass G A hc hV ((theory G.odd A r).localClass x) =
      (theory G.odd A r).localClass (bulkCharge G A hc hV x) :=
  descendLinear_class _ _ _ (bulkCharge_scalar G A hc hV) x

end Charge

section Sums

variable [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R}
  {b : ι → Prop} {v : Family ι (h+r) R} {y : Family (Label ι κ r) h R}

namespace Finite

/-- For attached words of the bulk alone only the terms with one word of the bulk and one word on
the defect contribute. -/
theorem orderedEta_singles (hv : Attached G b (Wall.noWords : Family ι (h+r) R) v y)
    (h0 : 0 < h+r+(t+s)) {N : ℕ} (hN : 0 < N) : orderedEta G A ℏ v y N =
      ∑ k : v.Index, ∑ l : y.Index, sortedTerm G A ℏ v y (fun _ : Fin 1 => k)
        fun _ : Fin (0+1) => l := by
  have h1 (i j : ℕ) (hij : i ≠ 0 ∨ j ≠ 0) (u : Fin (i+1) → v.Index) (w : Fin (j+1) → y.Index) :
      sortedTerm G A ℏ v y u w = 0 := by
    by_contra hn
    rw [← sortedTerm_inr_bulk (c := Wall.noWords)] at hn
    have h2 := sortedTerm_attached (u := Sum.inr ∘ u) hv h0 w (a₀ := 0) rfl hn
    omega
  have h2 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  rw [orderedEta_sorted, Finset.sum_eq_single_of_mem 0 h2, Finset.sum_eq_single_of_mem 0 h2]
  · rw [show ((Nat.factorial (0+1) : ℂ) * Nat.factorial (0+1))⁻¹ = 1 by norm_num, one_smul]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun u =>
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun w => by
        refine congrArg₂ (sortedTerm G A ℏ v y) (funext fun a => ?_) (funext fun a => ?_)
        · exact congrArg u (Subsingleton.elim (α := Fin 1) _ _)
        · exact congrArg w (Subsingleton.elim (α := Fin 1) _ _)
  · intro j _ hj
    rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => h1 0 j (.inr hj) u w, smul_zero]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by
      rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => h1 i j (.inl hi) u w,
        smul_zero]

/-- **The term of one attached word of the bulk and one word on the defect** is the sum over the
pairings of a letter of the first with a letter of the second. -/
theorem sortedTerm_single (hv : Attached G b (Wall.noWords : Family ι (h+r) R) v y)
    (hc : 0 < r+s) (k : v.Index) (l : y.Index)
    (hd : ({1} : Finset (Fin 2)).Nonempty) (hu : ({1} : Finset (Fin 2))ᶜ.Nonempty) :
    sortedTerm G A ℏ v y (fun _ : Fin 1 => k) (fun _ : Fin (0+1) => l) =
      pairSum G A hd hu hc ![bulkWord κ (v.word k), defectWord (y.word l)] ⊗ₜ[ℂ]
        (interchange (v.parity k) (degree (Sum.elim G.odd A.odd) (defectWord (y.word l))) •
          (v.coeff k * y.coeff l)) := by
  let c : Family ι (h+r) R := Wall.noWords
  let u : Fin 1 → (c.add v).Index := fun _ => .inr k
  let e : Fin (0+1+0+1) → (c.add v).Index ⊕ y.Index :=
    sortedTuple (i := 1) (j := 0) u fun _ => l
  rw [← sortedTerm_inr_bulk (c := c)]
  have h1 : ({1} : Finset (Fin 2)) = marked e := by
    rw [show e = ![.inl (.inr k), .inr l] from funext fun c => by fin_cases c <;> rfl]
    exact (Wall.marked_two _ _).symm
  generalize ({1} : Finset (Fin 2)) = D at hd hu h1
  subst h1
  have hw : jointWord (c.add v) y ∘ e = ![bulkWord κ (v.word k), defectWord (y.word l)] := by
    funext c
    fin_cases c <;> rfl
  refine (etaTuple_sorted ℏ hc u _).symm.trans ((dite_eq_left ⟨hd, hu⟩).trans ?_)
  rw [← hw, pairSum, sum_tmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [etaTerm_pair]
  split_ifs with hp
  · refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
    rw [hp, show loops (0+1+0+1) 1 = 0 from rfl, pow_zero, one_mul]
    exact collect_two_signed _ _ _
  · refine (congrArg (· ⊗ₜ[ℂ] _) (not_not.mp fun h3 => hp ?_)).trans (zero_tmul _ _)
    obtain ⟨hg, hl, hq, -⟩ := pairTerm_support _ _ hd hu hc _ _ _ p h3
    exact (hv.edge (G := G) (A := A) (by omega) e hd (a₀ := (0 : Fin 2)) ⟨k, rfl⟩ p hg hl hq).2

end Finite

end Sums

/-! ### The formula for the coupling -/

section Coupling

/-- **Words of the bulk which can be joined only once.** At most one letter is of type `b`, and
every pairing of a letter of the word with another letter contains a letter of type `b`. -/
def AttachedLetters (G : PairingData ι (h+r) (t+s)) (b : ι → Prop) (n : ℕ) (a : Fin n → ι) : Prop :=
  (∀ i j, b (a i) → b (a j) → i = j) ∧
    ∀ i j, G.pair (a i) j ≠ 0 ∨ G.pair j (a i) ≠ 0 → b (a i) ∨ b j

variable [Ring R] [Algebra ℂ R] [Fintype ι] {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} {b : ι → Prop}

/-- **The change of the vector field on the defect by a bulk coupling which can be joined only
once** (statement D12). Let `V` be a density of the bulk whose words have the property
`AttachedLetters`, for a type `b` of fields which do not occur in the coupling `δ` of the defect.
Then the vector field for the bulk coupling `V ⊗ x` is the one without bulk coupling plus
`(-1)^d x {V, δ}`, where `d` is the dimension of the bulk. -/
theorem FiniteCoupling.eta_charge (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) (hc : 0 < r+s) {V : Alg G.odd (h+r)} (hV : Homogeneous G.odd (h+r+(t+s)) V)
    (hs : V ∈ wordSpan G.odd (AttachedLetters G b)) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) {δ : FiniteCoupling G A P} {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ.val) (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) :
    (FiniteCoupling.eta hd hc (G.coupling P hV hx hx') δ).val -
      (FiniteCoupling.eta hd hc 0 δ).val = (-1 : ℂ)^(h+r+(t+s)) •
        TensorProduct.map (chargeClass G A hc hV) (LinearMap.mulLeft ℂ x) δ.val := by
  obtain ⟨w, rfl⟩ := exists_words G.odd hs hV
  let B := wordPresentation G P w hV hx hx'
  let Z : Presentation G P (h+r+(t+s)) 0 := .zero G P
  let N := max (max (Finite.vertexBound P (.ofPresentation B))
    (Finite.vertexBound P (.ofPresentation Z))) 1
  have hv : Attached G b (Wall.noWords : Family ι (h+r) R) (.ofPresentation B) y.monomials :=
    ⟨fun k => k.elim, fun k => hy' k.1, fun k => (w.good k.val).1, fun k => (w.good k.val).2⟩
  have e0 : Finite.orderedEta G A P.hbar (.ofPresentation Z) y.monomials N = 0 := by
    rw [Finite.orderedEta_sorted]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : IsEmpty (Family.ofPresentation Z).Index := inferInstanceAs (IsEmpty Empty)
    rw [Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
  rw [FiniteCoupling.eta_eq_ordered hG hA hd hc B hy.monomials
      ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ N),
    FiniteCoupling.eta_eq_ordered hG hA hd hc Z hy.monomials
      ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ N), e0, smul_zero, add_zero,
    add_sub_cancel_left, Finite.orderedEta_singles hv (by omega) (le_max_right _ _ : 1 ≤ N),
    Finset.sum_comm, Finset.smul_sum]
  conv_rhs => rw [← hy.monomials.value_eq]
  refine Eq.trans ?_ (congrArg _ (map_sum _ _ _).symm)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd1 : ({1} : Finset (Fin 2)).Nonempty := by decide
  have hu1 : ({1} : Finset (Fin 2))ᶜ.Nonempty := by decide
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let q : Fin (y.word l.1).len → Fin h → ℕ := fun j c => l.2.val (j, c)
  have h1 (k : (Family.ofPresentation B).Index) : (-1 : ℂ)^(h+t) •
      Finite.sortedTerm G A P.hbar (.ofPresentation B) y.monomials (fun _ : Fin 1 => k)
        (fun _ : Fin (0+1) => l) = (-1 : ℂ)^(h+r+(t+s)) • (w.coeff k.val •
          (theory G.odd A r).localClass (bulkCharge G A hc (word_homogeneous w k.val)
            (product _ (y.word l.1).label q))) ⊗ₜ[ℂ] (x * y.monomials.coeff l) := by
    have h3 (n : ℕ) : interchange ((Family.ofPresentation B).parity k) n = 1 := by
      change interchange 0 n = 1
      rw [interchange, zero_mul, pow_zero]
    rw [Finite.sortedTerm_single hv hc k l hd1 hu1, smul_tmul', h3, one_smul]
    have h2 := pairSum_first G A hd1 hu1 hc k.prop (w.label k.val) (w.order k.val)
      (y.word l.1).pos (y.word l.1).label q (w.parity k.val) (word_homogeneous w k.val) h0
    refine (congrArg (· ⊗ₜ[ℂ] _) h2).trans ?_
    change _ ⊗ₜ[ℂ] ((w.coeff k.val • x) * _) = _
    rw [smul_mul_assoc, tmul_smul, smul_tmul', smul_tmul', smul_comm]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.smul_sum, ← sum_tmul]
  refine congrArg _ ((congrArg (· ⊗ₜ[ℂ] _) ?_).trans (map_tmul (chargeClass G A hc hV)
    (LinearMap.mulLeft ℂ x) ((theory G.odd A r).wordClass (y.monomials.word l)) _).symm)
  have h3 : (theory G.odd A r).wordClass (y.monomials.word l) =
      (theory G.odd A r).localClass (product _ (y.word l.1).label q) :=
    (theory G.odd A r).localClass_word (y.word l.1).pos _ _
  refine Eq.trans ?_ (congrArg (chargeClass G A hc hV) h3).symm
  rw [chargeClass_class, bulkCharge_value, map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm

end Coupling

end Defect.Intrinsic

end HTProof.Pairing
end
