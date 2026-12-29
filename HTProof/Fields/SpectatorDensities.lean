module

public import HTProof.Fields.Solutions.AttachedDefect
public import HTProof.Fields.Solutions.LetterMapAlgebra

/-!
# Terms of the bulk which do not change the equation on a defect

Layer F, for statement D21 of `SPEC.md`. Let `b` be a type of fields of the bulk, for example the
momenta, and let `O` be a density of the bulk without letters of type `b`, whose letters are paired
only with letters of type `b` (`SpectatorLetters`), for example a density without momenta. Let the
coupling `g` of the bulk and the coupling `δ` on the defect have no letters of type `b`. Then the
vector field on the coupling of the defect does not change if `O ⊗ k` is added to `g`
(`FiniteCoupling.eta_add_spectator`). This also holds for the coupling `g + F ⊗ x`, if the words of
the density `F` have at most one letter of type `b` and can be joined only through such letters
(`AttachedLetters`, `FiniteCoupling.eta_add_spectator_density`). A graph with a vertex `O` has too
few edges.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Operator.PairingData
open scoped Classical

variable {ι κ R : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {b : ι → Prop} {O : Alg G.odd (h+r)}

/-- **Words which are joined only to letters of type `b`.** No letter of the word is of type `b`,
and every letter with which one of them is paired is of type `b`. -/
def SpectatorLetters (G : PairingData ι (h+r) (t+s)) (b : ι → Prop) (n : ℕ) (a : Fin n → ι) :
    Prop :=
  ∀ i, ¬b (a i) ∧ ∀ j, G.pair (a i) j ≠ 0 ∨ G.pair j (a i) ≠ 0 → b j

/-- With a letter of type `b` in front such a word can be joined only once. -/
theorem SpectatorLetters.attached_cons {i : ι} (hi : b i) {n : ℕ} {a : Fin n → ι}
    (ha : SpectatorLetters G b n a) : AttachedLetters G b (n+1) (Fin.cons i a) := by
  have h0 (j : Fin (n+1)) (hj : b (Fin.cons (α := fun _ => ι) i a j)) : j = 0 := by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hj (ha j).1
  refine ⟨fun j k hj hk => (h0 j hj).trans (h0 k hk).symm, fun j k hk => ?_⟩
  induction j using Fin.cases with
  | zero => exact .inl hi
  | succ j => exact .inr ((ha j).2 k hk)

/-- Words which are joined only to letters of type `b` can be joined only once. -/
theorem SpectatorLetters.attached {n : ℕ} {a : Fin n → ι} (ha : SpectatorLetters G b n a) :
    AttachedLetters G b n a :=
  ⟨fun i _ hi _ => absurd hi (ha i).1, fun i j hj => .inr ((ha i).2 j hj)⟩

variable [Fintype ι]

section Charge

variable (hs : O ∈ wordSpan G.odd (SpectatorLetters G b))

include hs

/-- The density `O` does not change the fields which are not of type `b`. -/
theorem fieldVariation_spectator {i : ι} (hi : ¬b i) : G.fieldVariation O i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : G.pair j i = 0
  · rw [hj, zero_smul]
  · rw [euler_absent _ _ (wordSpan_adjoin (S := {k | k ≠ j}) (fun n a ha k hk =>
      hi ((ha k).2 i (.inl (hk ▸ hj)))) hs), smul_zero]

variable (hc : 0 < r+s) (hO : Homogeneous G.odd (h+r+(t+s)) O)

/-- The charge of `O` is zero on operators of the defect without letters of type `b`. -/
theorem bulkCharge_spectator {x : Alg (theory G.odd A r).odd h}
    (hx : x ∈ letterAlgebra (theory G.odd A r).odd h {c | ∀ d, c = .inl d → ¬b d.1}) :
    bulkCharge G A hc hO x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, hc', q, rfl⟩ := hx
    rcases c with c | c
    · rw [bulkCharge_jet, fieldVariation_spectator hs (hc' c rfl), map_zero, map_zero]
    · exact bulkCharge_field _ _ _ _ _ _
  | algebraMap z => exact bulkCharge_scalar _ _ _ _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [bulkCharge_mul, hx, hy, zero_mul, mul_zero, add_zero]

variable [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- The charge of `O` is zero on couplings of the defect without letters of type `b`. -/
theorem charge_spectator {δ : Local G.odd A r ⊗[ℂ] R} {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ) (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) (x : R) :
    TensorProduct.map (chargeClass G A hc hO) (LinearMap.mulLeft ℂ x) δ = 0 := by
  rw [← hy.monomials.value_eq, Family.value, PairingData.present, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h2 := (theory G.odd A r).localClass_word (y.word l.1).pos (y.word l.1).label
    fun j c => l.2.val (j, c)
  refine (congrArg (· ⊗ₜ[ℂ] _) ((congrArg (chargeClass G A hc hO) h2).trans ?_)).trans
    (zero_tmul _ _)
  rw [chargeClass_class, bulkCharge_spectator hs hc hO, map_zero]
  exact wordSpan_adjoin (C := fun n a => ∀ i, a i ∈ {c | ∀ d, c = .inl d → ¬b d.1})
    (fun _ _ ha => ha) (Submodule.subset_span ⟨_, _, _, hy' l.1, rfl⟩)

end Charge

namespace FiniteCoupling

variable [Ring R] [Algebra ℂ R] {P : Parameters R} (hG : G.fields.Compatible)
  (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (hO : Homogeneous G.odd (h+r+(t+s)) O) (hs : O ∈ wordSpan G.odd (SpectatorLetters G b)) {k : R}
  (hk : k ∈ P.ideal) (hk' : P.parity k = k) {g : G.SpaceAt P (h+r+(t+s))}
  (hg : g.val ∈ smallSpan G P (Wall.wordsWithout b (h+r))) {δ : FiniteCoupling G A P}
  {y : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val)
  (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1)

include hG hA hs hg hy hy'

/-- **Terms without letters of type `b` do not change the equation on the defect.** The couplings
`g` and `δ` contain no letters of type `b`. -/
theorem eta_add_spectator :
    (eta hd hc (g + G.coupling P hO hk hk') δ).val = (eta hd hc g δ).val := by
  rw [eta_add_charge hG hA hd hc hO (wordSpan_mono _ (fun _ _ ha => ha.attached) hs) hk hk' hg hy
    hy', charge_spectator hs hc hO hy hy', smul_zero, add_zero]

/-- The same if the coupling of the bulk contains also a density `F` whose words can be joined only
once by a letter of type `b`. -/
theorem eta_add_spectator_density {F : Alg G.odd (h+r)} (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (hb : F ∈ wordSpan G.odd (AttachedLetters G b)) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    (eta hd hc (g + G.coupling P hO hk hk' + G.coupling P hF hx hx') δ).val =
      (eta hd hc (g + G.coupling P hF hx hx') δ).val := by
  have h0 : smallSpan G P {x | SpectatorLetters G b x.len x.label} ≤
      smallSpan G P (Wall.wordsWithout b (h+r)) :=
    Submodule.span_mono fun _ ⟨w, hw, z⟩ => ⟨w, fun a => (hw a).1, z⟩
  have h1 : (g + G.coupling P hO hk hk').val ∈ smallSpan G P (Wall.wordsWithout b (h+r)) :=
    add_mem hg (h0 (Wall.density_mem G hO hs hk))
  rw [eta_add_charge hG hA hd hc hF hb hx hx' h1 hy hy',
    eta_add_spectator hG hA hd hc hO hs hk hk' hg hy hy',
    eta_add_charge hG hA hd hc hF hb hx hx' hg hy hy']

end FiniteCoupling

end HTProof.Pairing.Defect.Intrinsic
end
