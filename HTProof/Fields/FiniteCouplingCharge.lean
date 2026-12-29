module

public import HTProof.Fields.DefectCharge
public import HTProof.Fields.FiniteCouplingValues

/-!
# Single edges for couplings on a defect which need not be small

Layer F, for statements D9 and D12 of `SPEC.md`. The couplings are `F ⊗ x` in the bulk, with a small
even parameter `x`, and `E ⊗ y` on the defect. Here `E` contains only letters of the bulk fields,
and `y` is any even parameter, for example a complex number. If only graphs with a single edge join
the bulk to the defect, as in `DefectCharge.lean`, the vector field on the coupling of the defect is

  `η(F ⊗ x, E ⊗ y) = (-1)^d [{F, E}] ⊗ x y`   (`FiniteCoupling.eta_tree`),

where `d` is the dimension of the bulk and `{F, ·}` is the charge of `F` on the operators of the
defect. There is no term with `y` alone, because the letters of the bulk fields are unpaired in the
theory on the defect (`eta_unpaired`).

For small `y` this is `defectEta_tree`. A formula `c ⊗ x y` for the vector field, with a fixed class
`c`, extends from small to arbitrary `y` (`FiniteCoupling.eta_ofOperator`). For the coupling `E ⊗ ζ`
over the polynomials in a variable `ζ` both sides agree for every nilpotent value of `ζ`. So they
agree over the polynomials, and one can put `ζ = y`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Polynomial
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- **Unpaired letters** do not contribute to the eta function: if `E` contains only letters from a
set `S` of unpaired letters, then `η(E ⊗ y) = 0`. -/
theorem Operator.PairingData.eta_unpaired {ν : Type} {H T : ℕ} (G : PairingData ν H T)
    (hd : 0 < H+T) (hG : G.fields.Compatible) {S : Set ν} (hS : ∀ i ∈ S, Unpaired G i)
    {E : Alg G.odd H} (hE : Homogeneous G.odd (H+T) E)
    (hb : E ∈ Algebra.adjoin ℂ {x | ∃ i ∈ S, ∃ p, jet G.odd i p = x}) {y : R} (hy : y ∈ P.ideal)
    (hy' : P.parity y = y) : G.eta hd hG P (G.coupling P hE hy hy') = 0 := by
  obtain ⟨w, rfl⟩ := exists_words _ (adjoin_wordSpan _ _ hb) hE
  refine Subtype.ext ((G.eta_eq hd hG P _ w.input (fun _ => 0) (fun i => w.coeff i.val • y) P.nil
    (G.degree_input w) (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hy)
    (fun i => by rw [map_smul, hy', pow_zero, one_smul]) (G.present_input w y)).trans ?_)
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PairingData.etaOrder, Finset.sum_eq_zero, smul_zero]
  exact fun e _ => G.wordBracket_unpaired (v := 0) (fun j => hS _ (w.good _ j)) _ _ _ hd

namespace Defect.Intrinsic.FiniteCoupling

variable {ι κ : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {F : Alg G.odd (h+r)} (hF : Homogeneous G.odd (h+r+(t+s)) F)
  {E : Alg (theory G.odd A r).odd h} (hE : Homogeneous (theory G.odd A r).odd (h+t) E)
  (hb : E ∈ bulkOperators G A) {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)

include hA in
/-- **From small to arbitrary coefficients.** Let `E` be an operator on the defect which contains
only letters of the bulk fields. Suppose that for some class `c` of operators on the defect and for
all small even parameters `x` and `y` the vector field at `F ⊗ x`, `E ⊗ y` is `c ⊗ x y`. Then this
holds for all small even `x` and all even `y`, which need not be small. -/
theorem eta_ofOperator (c : Local G.odd A r)
    (h0 : ∀ {V : Type} [Ring V] [Algebra ℂ V] (Q : Parameters V) {x y : V} (hx : x ∈ Q.ideal)
      (hx' : Q.parity x = x) (hy : y ∈ Q.ideal) (hy' : Q.parity y = y),
      (defectEta hA hd hc (G.coupling Q hF hx hx')
        ((theory G.odd A r).coupling Q hE hy hy')).val = c ⊗ₜ[ℂ] (x * y))
    (hy : P.parity y = y) : (eta hd hc (G.coupling P hF hx hx') (.ofOperator hE hb hy)).val =
      c ⊗ₜ[ℂ] (x * y) := by
  -- the vector field at `F ⊗ x`, `E ⊗ ζ` over the polynomials in `ζ`, and its value for `ζ = a`
  let z := (eta hd hc (G.coupling P.polynomial hF (P.constants.ideal x hx)
    ((P.constants.graded x).trans (congrArg _ hx'))) (.ofOperator hE hb (a := X) (map_X _))).val
  have h1 {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q) {a : V}
      (ha : Q.parity a = a) : (P.specialize f a ha).alg.toLinearMap.lTensor _ z =
        (eta hd hc (G.coupling Q hF (f.ideal x hx) ((f.graded x).trans (congrArg _ hx')))
          (.ofOperator hE hb ha)).val :=
    (eta_natural hA hd hc _ _ _).trans (congrArg₂ (fun g δ => (eta hd hc g δ).val)
      (Subtype.ext (congrArg (_ ⊗ₜ[ℂ] ·) (P.specialize_C f a ha x)))
      (Subtype.ext (congrArg (_ ⊗ₜ[ℂ] ·) (eval₂_X _ _))))
  have h2 {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q) {a : V}
      (ha : Q.parity a = a) : (P.specialize f a ha).alg.toLinearMap.lTensor _
        (c ⊗ₜ[ℂ] (C x * X)) = c ⊗ₜ[ℂ] (f.alg x * a) :=
    congrArg (c ⊗ₜ[ℂ] ·) ((map_mul (P.specialize f a ha).alg _ _).trans
      (congrArg₂ _ (P.specialize_C f a ha x) (eval₂_X _ _)))
  -- the formula over the polynomials
  have h3 : z = c ⊗ₜ[ℂ] (C x * X) := by
    refine sub_eq_zero.mp (P.polynomial_separate _ fun Q f a ha hq => ?_)
    rw [map_sub, h1 f ha, h2 f ha, sub_eq_zero]
    exact (congrArg Subtype.val (eta_ofSmall hA hd hc _
      ((theory G.odd A r).coupling Q hE hq ha))).trans (h0 Q _ _ hq ha)
  let f := Deformation.identity P
  exact (h1 f hy).symm.trans ((congrArg _ h3).trans (h2 f hy))

include hG hA in
/-- **D9 for couplings on a defect which need not be small.** Let only graphs with a single edge
join the bulk to the defect: there are at least two topological directions normal to the defect, or
the densities are charged (`Charged`). Let `E` contain only letters of the bulk fields. For every
small even `x` and every even `y`, which need not be small, the vector field on the coupling of the
defect at `F ⊗ x`, `E ⊗ y` is the class of the charge `{F, E}`, times `x y` and the sign `(-1)^d`,
where `d` is the dimension of the bulk. -/
theorem eta_tree [Fintype ι] (hm : 2 ≤ s ∨ ∃ b, Charged G A F E b) (hy : P.parity y = y) :
    (eta hd hc (G.coupling P hF hx hx') (.ofOperator hE hb hy)).val =
      (-1 : ℂ) ^ (h+r+(t+s)) •
        (theory G.odd A r).localClass (bulkCharge G A hc hF E) ⊗ₜ[ℂ] (x * y) := by
  rw [smul_tmul']
  refine eta_ofOperator hA hd hc hF hE hb hx hx' _ (fun Q x y hx hx' hy hy' => ?_) hy
  rw [defectEta_tree G A Q hG hA hd hc hF hE hm hx hx' hy hy', smul_tmul',
    PairingData.eta_unpaired _ _ _ (Set.forall_mem_range.mpr unpaired_bulk) _ hb]
  exact add_zero _

end Defect.Intrinsic.FiniteCoupling
end HTProof.Pairing
end
