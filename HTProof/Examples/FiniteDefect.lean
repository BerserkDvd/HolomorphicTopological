module

public import HTProof.Examples.LocalOperator
public import HTProof.Fields.FiniteCouplingCharge
public import HTProof.Fields.FiniteCouplingExistence
public import HTProof.Fields.MapLetters

/-!
# Interactions on a defect with arbitrary coefficients

Layer D, statement D12 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a density `F`, and the
defect is `ℂ^h × ℝ^t` with `h+t ≥ 1` and `r+s ≥ 1`. Let `E` be a density on the defect which
contains only letters of the bulk fields, that is, restrictions of the bulk fields and of their
normal derivatives. The defect can also have free fields, with a pairing `A`. The densities define a
theory for all coefficients of `E` (`FiniteCoupling.Consistent`) if for every small even parameter
`x` and every even parameter `y`, for example every complex number, the couplings `F ⊗ x` and
`E ⊗ y` define a perturbative theory. So `x` is a formal parameter, but the strength `y` of the
interaction on the defect can be a number.

Let `F` define a theory in the bulk. It is enough that the vector field on the defect vanishes for
all small `y` (`FiniteCoupling.consistent_iff_eta`). Let also `s ≥ 2`, or let the condition
`Charged` on the letters hold. Then only graphs with a single edge join the bulk to the defect in
the vector field.

* For one pair `x`, `y` with `x y ≠ 0` the couplings `F ⊗ x` and `E ⊗ y` define a theory if and only
  if `{F, E}` is a total derivative along the defect, up to a constant
  (`FiniteCoupling.isTheory_iff_class`). The same condition decides about all coefficients
  (`FiniteCoupling.consistent_iff_class`).
* An operator of the bulk, restricted to the defect as a density, defines a theory for all
  coefficients if and only if, on the defect without fields of its own, it does so for all small
  coefficients
  (`FiniteCoupling.consistent_iff_small`). For the second condition there are criteria in
  `LocalOperator.lean`.

**Gauge theories of BF type**, with `F = ½ b[c, c] + b[c, X] + W` as in `LocalOperator.lean`. If
`h+t` is even, a polynomial `f(X)` in the matter fields defines a theory for all coefficients if and
only if it is invariant (`FiniteDefect.gauge_function`). For `W = 0` and `t+s ≥ 1` every
representation and every invariant polynomial give a theory (`FiniteDefect.gauge_function_matter`),
for example the traces `tr ρ(X)^k` if `X` is in the adjoint representation
(`LocalOperator.trace_invariant` in `TraceOperators.lean`). For `r = 0` and `s = 1` the defect is a
wall with the potential `y f(X)`.

**Not covered.** Points, `h+t = 0`. Terms with fields of the defect, whose coefficients are small in
statement D12.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.PairingData TensorProduct
open scoped Classical

namespace Defect.Intrinsic

variable {ι κ : Type} {h t r s : ℕ}

/-- **The densities `F` in the bulk and `E` on the defect define a perturbative theory for all
coefficients of `E`.** Here `E` contains only letters of the bulk fields. Over every parameter
algebra, for every even `x` in its ideal and every even `y`, which need not be in the ideal, the
couplings `F ⊗ x` and `E ⊗ y` satisfy `FiniteCoupling.IsTheory`. For small `y` see
`Defect.Intrinsic.Consistent`. -/
def FiniteCoupling.Consistent (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (F : Alg G.odd (h+r)) (E : Alg (theory G.odd A r).odd h) : Prop :=
  ∃ (_ : 0 < h+t) (_ : 0 < r+s) (_ : G.fields.Compatible) (_ : A.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (theory G.odd A r).odd (h+t) E)
    (hb : E ∈ bulkOperators G A), ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x y : R)
      (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : P.parity y = y),
      FiniteCoupling.IsTheory (P := P) (G.coupling P hF hx hx') (.ofOperator hE hb hy)

section Restriction

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- The restriction to a defect with fields of its own, in terms of the restriction to a defect
without such fields. -/
theorem mapLetters_restrict (O : Alg G.odd (h+r)) : mapLetters (odd := (labels G.odd h t r).odd)
    (odd' := (theory G.odd A r).odd) (f := Sum.inl) (fun _ => rfl) (Oriented.restrictOp G O) =
      restrictOp G A O := by
  induction O using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [Oriented.restrictOp_jet, restrictOp_jet]
    exact mapLetters_jet (f := Sum.inl) _ _ _
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The restriction of an operator of the bulk contains only letters of the bulk fields. -/
theorem restrictOp_bulk (O : Alg G.odd (h+r)) : restrictOp G A O ∈ bulkOperators G A := by
  rw [← mapLetters_restrict]
  exact mapLetters_adjoin (f := Sum.inl) _ (fun i _ => Set.mem_range_self i) (adjoin_jets _ _)

variable {G} in
/-- The condition for single edges carries over from a defect without fields of its own to a defect
with such fields. -/
theorem charged_restrict {F O : Alg G.odd (h+r)} {b : ι → Prop}
    (hm : Oriented.Charged G F (Oriented.restrictOp G O) b) :
    Charged G A F (restrictOp G A O) b where
  ends := hm.ends
  bulk := hm.bulk
  defect := by
    rw [← mapLetters_restrict]
    refine (Submodule.map_span_le (mapLetters _).toLinearMap _ _).mpr ?_
      (Submodule.mem_map_of_mem hm.defect)
    rintro _ ⟨n, a, p, ha, rfl⟩
    refine Submodule.subset_span ⟨n, Sum.inl ∘ a, p, fun i c hc => Sum.inl.inj hc ▸ ha i, ?_⟩
    rw [product, product]
    exact ((map_orderedProduct _ _).trans (congrArg orderedProduct
      (funext fun i => mapLetters_jet (f := Sum.inl) _ _ _))).symm

end Restriction

namespace FiniteCoupling

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {F O : Alg G.odd (h+r)}
  {E : Alg (theory G.odd A r).odd h} (hd : 0 < h+t) (hc : 0 < r+s) (hB : G.Consistent F)
  (hA : A.fields.Compatible) (hE : Homogeneous (theory G.odd A r).odd (h+t) E)
  (hb : E ∈ bulkOperators G A)

include hb in
/-- **Small coefficients are enough.** Let `F` define a theory in the bulk. Then `F` and `E` define
a theory for all coefficients of `E` if and only if the vector field on the coupling of the defect
vanishes at `F ⊗ x`, `E ⊗ y` for all small even `x` and `y`. -/
theorem consistent_iff_eta : Consistent G A F E ↔
    ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x y : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y),
      defectEta hA hd hc (G.coupling P hB.homogeneous hx hx')
        ((theory G.odd A r).coupling P hE hy hy') = 0 := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, he⟩ R _ _ P x y hx hx' hy hy' => ?_, fun h0 => ⟨hd, hc,
    hB.compatible, hA, hB.homogeneous, hE, hb, fun R _ _ P x y hx hx' hy => ?_⟩⟩
  · exact (eta_ofSmall hA hd hc _ _).symm.trans
      ((isTheory_iff hB.compatible hA hd hc).mp (he R P x y hx hx' hy')).2
  · refine (isTheory_iff hB.compatible hA hd hc).mpr ⟨(consistent_iff_bulkEta (dim_pos hc)
      hB.compatible hB.homogeneous).mp hB R P x hx hx', Subtype.ext ?_⟩
    exact (eta_ofOperator hA hd hc _ hE hb hx hx' 0 (fun Q x y hx hx' hy hy' =>
      (congrArg Subtype.val (h0 _ Q x y hx hx' hy hy')).trans (zero_tmul _ _).symm) hy).trans
        (zero_tmul _ _)

variable [Fintype ι] (hm : 2 ≤ s ∨ ∃ b, Charged G A F E b)

include hd hA hm in
/-- **The criterion for one pair of couplings.** Let `F` define a theory in the bulk, and let `s ≥
2`, or let the condition `Charged` on the letters hold, so that only graphs with a single edge join
the bulk to the defect in the vector field. For a small even `x` and any even `y` the couplings `F ⊗
x` and `E ⊗ y` define a theory if and only if `x y = 0` or the charge of `F` applied to `E` is a
total derivative along the defect, up to a constant. If `x ≠ 0` and `y` is a complex number
different from zero, then `x y ≠ 0`. -/
theorem isTheory_iff_class {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x y : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : P.parity y = y) :
    IsTheory (P := P) (G.coupling P hB.homogeneous hx hx') (.ofOperator hE hb hy) ↔
      x * y = 0 ∨ (theory G.odd A r).localClass (bulkCharge G A hc hB.homogeneous E) = 0 := by
  have h1 := eta_tree hB.compatible hA hd hc hB.homogeneous hE hb hx hx' hm hy
  rw [isTheory_iff hB.compatible hA hd hc, and_iff_right ((consistent_iff_bulkEta (dim_pos hc)
    hB.compatible hB.homogeneous).mp hB R P x hx hx')]
  refine ⟨fun h0 => or_iff_not_imp_left.mpr fun hxy => ?_, fun h0 => Subtype.ext (h1.trans ?_)⟩
  · rw [h0] at h1
    exact Operator.PairingData.zero_of_tmul hxy
      ((smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by norm_num)))
  · rcases h0 with h0 | h0 <;> rw [h0] <;> simp

include hd hA hE hb hm in
/-- **The criterion for all coefficients.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or
let the condition `Charged` on the letters hold, so that only graphs with a single edge join the
bulk to the defect in the vector field. Then `F` and `E` define a theory for all coefficients of `E`
if and only if the charge of `F` applied to `E` is a total derivative along the defect, up to a
constant. -/
theorem consistent_iff_class : Consistent G A F E ↔
    (theory G.odd A r).localClass (bulkCharge G A hc hB.homogeneous E) = 0 := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, he⟩ => ?_, fun h0 => ⟨hd, hc, hB.compatible, hA, hB.homogeneous,
    hE, hb, fun R _ _ P x y hx hx' hy =>
      (isTheory_iff_class hd hc hB hA hE hb hm hx hx' hy).mpr (.inr h0)⟩⟩
  refine ((isTheory_iff_class hd hc hB hA hE hb hm (Parameters.coupling_mem 3) rfl rfl).mp
    (he _ (Parameters.truncated 3) _ 1 (Parameters.coupling_mem 3) rfl rfl)).resolve_left ?_
  rw [mul_one]
  exact left_ne_zero_of_mul (Parameters.coupling_sq 3 le_rfl)

include hd hc hB hA in
/-- **Small and arbitrary coefficients.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or
let the condition `Charged` on the letters hold, so that only graphs with a single edge join the
bulk to the defect in the vector field. Let `O` be an operator of the bulk of the parity of `h+t`,
restricted to the defect. Then `F` and `O` define a theory for all coefficients of `O` if and only
if, on the defect without fields of its own, they do so for all small coefficients
(`Oriented.Consistent`). -/
theorem consistent_iff_small (hO : Homogeneous G.odd (h+t) O)
    (hm : 2 ≤ s ∨ ∃ b, Oriented.Charged G F (Oriented.restrictOp (t := t) G O) b) :
    Consistent G A F (restrictOp G A O) ↔
      Oriented.Consistent G F (Oriented.restrictOp G O) := by
  rw [consistent_iff_class hd hc hB hA (restrictOp_homogeneous G A hO) (restrictOp_bulk G A O)
      (hm.imp_right fun ⟨b, hb⟩ => ⟨b, charged_restrict A hb⟩), bulkCharge_restrict,
    ← mapLetters_restrict, Oriented.consistent_iff hc hB.compatible hB.homogeneous
      (Oriented.restrictOp_homogeneous G hO) hm, and_iff_right hB, Oriented.bulkCharge_restrict]
  exact mapLetters_class (G := labels G.odd h t r) (G' := theory G.odd A r) (f := Sum.inl) _
    Sum.inl_injective

end FiniteCoupling
end Defect.Intrinsic

namespace Examples.FiniteDefect

open MvPolynomial GaugeTheory
open Defect.Intrinsic (restrictOp)
open Defect.Intrinsic.FiniteCoupling (Consistent consistent_iff_small)

variable {h t r s : ℕ} {κ α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) (hd : 0 < h+t) (hc : 0 < r+s) {A : PairingData κ h t}
  (hA : A.fields.Compatible) (hp : Even (h+t))

include hd hc hA hp

/-- **Functions of the matter fields.** Let `½ b[c, c] + b[c, X] + W` define a theory in the bulk.
On a defect of positive even dimension a polynomial `f(X)` defines a theory for all coefficients if
and only if it is invariant. -/
theorem gauge_function {W : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
    (hB : (cotangent (h+r) (t+s) (parity α β)).Consistent (density b e W)) (f : MvPolynomial β ℂ) :
    Consistent (cotangent (h+r) (t+s) (parity α β)) A (density b e W)
        (restrictOp _ _ (GaugeTheory.polynomial f)) ↔
      ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i f = 0 :=
  (consistent_iff_small hd hc hB hA ((polynomial_even f).congr (by
    rw [pow_zero, hp.neg_one_pow])) (.inr ⟨_, LocalOperator.gauge_charged b e hW hB
      (polynomial_base f)⟩)).trans (LocalOperator.gauge_function b e hc hW hB hp f)

/-- **BF theory with matter and a function on a defect.** Let `L` be a finite-dimensional Lie
algebra with a finite-dimensional representation `V`, and `f` an invariant polynomial on `V`. Let
the bulk have a topological direction and the density `½ b[c, c] + b[c, X]`. Then `f(X)` on a defect
of positive even dimension defines a theory for all coefficients. -/
theorem gauge_function_matter [LieModule ℂ L V] (ht : 1 ≤ t+s) {f : MvPolynomial β ℂ}
    (hf : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i f = 0) :
    Consistent (cotangent (h+r) (t+s) (parity α β)) A (density b e 0)
      (restrictOp _ _ (GaugeTheory.polynomial f)) :=
  (gauge_function b e hd hc hA hp (zero_mem _) (gauge_matter b e ht) f).mpr hf

end Examples.FiniteDefect

end HTProof.Pairing
end
