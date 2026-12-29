module

public import HTProof.Fields.Solutions.MappedCouplings
public import HTProof.Fields.IsolatedWords
public import HTProof.Fields.Wall.AttachedCoupling

/-!
# Couplings which are joined once or not at all, for a defect of any codimension

Layer F, for statement D21 of `SPEC.md`. The bulk coupling is `g`, and `δ` is the coupling on a
defect of any codimension.

* `FiniteCoupling.eta_add_charge`: let `V` be a density of the bulk which can be joined only once
  (`AttachedLetters`), by a letter of a type `b` which does not occur in `g` and `δ`. If `V ⊗ x` is
  added to the bulk coupling, the vector field on the coupling of the defect changes by the charge
  `(-1)^d x {V, δ}`, where `d` is the dimension of the bulk. For a wall between two bulk theories
  this is `Wall.eta_add_charge`.
* `FiniteCoupling.eta_add_isolated_finite`: a coupling on the defect which consists of restrictions
  of fields of the bulk, and which are not paired with the fields of the bulk in `g` and `δ`, can be
  added to `δ` without a change of the vector field. For small couplings this is
  `FiniteCoupling.eta_add_isolated`.
* `FieldMap.bulk_letters`, `FieldMap.coupling_letters`: the images of couplings under a map of the
  fields contain only letters which are images.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData JetWord
open Defect.Intrinsic.Wall (wordsWithout wordsFrom density_mem)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

namespace FiniteCoupling

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

include hG hA

/-- **A bulk coupling which can be joined only once.** Let no word of `g` and `δ` contain a letter
of type `b`. If `V ⊗ x` is added to the bulk coupling, the vector field on the coupling of the
defect changes by `(-1)^d x {V, δ}`, where `d` is the dimension of the bulk. -/
theorem eta_add_charge [Fintype ι] {b : ι → Prop} {V : Alg G.odd (h+r)}
    (hV : Homogeneous G.odd (h+r+(t+s)) V) (hs : V ∈ wordSpan G.odd (AttachedLetters G b)) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) {g : G.SpaceAt P (h+r+(t+s))}
    (h₀ : g.val ∈ smallSpan G P (wordsWithout b (h+r))) {δ : FiniteCoupling G A P}
    {y : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val)
    (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) :
    (eta hd hc (g + G.coupling P hV hx hx') δ).val = (eta hd hc g δ).val +
      (-1 : ℂ) ^ (h+r+(t+s)) •
        TensorProduct.map (chargeClass G A hc hV) (LinearMap.mulLeft ℂ x) δ.val := by
  obtain ⟨c, k0, m0, s0, v0⟩ := exists_family G P g.prop h₀
  obtain ⟨u, k2, m2, s2, v2⟩ := exists_family G P (G.coupling P hV hx hx').prop
    (density_mem G hV hs hx)
  have hv : Attached G b c u y := ⟨k0, hy', fun k => (k2 k).1, fun k => (k2 k).2⟩
  let Bc := Family.presentation m0 s0 v0
  let Bu := Family.presentation m2 s2 v2
  let Bs : Defect.Presentation G P (h+r+(t+s)) (g + G.coupling P hV hx hx') :=
    Family.presentation (f := c.add u) (Sum.forall.mpr ⟨m0, m2⟩) (Sum.forall.mpr ⟨s0, s2⟩)
      ((Family.value_add _ _).trans (congrArg₂ (· + ·) v0 v2))
  let Z : Defect.Presentation G P (h+r+(t+s)) 0 := .zero G P
  let N := max (max (Finite.vertexBound P (.ofPresentation Bc))
    (Finite.vertexBound P (.ofPresentation Bu))) (max (Finite.vertexBound P (.ofPresentation Bs))
      (Finite.vertexBound P (.ofPresentation Z)))
  have e0 : Finite.orderedEta G A P.hbar (.ofPresentation Z) y N = 0 := by
    rw [Finite.orderedEta_sorted]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : IsEmpty (Family.ofPresentation Z).Index := inferInstanceAs (IsEmpty Empty)
    rw [Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
  have e1 : Finite.orderedEta G A P.hbar (.ofPresentation Bs) y N =
      Finite.orderedEta G A P.hbar (.ofPresentation Bc) y N +
        Finite.orderedEta G A P.hbar (.ofPresentation Bu) y N :=
    Finite.orderedEta_attached (G := G) (A := A) (ℏ := P.hbar) hv (by omega) N
  have e2 := eta_charge hG hA hd hc hV hs hx hx' hy hy'
  rw [eta_eq_ordered hG hA hd hc Bu hy ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ N),
    eta_eq_ordered hG hA hd hc Z hy ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ N), e0,
    smul_zero, add_zero, add_sub_cancel_left] at e2
  rw [← e2, eta_eq_ordered hG hA hd hc Bs hy ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ N),
    eta_eq_ordered hG hA hd hc Bc hy ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ N), e1,
    smul_add]
  exact (_root_.add_assoc _ _ _).symm

omit hG in
/-- **Interactions on the defect which are joined to nothing do not change the vector field**, also
if their coefficients are not small. Let the letters of the bulk in `g`, `δ` and `ε` be from the set
`S`, and let the words of `ε` have only restrictions of letters which are not paired with a letter
from `S`. Then the vector fields for `δ` and for `δ + ε` are equal. For small `ε` this is
`eta_add_isolated`. -/
theorem eta_add_isolated_finite {S : Set ι} {g : G.SpaceAt P (h+r+(t+s))}
    (hg : g.val ∈ smallSpan G P (wordsFrom S (h+r)))
    {δ ε : FiniteCoupling G A P} {y z : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val)
    (hy' : ∀ k a c, (y.word k).label a = .inl c → c.1 ∈ S) (hz : Presents G A P z ε.val)
    (hz' : ∀ k a, ∃ c, (z.word k).label a = .inl c ∧ c.1 ∈ S ∧
      ∀ j ∈ S, G.pair c.1 j = 0 ∧ G.pair j c.1 = 0) :
    (eta hd hc g (δ.add ε)).val = (eta hd hc g δ).val := by
  obtain ⟨c, k0, m0, s0, v0⟩ := exists_family G P g.prop hg
  let B := Family.presentation m0 s0 v0
  let Y := y.add z
  let c₀ : Y.Index → R := Sum.elim y.coeff fun _ => 0
  have p1 : Presents G A P Y (δ.add ε).val := hy.add hz
  have p2 : Presents G A P (Y.withCoeff c₀) δ.val := by
    refine ⟨Sum.forall.mpr ⟨hy.homogeneous, fun i => ⟨(hz.homogeneous i).1, ?_⟩⟩,
      Sum.forall.mpr ⟨hy.small, fun i => .inl (zero_mem _)⟩, ?_⟩
    · change P.parity 0 = _ • (0 : R)
      rw [map_zero, smul_zero]
    · refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) hy.value_eq ?_).trans (add_zero _))
      exact Finset.sum_eq_zero fun i _ => tmul_zero _ _
  let N := Finite.vertexBound P (.ofPresentation B)
  rw [eta_eq hA hd hc B p1 (le_refl N), eta_eq hA hd hc B p2 (le_refl N)]
  refine Finite.eta_isolated (G := G) (A := A) (S := S) (y := Y) (T := fun k => ∃ m, k = .inr m)
    (c := Y.coeff) (c' := c₀) ⟨k0, Sum.forall.mpr ⟨hy', fun k a c hq => ?_⟩, ?_⟩ hd hc ?_ N
  · obtain ⟨c', hc', h5, -⟩ := hz' k a
    rw [show (Y.word (.inr k)).label a = _ from hc'] at hq
    exact Sum.inl.inj hq ▸ h5
  · rintro _ ⟨m, rfl⟩ l
    obtain ⟨c', hc', -, h6⟩ := hz' m l
    exact ⟨c', hc', h6⟩
  · rintro (k | k) hk
    · rfl
    · exact absurd ⟨k, rfl⟩ hk

omit hG in
/-- **Interactions on the defect which are joined to nothing do not change the vector field.** Let
the letters of the bulk in `g` and `δ` be from the set `S`, and let `n` be a small coupling which
consists of restrictions of letters which are not paired with a letter from `S`. Then the vector
fields for `δ` and for `δ + n` are equal. -/
theorem eta_add_isolated {S : Set ι} {g : G.SpaceAt P (h+r+(t+s))}
    (h₀ : g.val ∈ smallSpan G P (wordsFrom S (h+r))) {δ δ' : FiniteCoupling G A P}
    {y : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val)
    (hy' : ∀ k a c, (y.word k).label a = .inl c → c.1 ∈ S) {n : Local G.odd A r ⊗[ℂ] R}
    (hn : n ∈ couplings P.parity (theory G.odd A r).odd h P.ideal (h+t))
    (hn' : n ∈ smallSpan (theory G.odd A r) P {x | ∀ l, ∃ c, x.label l = .inl c ∧ c.1 ∈ S ∧
      ∀ j ∈ S, G.pair c.1 j = 0 ∧ G.pair j c.1 = 0}) (he : δ'.val = δ.val + n) :
    (eta hd hc g δ').val = (eta hd hc g δ).val := by
  obtain ⟨z, m, s, v⟩ := exists_family (theory G.odd A r) P hn hn'
  have hz : Presents G A P z n := ⟨s, fun k => .inl (v.1 k), v.2⟩
  rw [show δ' = δ.add ⟨n, z, hz⟩ from Subtype.ext he]
  exact eta_add_isolated_finite hA hd hc h₀ hy hy' hz m

end FiniteCoupling

/-! ### The letters in the images of couplings -/

namespace FieldMap

variable {ι' κ' : Type} {G' : PairingData ι' (h+r) (t+s)} {A' : PairingData κ' h t}
  (M : FieldMap G A G' A')

/-- The letters in the image of a coupling of the bulk. -/
theorem bulk_letters (g : G.SpaceAt P (h+r+(t+s))) : (M.bulk.space g).val ∈
    smallSpan G' P {x | ∀ a, ∃ i, x.label a = M.bulk.label i} := by
  obtain ⟨B⟩ := Defect.presentation_exists G P _ g
  have h1 := M.bulk.family_value (Family.ofPresentation B)
  have h2 : (M.bulk.space g).val = (M.bulk.family (.ofPresentation B)).value G' :=
    (h1.trans (congrArg _ B.presents)).symm
  rw [h2]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span
    ⟨_, fun a => ⟨_, rfl⟩, _, M.bulk.family_small (Family.small_presentation B) k, rfl⟩

/-- The letters in the image of a coupling on the defect. -/
theorem coupling_letters (δ : FiniteCoupling G A P) : ∃ y : Family (Label ι' κ' r) h R,
    Presents G' A' P y (M.coupling δ).val ∧ ∀ k a, ∃ c, (y.word k).label a = M.letters.label c :=
  let ⟨y, hy⟩ := δ.prop
  ⟨M.letters.family y, M.presents_family hy, fun _ _ => ⟨_, rfl⟩⟩

end FieldMap

end HTProof.Pairing.Defect.Intrinsic
end
