module

public import HTProof.Fields.BackgroundFields
public import HTProof.Fields.Solutions.BackgroundLetters

/-!
# Backgrounds with their source on a defect

Layer F, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the
defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`. In `BackgroundFields.lean` a background `e` in front
of an operator `O` of the bulk is described by a larger theory `sourced M G` with the density
`sourcedDensity G F O`: the background is a field with a conjugate field `f`. In this file the
coupling of the defect gets the source `f`, and the vector field on the coupling of the defect is
computed.

* `sourceCoupling G A P k` is the source `∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` on the defect. Here `∂^n`
  are derivatives normal to the defect. The coefficients `k_(m,n)` are even and need not be small.

**The theorem.** Let `b` be a type of fields of the bulk, for example the momenta, which does not
occur in the bulk coupling `g` and in the coupling `δ` of the defect. Let the words of the density
`F` have at most one letter of type `b`, and let every pairing of one of their letters contain a
letter of type `b` (`AttachedLetters`). Let the operators `O_(m,I)` have no letters of type `b`, and
let their letters be paired only with letters of type `b` (`SpectatorLetters`). Then the vector
field on the coupling of the defect for the bulk coupling `g + sourcedDensity G F O ⊗ x` and the
coupling `δ + ∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` of the defect is the image in the larger theory of

  `η_Y(g + F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_(m,∅)] ⊗ x k_(m,n)`

(`FiniteCoupling.eta_sourced`). Here `[ ]` is the class of the restriction to the defect, modulo
total derivatives along the defect and constants. The operators `O_(m,I)` with `I ≠ ∅` do not occur
in the formula. The vector field is zero if and only if this expression is zero in the theory
without backgrounds (`FiniteCoupling.eta_sourced_eq_zero_iff`). So an anomaly `η_Y(g + F ⊗ x, δ)` of
this form can be cancelled by backgrounds. The equation of the bulk for the larger theory is a
separate condition. For densities which are linear in the momenta see `SourcedMomentum.lean`.

**The proof.** The words of the density `sourcedDensity G F O` can be joined only once, by a letter
of type `b` or by a background (`sourcedDensity_attached`). So this density changes the vector field
by its charge on the coupling of the defect (`FiniteCoupling.eta_add_charge`). The charge on `δ` is
the charge of `F`, because the letters of `δ` are not paired with those of the operators `O_(m,I)`
(`charge_sourced`). The charge on the source `f_(m,∅)` is the variational derivative with respect to
`e_(m,∅)`. This is `O_(m,∅)` minus a total derivative along the defect (`chargeClass_source`).
Without the density the sources are joined to nothing (`FiniteCoupling.eta_sources`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData
open scoped Classical

namespace Defect.Intrinsic

variable {ι κ M R : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} {b : ι → Prop} {F : Alg G.odd (h+r)}
  {O : M → Finset (Fin h) → Alg G.odd (h+r)}

/-! ### The source on the defect -/

section Source

variable [Fintype M] [Ring R] [Algebra ℂ R] {P : Parameters R}

variable (ι κ h) in
/-- The words `∂^n f_(m,∅)` on the defect with the coefficients `k_(m,n)`. -/
def sourceFamily (k : M → (Fin r → ℕ) →₀ R) :
    Family (Label (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) κ r) h R where
  Index := Σ m, (k m).support
  finite := inferInstance
  word i := ⟨1, one_pos, fun _ => .inl (.inr (.inl (i.1, ∅)), i.2.val), fun _ => orders 0⟩
  parity _ := 0
  coeff i := k i.1 i.2.val

variable (G A) in
/-- The words `∂^n f_(m,∅)` with the coefficients `k_(m,n)` present their sum as a coupling on the
defect. The coefficients need not be small, because the letters are restrictions of fields of the
bulk. -/
theorem sourceFamily_presents {k : M → (Fin r → ℕ) →₀ R} (hk : ∀ m n, P.parity (k m n) = k m n) :
    Presents (sourced M G) A P (sourceFamily ι κ h k) (∑ m, ∑ n ∈ (k m).support,
      (theory (sourced M G).odd A r).localClass (sourceLetter G A m n) ⊗ₜ[ℂ] k m n) where
  homogeneous := by
    rintro ⟨m, n⟩
    refine ⟨Eq.trans (congrArg _ ?_) (neg_one_pow_bodd (h+t)), (hk m n.val).trans ?_⟩
    · refine (Finset.card_filter _ _).trans ((Fin.sum_univ_one _).trans ?_)
      change (if (h+t+0).bodd = true then 1 else 0) = (h+t).bodd.toNat
      cases (h+t).bodd <;> rfl
    · change k m n.val = (-1 : ℂ) ^ 0 • k m n.val
      rw [pow_zero, one_smul]
  small _ := .inr fun _ => rfl
  value_eq := by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun m _ => ?_)
    refine Eq.trans ?_ (Finset.sum_coe_sort (k m).support _)
    refine Finset.sum_congr rfl fun n _ => congrArg (· ⊗ₜ[ℂ] k m n.val) ?_
    refine ((theory (sourced M G).odd A r).localClass_word one_pos _ fun _ => 0).trans ?_
    exact congrArg _ (mul_one _)

/-- The coefficients of a source with one even parameter `k` are even. -/
theorem _root_.HTProof.Pairing.Parameters.parity_single {α : Type*} (P : Parameters R) (a b : α)
    {k : R} (hk : P.parity k = k) : P.parity (Finsupp.single a k b) = Finsupp.single a k b := by
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hk, map_zero _]

variable (G A P) in
/-- **The source** `∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` on the defect, with even coefficients `k_(m,n)`
which need not be small. -/
def sourceCoupling (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n) :
    FiniteCoupling (sourced M G) A P :=
  ⟨∑ m, ∑ n ∈ (k m).support,
    (theory (sourced M G).odd A r).localClass (sourceLetter G A m n) ⊗ₜ[ℂ] k m n,
      _, sourceFamily_presents G A hk⟩

/-- **Without the density of the backgrounds the source has no effect.** For a coupling `g` of the
bulk in the fields of `G` the sources are joined to nothing. -/
theorem FiniteCoupling.eta_sources (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) (k : M → (Fin r → ℕ) →₀ R)
    (hk : ∀ m n, P.parity (k m n) = k m n) : (eta hd hc ((intoSourced M G).space g)
      (((intoSourcedMap M G A).coupling δ).add (sourceCoupling G A P k hk))).val =
        (intoSourcedMap M G A).onIn.rTensor R (eta hd hc g δ).val := by
  let L := intoSourcedMap M G A
  obtain ⟨y, hy, hy'⟩ := L.coupling_letters δ
  have h1 : (L.bulk.space g).val ∈ smallSpan (sourced M G) P
      (Wall.wordsFrom {i | ∀ a, i ≠ .inr (.inr a)} (h+r)) := by
    refine Submodule.span_mono ?_ (L.bulk_letters g)
    exact fun _ ⟨w, hw, z⟩ => ⟨w, fun a _ => (hw a).choose_spec.trans_ne Sum.inl_ne_inr, z⟩
  refine (eta_add_isolated_finite hA hd hc h1 hy (fun j a c hj => ?_)
    (sourceFamily_presents G A hk) fun j a => ⟨_, rfl, fun a' h => Sum.inl_ne_inr
      (Sum.inr_injective h), fun i hi => ?_⟩).trans
        (FieldMap.eta_coupling (intoSourcedMap_preserves (M := M) G A) hA hA hd hc g δ)
  · obtain ⟨d | d, hd'⟩ := hy' j a
    · exact fun a' => Sum.inl_injective (hj.symm.trans hd') ▸ Sum.inl_ne_inr
    · exact absurd (hj.symm.trans hd') Sum.inl_ne_inr
  · rcases i with i | i | i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl (hi i)

end Source

/-! ### The variations of the fields -/

/-- A letter which is not a source and does not occur in `O_(m,I)` does not occur in the variation
of the source `f_(m,I)`. -/
theorem sourceVariation_absent {C : (n : ℕ) → (Fin n → ι) → Prop} {m : M} {I : Finset (Fin h)}
    (hO : O m I ∈ wordSpan G.odd C) {e : ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))}
    (h1 : ∀ n a, C n a → ∀ i, .inl (a i) ≠ e) (h2 : ∀ J, .inr (.inl (m, J)) ≠ e) :
    sourceVariation G O m I ∈ letterAlgebra (sourced M G).odd (h+r) {i | i ≠ e} :=
  wordSpan_adjoin (fun _ _ ha => ha) (sourceVariation_wordSpan hO h1 fun J _ => h2 J)

variable [Fintype M]

/-- **The variational derivative in the background `e_(m,I)`** is the variation of the source
`f_(m,I)`. -/
theorem euler_background (m : M) (I : Finset (Fin h)) :
    Operator.euler (sourced M G).odd (.inr (.inr (m, I))) (sourcedDensity G F O) =
      sourceVariation G O m I := by
  have h1 (a : M × Finset (Fin h)) : sourceVariation G O a.1 a.2 ∈
      letterAlgebra (sourced M G).odd (h+r) {i | i ≠ .inr (.inr (m, I))} :=
    sourceVariation_absent (mem_wordSpan _ _) (fun _ _ _ _ => Sum.inl_ne_inr)
      fun _ h => Sum.inl_ne_inr (Sum.inr_injective h)
  rw [sourcedDensity, map_add, euler_absent _ _ (wordSpan_adjoin (fun _ _ ha => ha)
    ((intoSourced M G).alg_wordSpan (fun _ _ _ _ => Sum.inl_ne_inr) (mem_wordSpan _ F))), zero_add,
    ← Fintype.sum_prod_type', map_sum, Fintype.sum_eq_single (m, I) fun a ha => ?_]
  · exact euler_front _ _ (h1 (m, I))
  · exact euler_absent _ _ (mul_mem (Algebra.subset_adjoin ⟨_, fun h => ha (Sum.inr_injective
      (Sum.inr_injective h)), _, rfl⟩) (h1 a))

/-- The variational derivative in a letter `φ^j` which does not occur in the operators
`O_(m,I)`. -/
theorem euler_sourced {C : (n : ℕ) → (Fin n → ι) → Prop} (hO : ∀ m I, O m I ∈ wordSpan G.odd C)
    {j : ι} (hj : ∀ n a, C n a → ∀ i, a i ≠ j) :
    Operator.euler (sourced M G).odd (.inl j) (sourcedDensity G F O) =
      (intoSourced M G).alg (Operator.euler G.odd j F) := by
  rw [sourcedDensity, map_add, ← Fintype.sum_prod_type', map_sum,
    Finset.sum_eq_zero fun a _ => ?_, add_zero]
  · exact (LetterMap.euler_alg (L := intoSourced M G) Sum.inl_injective j F).trans (one_smul _ _)
  · exact euler_absent _ _ (mul_mem (Algebra.subset_adjoin ⟨_, Sum.inr_ne_inl, _, rfl⟩)
      (sourceVariation_absent (hO a.1 a.2) (fun n a ha i h => hj n a ha i (Sum.inl_injective h))
        fun _ => Sum.inr_ne_inl))

variable [Fintype ι]

/-- **The variation of the source `f_(m,I)`** which is generated by the density with
backgrounds. -/
theorem fieldVariation_source (m : M) (I : Finset (Fin h)) :
    (sourced M G).fieldVariation (sourcedDensity G F O) (.inr (.inl (m, I))) =
      sourceVariation G O m I := by
  rw [fieldVariation, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun _ _ => zero_smul _ _, Finset.sum_eq_zero fun _ _ => zero_smul _ _,
    zero_add, zero_add, Fintype.sum_eq_single (m, I) fun a ha => ?_]
  · exact (congrArg (· • _) (ite_eq_left rfl)).trans ((one_smul _ _).trans (euler_background m I))
  · exact (congrArg (· • _) (ite_eq_right ha)).trans (zero_smul _ _)

/-- **The variation of a letter `φ^i` which is not of type `b`** is the one which is generated by
`F`, because `φ^i` is not paired with the letters of the operators `O_(m,I)`. -/
theorem fieldVariation_sourced (hs : ∀ m I, O m I ∈ wordSpan G.odd (SpectatorLetters G b)) {i : ι}
    (hi : ¬b i) : (sourced M G).fieldVariation (sourcedDensity G F O) (.inl i) =
      (intoSourced M G).alg (G.fieldVariation F i) := by
  rw [fieldVariation, Fintype.sum_sum_type, fieldVariation, map_sum]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  · rw [map_smul]
    change G.pair j i • _ = _
    by_cases hj : G.pair j i = 0
    · rw [hj, zero_smul, zero_smul]
    · rw [euler_sourced hs fun n a ha k hk => hi ((ha k).2 i (.inl (hk ▸ hj)))]
  · rcases j with j | j <;> exact zero_smul _ _

/-! ### The charge -/

section Charge

variable (hc : 0 < r+s) (hV : Homogeneous (sourced M G).odd (h+r+(t+s)) (sourcedDensity G F O))

/-- **The charge of the density with backgrounds on the source `∂^n f_(m,∅)`** is the class of
`∂^n O_(m,∅)`. The other terms are total derivatives along the defect. -/
theorem chargeClass_source (m : M) (n : Fin r → ℕ) : chargeClass (sourced M G) A hc hV
    ((theory (sourced M G).odd A r).localClass (sourceLetter G A m n)) =
      (intoSourcedMap M G A).onIn ((theory G.odd A r).localClass
        (restrictOp G A (iterD G.odd (Fin.append 0 n) (O m ∅)))) := by
  rw [chargeClass_class, sourceLetter, bulkCharge_jet, fieldVariation_source, sourceVariation,
    map_sub, map_sub, map_sub, ← LetterMap.alg_iterD]
  refine (congrArg₂ (· - ·) ?_ ?_).trans (sub_zero _)
  · rw [LetterMap.onIn_class, ← FieldMap.restrictOp_alg]
    rfl
  · rw [map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, map_smul, map_smul, iterD_derivative, iterD_step, restrictOp_derivative,
      localClass_derivative, smul_zero]

variable [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- **The charge of the density with backgrounds on the source**, multiplied by `x`, is
`∑_(m,n) [∂^n O_(m,∅)] ⊗ x k_(m,n)`. -/
theorem charge_sourceCoupling (x : R) (k : M → (Fin r → ℕ) →₀ R)
    (hk : ∀ m n, P.parity (k m n) = k m n) :
    TensorProduct.map (chargeClass (sourced M G) A hc hV) (LinearMap.mulLeft ℂ x)
      (sourceCoupling G A P k hk).val = (intoSourcedMap M G A).onIn.rTensor R
        (∑ m, ∑ n ∈ (k m).support, (theory G.odd A r).localClass
          (restrictOp G A (iterD G.odd (Fin.append 0 n) (O m ∅))) ⊗ₜ[ℂ] (x * k m n)) := by
  rw [sourceCoupling, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => congrArg (· ⊗ₜ[ℂ] _) (chargeClass_source hc hV m n)

variable (hF : Homogeneous G.odd (h+r+(t+s)) F)
  (hs : ∀ m I, O m I ∈ wordSpan G.odd (SpectatorLetters G b))

include hs

/-- On the operators of the defect without letters of type `b` the charge of the density with
backgrounds is the charge of `F`. -/
theorem bulkCharge_sourced {x : Alg (theory G.odd A r).odd h}
    (hx : x ∈ letterAlgebra (theory G.odd A r).odd h {c | ∀ d, c = .inl d → ¬b d.1}) :
    bulkCharge (sourced M G) A hc hV ((intoSourcedMap M G A).letters.alg x) =
      (intoSourcedMap M G A).letters.alg (bulkCharge G A hc hF x) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, hc', q, rfl⟩ := hx
    rw [LetterMap.alg_jet, intoSourcedMap_scale, one_smul]
    rcases c with c | c
    · refine (bulkCharge_jet _ _ _ _ _ _).trans ((congrArg (fun y => restrictOp _ _ (iterD _ _ y))
        (fieldVariation_sourced hs (hc' c rfl))).trans ?_)
      rw [← LetterMap.alg_iterD, bulkCharge_jet G A hc hF c q]
      exact (intoSourcedMap M G A).restrictOp_alg _
    · rw [bulkCharge_field G A hc hF c q, map_zero]
      exact bulkCharge_field _ _ _ _ _ _
  | algebraMap z => rw [AlgHom.commutes, bulkCharge_scalar, bulkCharge_scalar, map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, bulkCharge_mul, hx, hy, bulkCharge_mul, map_add, map_mul, map_mul,
      LetterMap.twist_alg]

/-- **The charge of the density with backgrounds on a coupling of the defect** without letters of
type `b` is the charge of `F`. -/
theorem charge_sourced {δ : Local G.odd A r ⊗[ℂ] R} {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ) (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) (x : R) :
    TensorProduct.map (chargeClass (sourced M G) A hc hV) (LinearMap.mulLeft ℂ x)
      ((intoSourcedMap M G A).onIn.rTensor R δ) = (intoSourcedMap M G A).onIn.rTensor R
        (TensorProduct.map (chargeClass G A hc hF) (LinearMap.mulLeft ℂ x) δ) := by
  let L := (intoSourcedMap M G A).onIn
  have h1 {n : ℕ} (a : Fin n → Label ι κ r) (q : Fin n → Fin h → ℕ)
      (ha : ∀ i c, a i = .inl c → ¬b c.1) : chargeClass (sourced M G) A hc hV
        (L ((theory G.odd A r).localClass (product _ a q))) =
          L (chargeClass G A hc hF ((theory G.odd A r).localClass (product _ a q))) := by
    rw [LetterMap.onIn_class, chargeClass_class, chargeClass_class, LetterMap.onIn_class,
      bulkCharge_sourced hc hV hF hs]
    exact wordSpan_adjoin (C := fun n a => ∀ i, a i ∈ {c | ∀ d, c = .inl d → ¬b d.1})
      (fun _ _ ha => ha) (Submodule.subset_span ⟨_, a, q, ha, rfl⟩)
  rw [← hy.monomials.value_eq, Family.value, PairingData.present, map_sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun l _ => congrArg (· ⊗ₜ[ℂ] (x * y.monomials.coeff l)) ?_
  have h2 := (theory G.odd A r).localClass_word (y.word l.1).pos (y.word l.1).label
    fun j c => l.2.val (j, c)
  exact (congrArg (fun X => chargeClass _ A hc hV (L X)) h2).trans ((h1 _ _ (hy' l.1)).trans
    (congrArg (fun X => L (chargeClass G A hc hF X)) h2.symm))

end Charge

/-! ### The vector field -/

namespace FiniteCoupling

variable [Ring R] [Algebra ℂ R] {P : Parameters R}

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (hF : Homogeneous G.odd (h+r+(t+s)) F) (hb : F ∈ wordSpan G.odd (AttachedLetters G b))
  (hO : ∀ m I, Homogeneous G.odd (h+t+1+I.card) (O m I))
  (hs : ∀ m I, O m I ∈ wordSpan G.odd (SpectatorLetters G b)) {x : R} (hx : x ∈ P.ideal)
  (hx' : P.parity x = x) {g : G.SpaceAt P (h+r+(t+s))}
  (hg : g.val ∈ smallSpan G P (Wall.wordsWithout b (h+r))) {δ : FiniteCoupling G A P}
  {y : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val)
  (hy' : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) (k : M → (Fin r → ℕ) →₀ R)
  (hk : ∀ m n, P.parity (k m n) = k m n)

include hG hA hb hs hg hy hy'

/-- **Backgrounds with their source on the defect** (statement D21). Let the words of `F` have the
property `AttachedLetters` and those of the operators `O_(m,I)` the property `SpectatorLetters`, for
a type `b` of fields of the bulk which do not occur in `g` and `δ`. Then the vector field on the
coupling of the defect for the bulk coupling `g + sourcedDensity G F O ⊗ x` and the coupling
`δ + ∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` of the defect is the image of

  `η_Y(g + F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_(m,∅)] ⊗ x k_(m,n)`

in the larger theory. Here `d` is the dimension of the bulk, `∂^n` are derivatives normal to the
defect, and `[ ]` is the class of the restriction to the defect. -/
theorem eta_sourced : (eta hd hc ((intoSourced M G).space g +
      (sourced M G).coupling P (sourcedDensity_homogeneous (dim_pos hc) hF hO) hx hx')
    (((intoSourcedMap M G A).coupling δ).add (sourceCoupling G A P k hk))).val =
      (intoSourcedMap M G A).onIn.rTensor R ((eta hd hc (g + G.coupling P hF hx hx') δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support, (theory G.odd A r).localClass
          (restrictOp G A (iterD G.odd (Fin.append 0 n) (O m ∅))) ⊗ₜ[ℂ] (x * k m n)) := by
  let L := intoSourcedMap M G A
  have hV := sourcedDensity_homogeneous (dim_pos hc) hF hO
  have e1 := eta_add_charge (sourced_compatible hG) hA hd hc hV (sourcedDensity_attached hb hs) hx
    hx' ((intoSourced M G).space_smallSpan (W' := Wall.wordsWithout (sourcedType b) (h+r))
      (fun w hw => hw) hg) (δ := (L.coupling δ).add (sourceCoupling G A P k hk))
        ((L.presents_family hy).add (sourceFamily_presents G A hk)) (Sum.forall.mpr
          ⟨fun j a c hj => ?_, fun j a c hj => Sum.inl_injective hj ▸ Bool.false_ne_true⟩)
  · -- the charge on the two parts of the coupling of the defect
    have e2 := (map_add (TensorProduct.map (chargeClass (sourced M G) A hc hV)
      (LinearMap.mulLeft ℂ x)) (L.coupling δ).val (sourceCoupling G A P k hk).val).trans
        (congrArg₂ _ (charge_sourced hc hV hF hs hy hy' x) (charge_sourceCoupling hc hV x k hk))
    refine (e1.trans (congrArg (_ + _ • ·) e2)).trans ?_
    rw [eta_sources hA hd hc g δ k hk, eta_add_charge hG hA hd hc hF hb hx hx' hg hy hy', ← map_add,
      ← map_smul, ← map_add, smul_add]
    exact congrArg _ (_root_.add_assoc _ _ _).symm
  · -- the letters of the image of `δ`
    change L.letters.label ((y.word j).label a) = _ at hj
    rcases h1 : (y.word j).label a with d | d <;> rw [h1] at hj
    · exact Sum.inl_injective hj ▸ hy' j a d h1
    · exact absurd hj Sum.inr_ne_inl

/-- **The equation of a defect with sources.** Under the hypotheses of `eta_sourced` the vector
field on the coupling of the defect vanishes in the larger theory if and only if

  `η_Y(g + F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_(m,∅)] ⊗ x k_(m,n) = 0`. -/
theorem eta_sourced_eq_zero_iff : eta hd hc ((intoSourced M G).space g +
      (sourced M G).coupling P (sourcedDensity_homogeneous (dim_pos hc) hF hO) hx hx')
    (((intoSourcedMap M G A).coupling δ).add (sourceCoupling G A P k hk)) = 0 ↔
      (eta hd hc (g + G.coupling P hF hx hx') δ).val + (-1 : ℂ) ^ (h+r+(t+s)) •
        ∑ m, ∑ n ∈ (k m).support, (theory G.odd A r).localClass
          (restrictOp G A (iterD G.odd (Fin.append 0 n) (O m ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  rw [Subtype.ext_iff, eta_sourced hG hA hd hc hF hb hO hs hx hx' hg hy hy' k hk]
  exact map_eq_zero_iff _ (Module.Flat.rTensor_preserves_injective_linearMap _
    intoSourcedMap_injective)

end FiniteCoupling

end Defect.Intrinsic

end HTProof.Pairing
end
