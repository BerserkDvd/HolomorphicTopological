module

public import HTProof.Fields.ClassicalBracket
public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.QuantumJetChain
public import HTProof.Fields.WordFamily

/-!
# Couplings on a defect which need not be small

Layer F, for statement D12 of `SPEC.md`. A coupling is small if its coefficients are in the
nilpotent ideal of the parameters. In statement D8 both couplings are small. Here the coupling of
the bulk is small, and the coupling on the defect can be finite, that is, not infinitesimal
(`FiniteCoupling`): only its terms with a letter of the fields on the defect must have small
coefficients. The coefficients of its terms with only letters of the bulk fields are arbitrary, for
example complex numbers (`presents_words`, `FiniteCoupling.ofOperator`).

A coupling is presented by a finite family of words with coefficients (`Presents`). As in `SPEC.md`,
the couplings are the elements of the total parity `h+t` which are the sum of an element with
coefficients in the ideal and of an element without letters of the fields on the defect
(`exists_presents_iff`).

The words of two couplings together present the sum. The words of `δ` and of `w` present the
coupling `δ + θ w` over the parameters with a new odd parameter `θ`: the coefficients of the words
of `θ w` contain `θ`, so they are in the ideal (`FiniteCoupling.shift`). A morphism of parameter
algebras maps couplings to couplings (`FiniteCoupling.transport`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator Operator.JetWord TensorProduct Koszul OddExtension
open Quantum (Change inclusion)
open scoped Classical

variable {ι κ R V : Type} {h t r s : ℕ} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]

/-- **Which coefficients have to be small.** Each word of the family has a coefficient in the ideal
of the parameters, or it contains only letters of the bulk fields. -/
def SmallOnDefect (P : Parameters R) (y : Family (Label ι κ r) h R) : Prop :=
  ∀ i, y.coeff i ∈ P.ideal ∨ ∀ j, ((y.word i).label j).isLeft

/-- The family `y` presents the coupling `δ` on the defect, which need not be small. -/
structure Presents (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (P : Parameters R)
    (y : Family (Label ι κ r) h R) (δ : Local G.odd A r ⊗[ℂ] R) : Prop where
  homogeneous : y.Homogeneous (theory G.odd A r) P (h+t)
  small : SmallOnDefect P y
  value_eq : y.value (theory G.odd A r) = δ

section Presents

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {F : PairingData (Label ι κ r) h t} {P : Parameters R} {Q : Parameters V}
  {y y' : Family (Label ι κ r) h R} {δ δ' : Local G.odd A r ⊗[ℂ] R}

theorem SmallOnDefect.map (hy : SmallOnDefect P y) (u : Change P Q) :
    SmallOnDefect Q (y.map u.alg) :=
  fun i => (hy i).imp_left (u.ideal _)

theorem SmallOnDefect.shift (hy : SmallOnDefect P y) (z : Family (Label ι κ r) h R) :
    SmallOnDefect P.extend (.shift F P y z) := by
  refine Sum.forall.mpr ⟨fun i => (hy i).imp_left fun hi => ?_, fun j => .inl
    (F.extendCoeff_marked P y.coeff z.word z.coeff j)⟩
  change body P.parity (base P.parity (y.coeff i)) ∈ P.ideal
  rwa [body_base]

namespace Presents

/-- **A presentation of a small coupling** presents it as a coupling which need not be small. -/
theorem ofPresentation {δ : Coupling G.odd A P r}
    (Y : Defect.Presentation (theory G.odd A r) P (h+t) δ) :
    Presents G A P (.ofPresentation Y) δ.val :=
  ⟨Family.homogeneous_presentation Y, fun i => .inl (Y.mem i), Y.presents⟩

/-- **The words of two couplings together present the sum.** -/
theorem add (hy : Presents G A P y δ) (hy' : Presents G A P y' δ') :
    Presents G A P (y.add y') (δ + δ') :=
  ⟨hy.homogeneous.add hy'.homogeneous, Sum.forall.mpr ⟨hy.small, hy'.small⟩,
    (y.value_add y').trans (congrArg₂ _ hy.value_eq hy'.value_eq)⟩

/-- The words of `δ` with multiples of the coefficients present the multiple of `δ`. -/
theorem smul (hy : Presents G A P y δ) (z : ℂ) :
    Presents G A P (y.map (z • LinearMap.id : R →ₗ[ℂ] R)) (z • δ) :=
  ⟨fun i => ⟨(hy.homogeneous i).1, by
      change P.parity (z • y.coeff i) = (-1 : ℂ)^y.parity i • z • y.coeff i
      rw [map_smul, (hy.homogeneous i).2, smul_comm]⟩,
    fun i => (hy.small i).imp_left ((P.ideal.restrictScalars ℂ).smul_mem z),
    (y.value_map _).trans (by rw [hy.value_eq, LinearMap.lTensor_smul, LinearMap.lTensor_id]; rfl)⟩

/-- A morphism of the parameters maps the presentations of `δ` to presentations of its image. -/
theorem map (hy : Presents G A P y δ) (u : Change P Q) :
    Presents G A Q (y.map u.alg) (u.alg.toLinearMap.lTensor _ δ) :=
  ⟨hy.homogeneous.map u, hy.small.map u,
    (y.value_map u.alg.toLinearMap).trans (congrArg _ hy.value_eq)⟩

/-- **The words of `δ` and `w` present the coupling `δ + θ w`.** -/
theorem shift (hy : Presents G A P y δ) {w : (theory G.odd A r).SpaceAt P (h+t+1)}
    (W : Defect.Presentation (theory G.odd A r) P (h+t+1) w) :
    Presents G A P.extend (.shift (theory G.odd A r) P y (.ofPresentation W))
      ((base P.parity).toLinearMap.lTensor _ δ + (theory G.odd A r).moveTheta P w.val) :=
  ⟨hy.homogeneous.shift (Family.homogeneous_presentation W), hy.small.shift _,
    (y.value_shift _).trans (congrArg₂ (fun a b => (base P.parity).toLinearMap.lTensor _ a +
      (theory G.odd A r).moveTheta P b) hy.value_eq W.presents)⟩

/-- If all coefficients are in the ideal, the coupling is small. -/
theorem mem (hy : Presents G A P y δ) (hs : y.Small P) :
    δ ∈ couplings P.parity (theory G.odd A r).odd h P.ideal (h+t) :=
  hy.value_eq ▸ Family.value_mem hy.homogeneous hs

end Presents
end Presents

section Characterization

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

variable (G A) in
/-- The classes of the operators on the defect without letters of the fields on the defect. -/
def bulkClasses : Submodule ℂ (Local G.odd A r) :=
  Submodule.span ℂ {x | ∃ w : JetWord (Label ι κ r) h, (∀ j, (w.label j).isLeft) ∧
    (theory G.odd A r).wordClass w = x}

/-- **The couplings of statement D12.** An element of `In_Y ⊗ R` is presented by a family of words
if and only if it has the total parity `h+t` and is the sum of an element with coefficients in the
ideal and of an element without letters of the fields on the defect. -/
theorem exists_presents_iff {δ : Local G.odd A r ⊗[ℂ] R} : (∃ y, Presents G A P y δ) ↔
    δ ∈ couplings P.parity (theory G.odd A r).odd h ⊤ (h+t) ∧
      δ ∈ LinearMap.range ((P.ideal.restrictScalars ℂ).subtype.lTensor (Local G.odd A r)) ⊔
        LinearMap.range ((bulkClasses G A).subtype.rTensor R) := by
  let F := theory G.odd A r
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨hy.value_eq ▸ F.presented_mem P.parity ⊤ (h+t) ⟨y.Index, y.finite, y.word, y.parity,
      y.coeff, fun i => (hy.homogeneous i).1, fun _ => trivial, fun i => (hy.homogeneous i).2, rfl⟩,
      hy.value_eq ▸ Submodule.sum_mem _ fun i _ => ?_⟩
    rcases hy.small i with hi | hi
    · exact Submodule.mem_sup_left ⟨F.wordClass (y.word i) ⊗ₜ ⟨y.coeff i, hi⟩, rfl⟩
    · exact Submodule.mem_sup_right
        ⟨⟨F.wordClass (y.word i), Submodule.subset_span ⟨_, hi, rfl⟩⟩ ⊗ₜ y.coeff i, rfl⟩
  rintro ⟨h1, h2⟩
  -- twice the projection to the total parity `h+t`, and the elements whose projection is presented
  let π := F.paritySum P.parity (h+t)
  let S : Submodule ℂ (Local G.odd A r ⊗[ℂ] R) :=
    { carrier := {x | ∃ y, Presents G A P y (π x)}
      add_mem' := fun ⟨_, hx⟩ ⟨_, hz⟩ => ⟨_, (map_add π _ _).symm ▸ hx.add hz⟩
      zero_mem' := by
        change ∃ y, Presents G A P y (π 0)
        rw [map_zero]
        exact ⟨_, .ofPresentation (Presentation.zero F P)⟩
      smul_mem' := fun z _ ⟨_, hx⟩ => ⟨_, (map_smul π z _).symm ▸ hx.smul z⟩ }
  have hw (c : R) (w : JetWord (Label ι κ r) h) (hc : c ∈ P.ideal ∨ ∀ j, (w.label j).isLeft) :
      F.wordClass w ⊗ₜ[ℂ] c ∈ S := by
    let k := h+t+degree F.odd w
    refine ⟨⟨Unit, inferInstance, fun _ => w, fun _ => k, fun _ => c + (-1 : ℂ)^k • P.parity c⟩,
      fun _ => ⟨?_, ?_⟩, fun _ => hc.imp_left fun hc => add_mem hc
        ((P.ideal.restrictScalars ℂ).smul_mem _ (P.stable c hc)), ?_⟩
    · change (-1 : ℂ)^(degree F.odd w + (h+t+degree F.odd w)) = _
      rw [add_left_comm, pow_add, pow_add _ (degree F.odd w), negOne_sq, mul_one]
    · rw [map_add, map_smul, P.invol c, smul_add, smul_smul, negOne_sq, one_smul, add_comm]
    · refine Eq.trans ?_ (F.paritySum_tmul P.parity (h+t) w c).symm
      simp only [Family.value, PairingData.present, Finset.univ_unique, Finset.sum_singleton]
      rfl
  have hS : LinearMap.range ((P.ideal.restrictScalars ℂ).subtype.lTensor (Local G.odd A r)) ⊔
      LinearMap.range ((bulkClasses G A).subtype.rTensor R) ≤ S := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨a, rfl⟩ <;> induction a using TensorProduct.inductionOn with
      | tmul x c => ?_
      | add x z hx hz =>
        rw [map_add]
        exact add_mem hx hz
    · exact F.wordClass_induction (· ∈ S.comap ((TensorProduct.mk ℂ _ R).flip c.val)) (zero_mem _)
        (fun w => hw _ w (.inl c.prop)) (fun _ _ => add_mem) (fun z _ => Submodule.smul_mem _ z) x
    · have h3 : bulkClasses G A ≤ S.comap ((TensorProduct.mk ℂ _ R).flip c) :=
        Submodule.span_le.mpr fun _ ⟨w, h3, h4⟩ => h4 ▸ hw c w (.inr h3)
      exact h3 x.prop
  obtain ⟨y, hy⟩ := hS h2
  rw [F.paritySum_coupling P.parity ⊤ (h+t) h1] at hy
  exact ⟨_, inv_smul_smul₀ (two_ne_zero' ℂ) δ ▸ hy.smul 2⁻¹⟩

end Characterization

section Coupling

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (P : Parameters R)

/-- **The couplings on the defect.** They have the total parity `p = h+t`, and they are sums of
words with coefficients in which every word with a letter of the fields on the defect has a
coefficient in the ideal of the parameters. The coefficients of the words with only letters of the
bulk fields are arbitrary. See `exists_presents_iff` for the definition in `SPEC.md`. -/
def FiniteCoupling : Type := {δ : Local G.odd A r ⊗[ℂ] R // ∃ y, Presents G A P y δ}

variable {G A P} {Q : Parameters V}

namespace FiniteCoupling

/-- A coupling with coefficients in the ideal. -/
def ofSmall (δ : Coupling G.odd A P r) : FiniteCoupling G A P :=
  ⟨δ.val, let ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ; ⟨_, .ofPresentation Y⟩⟩

/-- The sum of two couplings. -/
def add (δ δ' : FiniteCoupling G A P) : FiniteCoupling G A P :=
  ⟨δ.val + δ'.val, let ⟨_, h1⟩ := δ.prop; let ⟨_, h2⟩ := δ'.prop; ⟨_, h1.add h2⟩⟩

theorem add_assoc (δ δ' δ'' : FiniteCoupling G A P) :
    (δ.add δ').add δ'' = δ.add (δ'.add δ'') := Subtype.ext (_root_.add_assoc _ _ _)

/-- **The image of a coupling** under a morphism of parameter algebras. -/
def transport (δ : FiniteCoupling G A P) (f : Change P Q) : FiniteCoupling G A Q :=
  ⟨f.alg.toLinearMap.lTensor _ δ.val, let ⟨_, h1⟩ := δ.prop; ⟨_, h1.map f⟩⟩

/-- **The coupling `δ + θ w`** over the parameters with a new odd parameter `θ`. -/
def shift (δ : FiniteCoupling G A P) (w : (theory G.odd A r).SpaceAt P (h+t+1)) :
    FiniteCoupling G A P.extend :=
  ⟨(base P.parity).toLinearMap.lTensor _ δ.val + (theory G.odd A r).moveTheta P w.val,
    let ⟨_, h1⟩ := δ.prop
    let ⟨W⟩ := presentation_exists (theory G.odd A r) P _ w
    ⟨_, h1.shift W⟩⟩

/-- For a small coupling `δ` the coupling `δ + θ w` is small. -/
theorem shift_ofSmall (δ : Coupling G.odd A P r) (w : (theory G.odd A r).SpaceAt P (h+t+1)) :
    (ofSmall δ).shift w = ofSmall ((theory G.odd A r).shiftCoupling P δ w) := rfl

/-- The coupling `δ + θ 0` is the image of `δ` under the inclusion of the parameters. -/
theorem shift_zero (δ : FiniteCoupling G A P) : δ.shift 0 = δ.transport (inclusion P) :=
  Subtype.ext (add_eq_left.mpr (map_zero _))

end FiniteCoupling
end Coupling

section Operators

variable {β : Type} [Fintype β] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {P : Parameters R} {a : R}

/-- **Words with complex coefficients.** Let the words `w i` have the parity `h+t` and contain only
letters of the bulk fields. Their sum with complex coefficients `c i`, times an even parameter `a`
which need not be small, is a coupling on the defect. -/
theorem presents_words (w : β → JetWord (Label ι κ r) h) (c : β → ℂ)
    (h1 : ∀ i, (-1 : ℂ)^degree (theory G.odd A r).odd (w i) = (-1 : ℂ)^(h+t))
    (h2 : ∀ i j, ((w i).label j).isLeft) (ha : P.parity a = a) :
    Presents G A P ⟨β, inferInstance, w, fun _ => 0, fun i => c i • a⟩
      ((∑ i, c i • (theory G.odd A r).wordClass (w i)) ⊗ₜ[ℂ] a) :=
  ⟨fun i => ⟨h1 i, by rw [map_smul, ha, pow_zero, one_smul]⟩, fun i => .inr (h2 i), by
    rw [sum_tmul]
    exact Finset.sum_congr rfl fun i _ => (smul_tmul _ _ _).symm⟩

variable (G A) in
/-- The operators on the defect which contain only letters of the bulk fields: the polynomials in
the jets of the restrictions of the bulk fields and of their normal derivatives. -/
abbrev bulkOperators : Subalgebra ℂ (Alg (theory G.odd A r).odd h) :=
  Algebra.adjoin ℂ {x | ∃ i ∈ Set.range Sum.inl, ∃ p, jet (theory G.odd A r).odd i p = x}

/-- **The coupling of an operator with complex coefficients.** Let `E` be an operator on the defect
of the parity `h+t` which contains only letters of the bulk fields. Its coupling is `E ⊗ a` with an
even parameter `a`, which need not be small, for example `a = 1`. -/
def FiniteCoupling.ofOperator {E : Alg (theory G.odd A r).odd h}
    (h1 : Operator.Homogeneous (theory G.odd A r).odd (h+t) E) (h2 : E ∈ bulkOperators G A)
    (ha : P.parity a = a) : FiniteCoupling G A P :=
  ⟨(theory G.odd A r).localClass E ⊗ₜ[ℂ] a, by
    obtain ⟨w, rfl⟩ := exists_words _ (adjoin_wordSpan _ _ h2) h1
    have h3 := presents_words (P := P) (A := A) w.input (fun i => w.coeff i.val)
      ((theory G.odd A r).degree_input w)
      (fun i j => Sum.isLeft_iff.mpr ((w.good i.val j).imp fun _ h => h.symm)) ha
    exact ⟨_, h3.homogeneous, h3.small, (theory G.odd A r).present_input w a⟩⟩

end Operators

end HTProof.Pairing.Defect.Intrinsic
end
