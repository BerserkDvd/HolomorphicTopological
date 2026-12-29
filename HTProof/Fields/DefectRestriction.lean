module

public import HTProof.Analysis.NormalJets
public import HTProof.Fields.Faithfulness

/-!
# Interactions on a linear defect without fields of its own

Layer F, for statement F3 of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`.
The defect is the plane `ℂ^h × ℝ^t`, on which the last `r` complex and the last `s` real coordinates
are zero. It has no fields of its own here. Its letters are the pairs `(i, p)` of a bulk field `φ_i`
and a multi-index `p` of the `r` complex normal directions. The letter `(i, p)` stands for the
restriction of the normal derivative `∂^p φ_i` to the defect.

* `Local` is the space of the interactions on the defect: the polynomials in these letters and their
  derivatives along the defect, modulo constants and total derivatives along the defect. `Coupling`
  is the space of the couplings on the defect.
* `restrict` restricts a test field of the bulk to a test field for the letters of the defect, and
  `integral` is the integral of an interaction on the defect on this restriction.
* An interaction on the defect is zero if and only if its integrals are zero on all test fields of
  the bulk (`integral_eq_zero_iff`, and `kernel` for local operators). In the proof the test fields
  for the letters of the defect which detect an interaction are written as restrictions of test
  fields of the bulk (`restrict_probe`).
* So a coupling on the defect is determined by its integrals on the test fields of the bulk
  (`interaction_eq_iff`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect

open Operator TensorProduct
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] {h t r s : ℕ}

/-- The splitting of the coordinates of the bulk `ℂ^(h+r) × ℝ^(t+s)` into the coordinates of the
defect `ℂ^h × ℝ^t`, the complex normal coordinates in `ℂ^r` and the real normal coordinates in
`ℝ^s`. -/
def split (h t r s : ℕ) :
    Space (h+r) (t+s) ≃L[ℝ] Normal.Ambient (Space h t) r (Fin s → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := ((Fin.appendEquiv h r).symm.prodCongr (Fin.appendEquiv t s).symm).trans
        (Equiv.prodProdProdComm _ _ _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The directions of the differentials `dx̄` and `dx` along the defect, as directions of the
bulk. -/
def tangent (h t r s : ℕ) : Directions h t ↪ Directions (h+r) (t+s) :=
  (Fin.castAddEmb r).sumMap (Fin.castAddEmb s)

/-- The set of the directions along the defect with a given image in the directions of the bulk: a
left inverse of `Finset.map (tangent h t r s)`. For a set which contains a normal direction the
value is arbitrary. -/
def pull (h t r s : ℕ) := Function.invFun (Finset.map (tangent h t r s))

/-- A set of directions along the defect is recovered from its image in the directions of the
bulk. -/
theorem pull_map (A : Finset (Directions h t)) :
    pull h t r s (A.map (tangent h t r s)) = A :=
  Function.leftInverse_invFun (Finset.map_injective _) A

/-- The letters `(i, p)` on a defect without fields of its own, with the parity of the bulk field
`φ_i`. They are data for the defect `ℂ^h × ℝ^t` with pairing zero: no propagator of the defect joins
two of them. In the graphs these letters are paired as the bulk fields, with the propagator of the
bulk. -/
def labels (odd : ι → Bool) (h t r : ℕ) : PairingData (Jet ι r) h t where
  odd i := odd i.1
  pair _ _ := 0
  parity _ _ he := (he rfl).elim

variable (odd : ι → Bool)

/-- **The interactions on a defect without fields of its own**: the polynomials in the letters on
the defect modulo total derivatives along the defect and constants. The local operators, where
nothing is divided out, are the elements of `Alg (fun i : Jet ι r => odd i.1) h`. -/
abbrev Local (h r : ℕ) := In (fun i : Jet ι r => odd i.1) h

/-- The couplings on a defect without fields of its own: the interactions on the defect with
coefficients in the ideal of the parameters, of total parity `h+t`, the dimension of the defect. -/
abbrev Coupling {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (h t r : ℕ) :=
  (labels odd h t r).SpaceAt P (h+t)

/-- The restriction of a test field of the bulk to the defect. The component of the letter `(i, p)`
is the normal derivative `∂^p` of the component of `φ_i`, restricted to the defect. A component of
`φ_i` with a differential in a normal direction restricts to zero. -/
def restrict (h t r s : ℕ) (φ : TestField odd (h+r) (t+s) σ J) :
    TestField (labels odd h t r).odd h t σ J where
  fn b j := if φ.forms b.1 j ∈ Set.range (Finset.map (tangent h t r s)) then
    Normal.trace b.2 (φ.fn b.1 j ∘ (split h t r s).symm) else 0
  smooth b j := by
    split
    · exact Normal.trace_smooth ((φ.smooth _ _).comp (split h t r s).symm.contDiff) _
    · exact contDiff_const
  compact b j := by
    split
    · exact Normal.trace_compact ((φ.compact _ _).comp_isClosedEmbedding
        (split h t r s).symm.toHomeomorph.isClosedEmbedding) _
    · exact HasCompactSupport.zero
  forms b j := pull h t r s (φ.forms b.1 j)
  params b j := φ.params b.1 j
  parity b j hn := by
    split at hn
    · rename_i ha
      have hf : φ.fn b.1 j ≠ 0 := by
        intro he
        rw [he] at hn
        exact hn (Normal.trace_zero _)
      obtain ⟨A,hA⟩ := ha
      have hp := φ.parity _ _ hf
      rw [← hA,Finset.card_map] at hp
      rw [← hA,pull_map]
      exact hp
    · exact (hn rfl).elim

variable [Fintype σ] [Fintype J]

/-- The integral over the defect of an interaction on the defect, for the restriction of the test
field `φ` of the bulk. Its values are in the Grassmann algebra of the odd parameters of `φ`. -/
def integral (h t r s : ℕ) (φ : TestField odd (h+r) (t+s) σ J) :
    Local odd h r →ₗ[ℂ] Grassmann σ :=
  (labels odd h t r).integratedClass (restrict odd h t r s φ)

/-- The integral of the class of a word is the integral of the word on the restricted test field. -/
theorem integral_word (φ : TestField odd (h+r) (t+s) σ J) (x : JetWord (Jet ι r) h) :
    integral odd h t r s φ ((labels odd h t r).wordClass x) =
      (restrict odd h t r s φ).integrateWord x :=
  PairingData.integratedClass_word _ _ _

variable {k : ℕ} (a : Fin (k+1) → Jet ι r) (p : Fin (k+1) × Fin h → ℂ)

/-- A test field of the bulk whose restriction to the defect is the test field `Probe.field` for the
letters `a 0, …, a k` of the defect and the momenta `p` (`restrict_probe`). It is a sum of one
component for each letter `a j`. This component has its own Grassmann parameters, and its normal
derivatives on the defect are zero, except the one in the letter `a j`. -/
def bulkProbe (t s : ℕ) :
    TestField odd (h+r) (t+s) (Probe.Tags (k+1)) (Fin (k+1)) where
  fn i j := if i = (a j).1 then
    Normal.extend (a j).2 (testMode 0 p t j) ∘ split h t r s else 0
  smooth i j := by
    split
    · exact (Normal.extend_smooth _ (mode_smooth _ _ _)).comp (split h t r s).contDiff
    · exact contDiff_const
  compact i j := by
    split
    · exact (Normal.extend_compact _ (mode_compact _ _ _)).comp_isClosedEmbedding
        (split h t r s).toHomeomorph.isClosedEmbedding
    · exact HasCompactSupport.zero
  forms _ j := (Probe.forms h t j).map (tangent h t r s)
  params _ := Probe.tags (labels odd h t r).odd a h t
  parity i j hn := by
    split at hn
    · rename_i he
      rw [he,Finset.card_map]
      exact Probe.tags_parity (labels odd h t r).odd a j
    · exact (hn rfl).elim

/-- The restriction of `bulkProbe` to the defect is `Probe.field` for the letters of the defect. -/
theorem restrict_probe (t s : ℕ) :
    restrict odd h t r s (bulkProbe odd a p t s) =
      Probe.field (labels odd h t r).odd a t p := by
  have hfn : (restrict odd h t r s (bulkProbe odd a p t s)).fn =
      (Probe.field (labels odd h t r).odd a t p).fn := by
    funext b j
    simp only [restrict,bulkProbe,Probe.field,Set.mem_range_self,↓reduceIte]
    have hi : (⇑(split h t r s) ∘ ⇑(split h t r s).symm) = id := by
      funext x
      exact (split h t r s).apply_symm_apply _
    by_cases he : b.1 = (a j).1
    · rw [ite_eq_left he,Function.comp_assoc,hi,Function.comp_id,
        Normal.trace_extend _ _ (mode_smooth _ _ _)]
      simp [Prod.ext_iff,he,eq_comm]
    · rw [ite_eq_right he,show (0 : Space (h+r) (t+s) → ℂ) ∘ (split h t r s).symm = 0
        from rfl,Normal.trace_zero,ite_eq_right (fun h => he (congrArg Prod.fst h))]
  have hforms : (restrict odd h t r s (bulkProbe odd a p t s)).forms =
      (Probe.field (labels odd h t r).odd a t p).forms := by
    funext b j
    exact pull_map _
  exact TestField.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨hfn,hforms,rfl⟩

include odd in
/-- An interaction on the defect is zero if its integral is zero for all test fields of the bulk. -/
theorem faithful (t s : ℕ) (x : Local odd h r)
    (hx : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField odd (h+r) (t+s) σ J), integral odd h t r s φ x = 0) : x = 0 := by
  refine (labels odd h t r).eq_zero_of_samples x fun i p _ => ?_
  have he := hx (bulkProbe odd i.2 p t s)
  rw [integral,restrict_probe] at he
  unfold Probe.sample
  dsimp only
  erw [LinearMap.smul_apply,LinearMap.comp_apply,he,map_zero,smul_zero]

/-- **Test fields of the bulk detect the interactions on the defect**, also with coefficients in a
vector space `V`: an element of `Local ⊗ V` is zero if and only if its integrals are zero for all
test fields of the bulk. -/
theorem integral_eq_zero_iff (t s : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : Local odd h r ⊗[ℂ] V) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField odd (h+r) (t+s) σ J), (integral odd h t r s φ).rTensor V x = 0) ↔
      x = 0 := by
  constructor
  · intro hx
    refine parameterCoeff_ext fun q => faithful odd t s _ ?_
    intro σ J _ _ _ φ
    rw [parameterCoeff_map,hx φ,map_zero]
  · rintro rfl σ J _ _ _ φ
    exact map_zero _

/-- A local operator on the defect without constant term is a sum of total derivatives along the
defect if and only if its integral is zero for all test fields of the bulk. -/
theorem kernel (t s : ℕ) (x : Op (fun i : Jet ι r => odd i.1) h) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField odd (h+r) (t+s) σ J),
      integral odd h t r s φ ((totalsOp _ _).mkQ x) = 0) ↔
    x ∈ totalsOp (fun i : Jet ι r => odd i.1) h := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hx => faithful odd t s _ hx,?_⟩
  intro hx σ J _ _ _ φ
  change (totalsOp _ _).mkQ x = 0 at hx
  rw [hx,map_zero]

section Perturbation

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- The integral over the defect of a coupling `g` on the defect, for the restriction of the test
field `φ` of the bulk. -/
def interaction (h t r s : ℕ) (g : Coupling odd P h t r)
    (φ : TestField odd (h+r) (t+s) σ J) : Grassmann σ ⊗[ℂ] R :=
  (integral odd h t r s φ).rTensor R g.val

/-- The integral of a coupling which is given by the words `x i` with the coefficients `c i` is the
sum of the integrals of these words with these coefficients. -/
theorem interaction_present (g : Coupling odd P h t r)
    (φ : TestField odd (h+r) (t+s) σ J) {β : Type} [Fintype β]
    (x : β → JetWord (Jet ι r) h) (c : β → R)
    (he : (labels odd h t r).present x c = g.val) :
    interaction odd P h t r s g φ =
      ∑ i, (restrict odd h t r s φ).integrateWord (x i) ⊗ₜ[ℂ] c i := by
  rw [interaction,← he]
  exact (labels odd h t r).interaction_present _ x c

/-- **A coupling on the defect is determined by its integrals** on all test fields of the bulk. -/
theorem interaction_eq_iff (s : ℕ) (g g' : Coupling odd P h t r) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField odd (h+r) (t+s) σ J),
      interaction odd P h t r s g φ = interaction odd P h t r s g' φ) ↔ g = g' := by
  constructor
  · intro he
    refine Subtype.ext (sub_eq_zero.mp ((integral_eq_zero_iff odd t s (g.val - g'.val)).mp ?_))
    intro σ J _ _ _ φ
    erw [map_sub]
    exact sub_eq_zero.mpr (he φ)
  · rintro rfl σ J _ _ _ φ
    rfl

end Perturbation

end HTProof.Pairing.Defect
end
