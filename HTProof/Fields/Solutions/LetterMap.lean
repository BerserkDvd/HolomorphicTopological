module

public import HTProof.Fields.LetterSubstitution
public import HTProof.Fields.Wall.StepEvaluation

/-!
# Maps of the letters

Layer F, for statement D21 of `SPEC.md`. A map of the letters replaces every letter `φ^i` by
a multiple `z i φ^(ρ i)` of a letter of the same parity (`LetterMap`). Examples are the inclusion of
the letters of a theory in those of a theory with more fields, the scaling of some of the letters,
and other names for the letters. The labels need not be a finite set.

* `LetterMap.alg` is the homomorphism of the algebras of local operators. It commutes with the
  derivatives and with the parity, and `LetterMap.onIn` is the map of the interactions.
* `LetterMap.word`, `LetterMap.weight`, `LetterMap.family`: the images of words with their factors.
  A word goes to a multiple of a word (`LetterMap.onIn_word`).
* `LetterMap.Preserves` says that the pairings are preserved, `z i z j ⟨φ^(ρ i), φ^(ρ j)⟩' =
  ⟨φ^i, φ^j⟩`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData
open scoped Classical

namespace LetterMap

variable {ν μ R : Type} {o : ν → Bool} {o' : μ → Bool} {H T : ℕ}

section Interactions

variable {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)

/-- The map of the interactions in terms of polynomials in the jets of given letters. -/
theorem onIn_realize {k : ℕ} (a : Fin k → ν) (W : JetClass k H) :
    L.onIn (F := F) (F' := F') (F.realizeClass a W) =
      (∏ j, L.scale (a j)) • F'.realizeClass (L.label ∘ a) W := by
  obtain ⟨W, rfl⟩ := ((totals (Fin k) H).restrictScalars ℂ).mkQ_surjective W
  change L.onIn (F.localClass ((F.fields.letters a).realize W)) =
    _ • F'.localClass ((F'.fields.letters (L.label ∘ a)).realize W)
  rw [onIn_class, ← map_smul]
  refine congrArg _ ?_
  induction W using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, smul_add]
  | monomial p z =>
    rw [Letters.realize_monomial, Letters.realize_monomial, map_smul, smul_comm]
    refine congrArg (z • ·) ?_
    rw [Letters.word, Letters.word, map_orderedProduct]
    clear z
    induction k with
    | zero => rw [Fin.prod_univ_zero, one_smul]; rfl
    | succ k ih =>
      have h1 := ih (a ∘ Fin.succ) (p.comapDomain (Prod.map Fin.succ id)
        ((Fin.succ_injective k).prodMap Function.injective_id).injOn)
      rw [orderedProduct, orderedProduct, Fin.prod_univ_succ, mul_smul, ← mul_smul_comm]
      refine (congrArg₂ (· * ·) (L.alg_jet (a 0) _) h1).trans ?_
      rw [smul_mul_assoc]
      rfl

end Interactions

/-! ### Words -/

section Words

variable (L : LetterMap o o') [Ring R] [Algebra ℂ R]

/-- The word with the new letters. -/
def word (x : JetWord ν H) : JetWord μ H := ⟨x.len, x.pos, L.label ∘ x.label, x.jet⟩

/-- The factor of a word: the product of the factors of its letters. -/
def weight (x : JetWord ν H) : ℂ := ∏ j, L.scale (x.label j)

/-- **The image of a family of words**, with the factors in the coefficients. -/
def family (y : Family ν H R) : Family μ H R where
  Index := y.Index
  finite := y.finite
  word := L.word ∘ y.word
  parity := y.parity
  coeff k := L.weight (y.word k) • y.coeff k

theorem word_degree (x : JetWord ν H) : JetWord.degree o' (L.word x) = JetWord.degree o x := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  change o' (L.label (x.label i)) = true ↔ _
  rw [L.odd_eq]

variable {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)
  {P : Parameters R} {d : ℕ}

/-- **The image of a word** is a multiple of the word with the new letters. -/
theorem onIn_word (x : JetWord ν H) : L.onIn (F := F) (F' := F') (F.wordClass x) =
    L.weight x • F'.wordClass (L.word x) := L.onIn_realize _ _

/-- The image of a family of words presents the image of the interaction. -/
theorem family_value (y : Family ν H R) :
    (L.family y).value F' = (L.onIn (F := F) (F' := F')).rTensor R (y.value F) := by
  rw [Family.value, Family.value, PairingData.present, PairingData.present, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.rTensor_tmul]
  refine Eq.trans ?_ (congrArg (· ⊗ₜ[ℂ] y.coeff k) (L.onIn_word (y.word k)).symm)
  exact (tmul_smul _ _ _).trans (smul_tmul' _ _ _)

theorem family_homogeneous {y : Family ν H R} (hy : y.Homogeneous F P d) :
    (L.family y).Homogeneous F' P d := fun k => by
  refine ⟨(congrArg (fun n => (-1 : ℂ) ^ (n + y.parity k)) (L.word_degree _)).trans (hy k).1, ?_⟩
  change P.parity (L.weight (y.word k) • y.coeff k) =
    (-1 : ℂ) ^ y.parity k • L.weight (y.word k) • y.coeff k
  rw [map_smul, (hy k).2, smul_comm]

theorem family_small {y : Family ν H R} (hy : y.Small P) : (L.family y).Small P :=
  fun k => (P.ideal.restrictScalars ℂ).smul_mem _ (hy k)

/-- **The map of the couplings.** -/
def space (g : F.SpaceAt P d) : F'.SpaceAt P d :=
  ⟨(L.onIn (F := F) (F' := F')).rTensor R g.val, map_couplings L.onIn_reflect g.prop⟩

/-- The map which does not change the letters does not change the couplings. -/
theorem refl_space (g : F.SpaceAt P d) : (refl F.odd).space g = g := by
  refine Subtype.ext ?_
  change ((refl F.odd).onIn (F := F) (F' := F)).rTensor R g.val = g.val
  rw [show (refl F.odd).onIn (F := F) (F' := F) = LinearMap.id from LinearMap.ext refl_onIn,
    LinearMap.rTensor_id, LinearMap.id_apply]

end Words

end LetterMap

end HTProof.Pairing
end
