module

public import HTProof.Uniform.Couplings

/-!
# Maps of the fields and the values

Layer F, for statements M2, M5 and M6 of `SPEC.md`, section 8. Let every field `φ_i` be replaced by a field `φ_(f i)`
of another set of fields, with the same parity and the same types of indices. The derivatives of a letter do not change.

* `mapFields f`: the map of the words. It commutes with total derivatives (`mapFields_derivative`), so there is a map of
  the interactions in words (`mapInteraction`).
* `mapInteraction_mem`: uniform couplings are mapped to uniform couplings.
* `value_mapInteraction`: if a map of the local operators maps the entries of the matrices to the entries of the new
  matrices, it maps the values to the values. The case `f = id` is a change of the names of the entries (`value_map`).
* `value_ext`: linear maps of the interactions with coefficients are equal if they agree on products of words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (sizes)
open scoped Classical

/-! ## Products of words -/

section Ext

variable {ι A R M : Type} {odd : ι → Bool} {H : ℕ} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M]

/-- Two linear maps of the interactions in words with coefficients are equal, if they agree on all products of words
with all coefficients. -/
theorem value_ext {f g : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] M} (h : ∀ (L : List (List (Jet ι H))) (c : Coeff A R),
    f (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) = g (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c)) : f = g := by
  refine TensorProduct.ext' fun x c => ?_
  obtain ⟨x, rfl⟩ := (totalWords odd H).mkQ_surjective x
  let f' : Words odd H →ₗ[ℂ] M := f ∘ₗ (TensorProduct.mk ℂ _ _).flip c ∘ₗ wordClass odd H
  let g' : Words odd H →ₗ[ℂ] M := g ∘ₗ (TensorProduct.mk ℂ _ _).flip c ∘ₗ wordClass odd H
  have h1 : f' = g' := LinearMap.ext_on_range wordProduct_span fun m => h _ c
  exact LinearMap.congr_fun h1 x

end Ext

/-! ## Maps of the fields -/

section Maps

variable {ι ι' A A' : Type} {odd : ι → Bool} {odd' : ι' → Bool} {H : ℕ} (f : ι → ι')

/-- The letter `∂^p φ_i` becomes `∂^p φ_(f i)`. -/
def mapLetter (j : Jet ι H) : Jet ι' H := (f j.1, j.2)

variable (hf : ∀ i, odd' (f i) = odd i)

/-- **The map of the words** which replaces the field `φ_i` by `φ_(f i)`. -/
def mapFields : Words odd H →ₐ[ℂ] Words odd' H := mapWords (mapLetter f) fun j => hf j.1

theorem mapFields_word (w : List (Jet ι H)) :
    mapFields f hf (word (letterOdd odd H) w) = word (letterOdd odd' H) (w.map (mapLetter f)) := mapWords_word _ _ _

theorem mapFields_wordProduct (L : List (List (Jet ι H))) : mapFields f hf (wordProduct (letterOdd odd H) L) =
    wordProduct (letterOdd odd' H) (L.map (List.map (mapLetter f))) := by
  rw [wordProduct, wordProduct, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun w _ => mapFields_word f hf w)

/-- Maps of the fields commute with total derivatives. -/
theorem mapFields_derivative (b : Fin H) (x : Words odd H) :
    mapFields f hf (derivative odd b x) = derivative odd' b (mapFields f hf x) := by
  induction x using str_induction with
  | scalar z => rw [derivative_scalar, AlgHom.commutes, derivative_scalar, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons w x ih =>
    have h1 : mapFields f hf (derivedWord odd b w) = derivedWord odd' b (w.map (mapLetter f)) := by
      have h2 {M : Type} [AddCommGroup M] (F : List (Jet ι' H) → Jet ι' H → List (Jet ι' H) → M) (w : List (Jet ι H)) :
          cuts F (w.map (mapLetter f)) =
            cuts (fun x j y => F (x.map (mapLetter f)) (mapLetter f j) (y.map (mapLetter f))) w := by
        induction w generalizing F with
        | nil => rfl
        | cons j w ih => rw [List.map_cons, cuts_cons, cuts_cons, ih]; rfl
      rw [derivedWord, derivedWord, h2]
      refine (cuts_map (mapFields f hf).toLinearMap _ w).trans (cuts_congr fun x j y _ => ?_)
      rw [AlgHom.toLinearMap_apply, mapFields_word, List.map_append, List.map_cons]
      rfl
    rw [derivative_mul, map_add, map_mul, map_mul, ih, map_mul, derivative_mul, derivative_word, h1, mapFields_word,
      derivative_word]

/-- **The map of the interactions in words.** -/
def mapInteraction : Classes odd H →ₗ[ℂ] Classes odd' H :=
  liftClasses (wordClass _ H ∘ₗ (mapFields f hf).toLinearMap) fun b x => by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mapFields_derivative, wordClass_derivative]

theorem mapInteraction_words (L : List (List (Jet ι H))) :
    mapInteraction f hf (wordClass odd H (wordProduct _ L)) =
      wordClass odd' H (wordProduct _ (L.map (List.map (mapLetter f)))) := by
  rw [mapInteraction, liftClasses_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, mapFields_wordProduct]

variable {q : Types ι A} {q' : Types ι' A} (hs : ∀ i, q'.src (f i) = q.src i) (ht : ∀ i, q'.tgt (f i) = q.tgt i)

include hs ht in
theorem mapLetter_closed {w : List (Jet ι H)} (hw : (letterTypes q H).IsClosed w) :
    (letterTypes q' H).IsClosed (w.map (mapLetter f)) := by
  obtain ⟨h0, a, h1⟩ := hw
  refine ⟨by simpa using h0, a, ?_⟩
  have h2 {b c : A} {w : List (Jet ι H)} (h : (letterTypes q H).IsPath b w c) :
      (letterTypes q' H).IsPath b (w.map (mapLetter f)) c := by
    induction w generalizing b with
    | nil => exact h
    | cons j w ih => exact ⟨(hs j.1).trans h.1, ih ((ht j.1).symm ▸ h.2)⟩
  exact h2 h1

include hf in
theorem mapLetter_deg (w : List (Jet ι H)) : deg (letterOdd odd' H) (w.map (mapLetter f)) = deg (letterOdd odd H) w :=
  deg_map (mapLetter f) (fun j => hf j.1) w

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {free : ι → Prop} {free' : ι' → Prop} {d : ℕ}

include hs ht in
/-- **Uniform couplings are mapped to uniform couplings.** -/
theorem mapInteraction_mem (hfree : ∀ i, free i → free' (f i)) {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ couplings odd q H P free d) :
    (mapInteraction f hf).rTensor _ y ∈ couplings odd' q' H P free' d := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx
  | mem y hy =>
    obtain ⟨L, t, c, h0, h1, h2, h3, h4, rfl⟩ := hy
    refine Submodule.subset_span ⟨L.map (List.map (mapLetter f)), t, c, by simpa using h0, ?_, h2.imp_right ?_, h3, ?_,
      ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨w, hw, rfl⟩
      exact mapLetter_closed f hs ht (h1 w hw)
    · simp only [List.mem_map]
      rintro h _ ⟨w, hw, rfl⟩ _ hj
      obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hj
      exact hfree _ (h w hw j hj')
    · rw [← h4, List.map_map]
      exact congrArg (fun n => (-1 : ℂ) ^ (n + t)) (congrArg List.sum (List.map_congr_left fun w _ =>
        mapLetter_deg f hf w))
    · rw [LinearMap.rTensor_tmul, mapInteraction_words]

/-! ## The values -/

variable {ν ν' I : Type} {τ : I → A} [Fintype I] {T T' : ℕ} {F : PairingData ν H T} {F' : PairingData ν' H T'}
  {e : Names q τ odd F.odd} {e' : Names q' τ odd' F'.odd} {Φ : Alg F.odd H →ₐ[ℂ] Alg F'.odd H}
  {Ψ : In F.odd H →ₗ[ℂ] In F'.odd H}

/-- **The values of the images** are the images of the values, for a map `Φ` of the local operators which maps the
entries of the matrix of a letter to those of the image of the letter. -/
theorem value_mapInteraction (h1 : ∀ x, Ψ (F.localClass x) = F'.localClass (Φ x))
    (h2 : ∀ j p p', block e' (mapLetter f j) p p' = Φ (block e j p p')) (P : Parameters R)
    (y : Classes odd H ⊗[ℂ] Coeff A R) :
    value F' e' P ((mapInteraction f hf).rTensor _ y) = Ψ.rTensor R (value F e P y) := by
  refine LinearMap.congr_fun (f := (value F' e' P).comp ((mapInteraction f hf).rTensor _))
    (g := (Ψ.rTensor R).comp (value F e P)) (value_ext fun L c => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, mapInteraction_words, value_words,
    value_words, LinearMap.rTensor_tmul, h1, List.length_map]
  refine congrArg (fun z => F'.localClass z ⊗ₜ[ℂ] _) ?_
  rw [map_list_prod Φ, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
  have h3 : Strings.product (block e') (w.map (mapLetter f)) = Φ.toRingHom.mapMatrix (Strings.product (block e) w) := by
    rw [Strings.product, Strings.product, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    ext p p'
    exact h2 j p p'
  exact (congrArg Matrix.trace h3).trans (map_sum Φ _ _).symm

end Maps

end HTProof.Uniform
end
