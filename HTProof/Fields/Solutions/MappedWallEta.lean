module

public import HTProof.Fields.Solutions.MappedCouplings
public import HTProof.Fields.Wall.AttachedCoupling

/-!
# Maps of the fields and the vector field of a wall

Layer F, for statement D13 of `SPEC.md`. Let `M` be a map of the fields of a theory with a
wall to those of another theory with a wall, which preserves the pairings (`FieldMap.Preserves`).
The bulk couplings are `g₀` below the wall and `g₁` above it, and `δ` is the coupling on the wall.
The vector field on the coupling of the wall for the images of the couplings is the image of the
vector field (`FieldMap.wall_eta`).

The vector field of a wall is defined in the theory with the additional letters `e` and `f`
(`Wall/VectorField.lean`). The map `M` is extended by the identity on these letters
(`FieldMap.withStep`), and the statement follows from the one for a defect in this theory
(`FieldMap.finite_eta`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

/-- Two families with the same index set and the same parities are equal if their words and
coefficients are equal. -/
theorem Family.eq_of_words {ν R I : Type} {H : ℕ} [Fintype I] {w w' : I → JetWord ν H} {p : I → ℕ}
    {c c' : I → R} (hw : ∀ i, w i = w' i) (hc : ∀ i, c i = c' i) :
    (⟨I, inferInstance, w, p, c⟩ : Family ν H R) = ⟨I, inferInstance, w', p, c'⟩ := by
  obtain rfl := funext hw
  obtain rfl := funext hc
  rfl

/-- The word with letters `e` in front of it, under a map of the letters which does not change
`e`. -/
theorem LetterMap.word_toWord {ν ν' μ μ' : Type} {o : ν → Bool} {o' : ν' → Bool} {q : μ → Bool}
    {q' : μ' → Bool} (L : LetterMap o o') (N : LetterMap q q') {i : ν → μ} {i' : ν' → μ'} {e : μ}
    {e' : μ'} (h1 : ∀ a, N.label (i a) = i' (L.label a)) (h2 : N.label e = e') {H : ℕ}
    (x : StepWord ν H) :
    (⟨x.len, x.jet, L.word x.word⟩ : StepWord ν' H).toWord i' e' = N.word (x.toWord i e) := by
  refine congrArg (fun l => (⟨x.len + x.word.len, Nat.add_pos_right _ x.word.pos, l,
    Fin.append x.jet x.word.jet⟩ : JetWord μ' H)) (funext fun j => ?_)
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · exact (Fin.append_left _ _ a).trans (h2.symm.trans
      (congrArg N.label (Fin.append_left (fun _ : Fin x.len => e) (i ∘ x.word.label) a).symm))
  · exact (Fin.append_right _ _ a).trans ((h1 _).symm.trans
      (congrArg N.label (Fin.append_right (fun _ : Fin x.len => e) (i ∘ x.word.label) a).symm))

theorem LetterMap.weight_toWord {ν ν' μ μ' : Type} {o : ν → Bool} {o' : ν' → Bool} {q : μ → Bool}
    {q' : μ' → Bool} (L : LetterMap o o') (N : LetterMap q q') {i : ν → μ} {e : μ}
    (h1 : ∀ a, N.scale (i a) = L.scale a) (h2 : N.scale e = 1) {H : ℕ} (x : StepWord ν H) :
    N.weight (x.toWord i e) = L.weight x.word := by
  refine (Fin.prod_univ_add _).trans ?_
  rw [Finset.prod_eq_one fun a _ => ?_, one_mul]
  · exact Finset.prod_congr rfl fun a _ =>
      (congrArg N.scale (Fin.append_right (fun _ : Fin x.len => e) (i ∘ x.word.label) a)).trans
        (h1 _)
  · exact (congrArg N.scale
      (Fin.append_left (fun _ : Fin x.len => e) (i ∘ x.word.label) a)).trans h2

namespace Defect.Intrinsic.FieldMap

open Defect.Intrinsic.Wall

variable {ι ι' κ κ' R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
  {Q : Parameters V} {h t : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  {G' : PairingData ι' (h+0) (t+1)} {A' : PairingData κ' h t} (M : FieldMap G A G' A')

/-! ### The theory with the additional letters -/

/-- **The map of the fields in the theory with the additional letters** `e` and `f`, which are not
changed. -/
def withStep : FieldMap G.withStep A G'.withStep A' where
  bulk :=
    { label := Sum.map M.bulk.label id
      scale := Sum.elim M.bulk.scale fun _ => 1
      odd_eq := by
        rintro (i | i)
        exacts [M.bulk.odd_eq i, rfl] }
  defect :=
    { label := Sum.map Sum.inl id ∘ M.defect.label
      scale := M.defect.scale
      odd_eq := fun k => by
        rw [← M.defect.odd_eq k, Function.comp_apply]
        rcases M.defect.label k with i | i <;> rfl }

variable {M} in
theorem Preserves.withStep (hM : M.Preserves) : M.withStep.Preserves where
  pair := by
    have h1 (k : κ) : M.withStep.joint.label (.inr k) = Sum.map Sum.inl id (M.defect.label k) := rfl
    rintro ((i | x) | k) ((j | y) | l)
    · exact hM.pair (.inl i) (.inl j)
    · cases y <;> exact mul_zero (_ * _ : ℂ)
    · have h2 := hM.pair (.inl i) (.inr l)
      change _ * jointPairing G' A' (.inl (M.bulk.label i)) (M.defect.label l) = 0 at h2
      rw [h1]
      change _ * jointPairing G'.withStep A' (.inl (.inl (M.bulk.label i))) _ = 0
      revert h2
      rcases M.defect.label l with z | z <;> exact id
    · cases x <;> exact mul_zero (_ * _ : ℂ)
    · change (1 : ℂ) * 1 * G'.withStep.pair (.inr x) (.inr y) = G.withStep.pair (.inr x) (.inr y)
      rw [one_mul, one_mul]
      cases x <;> cases y <;> rfl
    · rw [h1]
      change _ * jointPairing G'.withStep A' (.inl (.inr x)) _ = 0
      rcases M.defect.label l with z | z <;> cases x <;> exact mul_zero _
    · have h2 := hM.pair (.inr k) (.inl j)
      change _ * jointPairing G' A' (M.defect.label k) (.inl (M.bulk.label j)) = 0 at h2
      rw [h1]
      change _ * jointPairing G'.withStep A' _ (.inl (.inl (M.bulk.label j))) = 0
      revert h2
      rcases M.defect.label k with z | z <;> exact id
    · rw [h1]
      change _ * jointPairing G'.withStep A' _ (.inl (.inr y)) = 0
      rcases M.defect.label k with z | z <;> cases y <;> exact mul_zero _
    · have h2 := hM.pair (.inr k) (.inr l)
      change _ * jointPairing G' A' (M.defect.label k) (M.defect.label l) = A.pair k l at h2
      rw [h1, h1]
      change _ * jointPairing G'.withStep A' _ _ = A.pair k l
      revert h2
      rcases M.defect.label k with z | z <;> rcases M.defect.label l with z' | z' <;> exact id
  kind k l hn := by
    have h1 (k : κ) : (M.withStep.defect.label k).isRight = (M.defect.label k).isRight := by
      change (Sum.map Sum.inl id (M.defect.label k)).isRight = _
      rcases M.defect.label k with z | z <;> rfl
    rw [h1, h1]
    exact hM.kind k l hn

/-- The families of words with letters `e` for the two bulk couplings. -/
theorem family_steps (b₀ b₁ : Family ι (h+0) R) :
    bulkLift (steps (M.bulk.family b₀) (M.bulk.family b₁)) =
      M.withStep.bulk.family (bulkLift (steps b₀ b₁)) := by
  refine Family.eq_of_words (fun k => ?_) fun k => ?_
  · rcases k with k | k | k
    · exact M.bulk.word_toWord M.withStep.bulk (i := .inl) (i' := .inl)
        (e := .inr false) (e' := .inr false) (fun _ => rfl) rfl ⟨0, Fin.elim0, b₀.word k⟩
    · exact M.bulk.word_toWord M.withStep.bulk (i := .inl) (i' := .inl)
        (e := .inr false) (e' := .inr false) (fun _ => rfl) rfl
        (oneLetter (MvPolynomial.C (-1)) (b₀.word k))
    · exact M.bulk.word_toWord M.withStep.bulk (i := .inl) (i' := .inl)
        (e := .inr false) (e' := .inr false) (fun _ => rfl) rfl
        (oneLetter (MvPolynomial.C 1) (b₁.word k))
  · rcases k with k | k | k
    · exact congrArg (· • b₀.coeff k) (M.bulk.weight_toWord M.withStep.bulk (i := .inl)
        (e := .inr false) (fun _ => rfl) rfl
        ⟨0, Fin.elim0, b₀.word k⟩).symm
    · exact congrArg (· • b₀.coeff k) (M.bulk.weight_toWord M.withStep.bulk (i := .inl)
        (e := .inr false) (fun _ => rfl) rfl
        (oneLetter (MvPolynomial.C (-1)) (b₀.word k))).symm
    · exact congrArg (· • b₁.coeff k) (M.bulk.weight_toWord M.withStep.bulk (i := .inl)
        (e := .inr false) (fun _ => rfl) rfl
        (oneLetter (MvPolynomial.C 1) (b₁.word k))).symm

/-- A letter on the wall in the theory with the additional letters. -/
theorem withStep_label (c : Label ι κ 0) :
    M.withStep.letters.label (stepWallLabel c) = stepWallLabel (M.letters.label c) := by
  rcases c with c | k
  · rfl
  · change restrictedLabel 0 (Sum.map Sum.inl id (M.defect.label k)) =
      stepWallLabel (restrictedLabel 0 (M.defect.label k))
    rcases M.defect.label k with z | z <;> rfl

/-- The family of the words on the wall with the source. -/
theorem family_withSource (y : Family (Label ι κ 0) h R) :
    withSource t (M.letters.family y) = M.withStep.letters.family (withSource t y) := by
  refine Family.eq_of_words (fun k => ?_) fun k => ?_
  · rcases k with k | k
    · exact M.letters.word_toWord M.withStep.letters M.withStep_label rfl
        ⟨0, Fin.elim0, y.word k⟩
    · rfl
  · rcases k with k | k
    · exact congrArg (· • y.coeff k) (M.letters.weight_toWord M.withStep.letters
        (fun c => by rcases c with c | c <;> rfl) rfl ⟨0, Fin.elim0, y.word k⟩).symm
    · refine ((congrArg (· • _) ?_).trans (one_smul ℂ _)).symm
      exact Finset.prod_eq_one fun _ _ => rfl

/-- **The value for `e = z`** commutes with the map of the fields. -/
theorem evaluate_onIn (z : ℂ) (x : In (theory G.withStep.odd A 0).odd h) :
    (wallLabels G' A').evaluate z (M.withStep.onIn x) =
      M.onIn ((wallLabels G A).evaluate z x) := by
  obtain ⟨x, rfl⟩ := (totalsOp (theory G.withStep.odd A 0).odd h).mkQ_surjective x
  rw [show (totalsOp (theory G.withStep.odd A 0).odd h).mkQ x =
    (theory G.withStep.odd A 0).localClass x.val from
      congrArg (totalsOp _ h).mkQ (remove_positive _ x).symm]
  generalize x.val = x
  rw [M.withStep.letters.onIn_class, StepLabels.evaluate, StepLabels.evaluate, descendAlg_class,
    descendAlg_class, M.letters.onIn_class]
  refine congrArg _ ?_
  induction x using Operator.induction with
  | c w => simp only [AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | j c p =>
    rw [LetterMap.alg_jet, map_smul, StepLabels.evaluateAlg_jet, StepLabels.evaluateAlg_jet]
    rcases c with ⟨i | b, n⟩ | k
    · exact (M.letters.alg_jet (.inl (i, n)) p).symm
    · cases b
      · refine (one_smul ℂ _).trans ?_
        change (if p = 0 then algebraMap ℂ _ z else 0) =
          M.letters.alg (if p = 0 then algebraMap ℂ _ z else 0)
        split_ifs
        · exact (AlgHom.commutes _ _).symm
        · exact (map_zero _).symm
      · exact (smul_zero _).trans (map_zero _).symm
    · refine Eq.trans ?_ (M.letters.alg_jet (.inr k) p).symm
      refine congrArg (_ • ·) ?_
      change StepLabels.letterAt (theory G'.odd A' 0) wallKind z
        (restrictedLabel 0 (Sum.map Sum.inl id (M.defect.label k))) p =
          jet _ (restrictedLabel 0 (M.defect.label k)) p
      rcases M.defect.label k with y | y <;> rfl

/-! ### The vector field -/

/-- **The vector field of a wall as a sum over graphs** in the theory with the additional letters,
for families of words which present the couplings. -/
theorem wall_eta_eq (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}
    {b₀ b₁ : Family ι (h+0) R} (m0 : b₀.Homogeneous G P (h+0+(t+1)))
    (m1 : b₁.Homogeneous G P (h+0+(t+1))) (s0 : b₀.Small P) (s1 : b₁.Small P)
    (v0 : b₀.value G = g₀.val) (v1 : b₁.value G = g₁.val) {y : Family (Label ι κ 0) h R}
    (hy : Presents G A P y δ.val) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift (steps b₀ b₁)) ≤ N) :
    (Wall.eta hd g₀ g₁ δ).val = ((wallLabels G A).evaluate (1/2)).rTensor R
      (Finite.eta (G := G.withStep) (A := A) P.hbar (bulkLift (steps b₀ b₁)) (withSource t y) hd
        one_pos N) := by
  have h1 := steps_homogeneous m0 m1
  have h2 := steps_small s0 s1
  refine (eta_step_ordered hG hA hd h1 h2 ((steps_coreAt_value b₀ b₁ 0).trans (by
    rw [v0]; module)) ((steps_coreAt_value b₀ b₁ 1).trans (by rw [v0, v1]; module)) hy hN).trans ?_
  refine congrArg _ (Finite.eta_eq_ordered h2 ?_ h1 ?_ P.hbar (PairingData.withStep_compatible hG)
    hA hd one_pos hN).symm
  · exact (smallOnDefect_lift.mpr hy.small : SmallOnDefect P
      (wallLift (StepFamily.plain y))).add_source 1
  · exact (StepFamily.plain_homogeneous (wallLabels G A) hy.homogeneous).add (source_homogeneous 1)

variable {M} (hM : M.Preserves) (hG : G.fields.Compatible) (hG' : G'.fields.Compatible)
  (hA : A.fields.Compatible) (hA' : A'.fields.Compatible) (hd : 0 < h+t)

include hM hG hG' hA hA'

/-- **The vector field on the coupling of a wall** for the images of the couplings is the image of
the vector field. -/
theorem wall_eta (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) :
    (Wall.eta hd (M.bulk.space g₀) (M.bulk.space g₁) (M.coupling δ)).val =
      M.onIn.rTensor R (Wall.eta hd g₀ g₁ δ).val := by
  obtain ⟨B₀⟩ := Defect.presentation_exists G P _ g₀
  obtain ⟨B₁⟩ := Defect.presentation_exists G P _ g₁
  obtain ⟨y, hy⟩ := δ.prop
  let b₀ := Family.ofPresentation B₀
  let b₁ := Family.ofPresentation B₁
  have m0 := Family.homogeneous_presentation B₀
  have m1 := Family.homogeneous_presentation B₁
  have s0 := Family.small_presentation B₀
  have s1 := Family.small_presentation B₁
  let N := max (Finite.vertexBound P (bulkLift (steps b₀ b₁)))
    (Finite.vertexBound P (bulkLift (steps (M.bulk.family b₀) (M.bulk.family b₁))))
  rw [wall_eta_eq hG hA hd m0 m1 s0 s1 B₀.presents B₁.presents hy (N := N) (le_max_left _ _),
    wall_eta_eq hG' hA' hd (M.bulk.family_homogeneous m0) (M.bulk.family_homogeneous m1)
      (M.bulk.family_small s0) (M.bulk.family_small s1)
      ((M.bulk.family_value b₀).trans (congrArg _ B₀.presents))
      ((M.bulk.family_value b₁).trans (congrArg _ B₁.presents)) (M.presents_family hy) (N := N)
      (le_max_right _ _), family_steps, family_withSource, finite_eta _ _ hM.withStep]
  generalize Finite.eta (G := G.withStep) (A := A) P.hbar (bulkLift (steps b₀ b₁)) (withSource t y)
    hd one_pos N = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x r => exact congrArg (· ⊗ₜ[ℂ] r) (M.evaluate_onIn (1/2) x)

end Defect.Intrinsic.FieldMap

end HTProof.Pairing
end
