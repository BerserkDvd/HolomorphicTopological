module

public import HTProof.Fields.DefectActionDescent
public import HTProof.Fields.DefectOddInput
public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Fields.PlaneWaveSums

/-!
# Couplings with background letters as couplings with plane waves

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Let `F` be the theory `G` with
additional background letters. If the background fields are plane waves, a coupling of `F` becomes a
finite sum of words of `G` times plane waves: each word is replaced by its body, the word without
its background letters, with the sum of their momenta and a number as weight (`Bodies`). Words with
background letters only do not contribute.

The value of this sum is the plane-wave value of the coupling (`Bodies.value_eq`), and the vector
field of `F` becomes the vector field of `G` on couplings with plane waves (`Bodies.eta_eq`). Both
follow from the statements about single words and brackets in `PlaneWaveBulk.lean`. The bodies of
sums and of couplings shifted by an odd parameter are given by `Bodies.append` and `Bodies.shift`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

/-- The sum of two finite sums. -/
def WaveSum.append {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {G : PairingData ι H T}
    {P : Parameters R} (X X' : WaveSum G P d) : WaveSum G P d where
  Index := X.Index ⊕ X'.Index
  finite := inferInstance
  word := Sum.elim X.word X'.word
  momentum := Sum.elim X.momentum X'.momentum
  parity := Sum.elim X.parity X'.parity
  coeff := Sum.elim X.coeff X'.coeff
  degree_eq i := by cases i with
    | inl j => exact X.degree_eq j
    | inr j => exact X'.degree_eq j
  mem i := by cases i with
    | inl j => exact X.mem j
    | inr j => exact X'.mem j
  homogeneous i := by cases i with
    | inl j => exact X.homogeneous j
    | inr j => exact X'.homogeneous j

namespace Wave

variable {ι ν S R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R}
  {F : PairingData ν H T} {G : PairingData ι H T} {c : ν → ι ⊕ S}

/-- A word has a body, or all its letters are background letters. -/
theorem body_exists (c : ν → ι ⊕ S) (x : JetWord ν H) :
    (∃ y : JetWord ι H, Nonempty (WordReading c x y)) ∨ ∀ j, ∃ s, c (x.label j) = .inr s := by
  obtain ⟨k, b, ⟨r⟩⟩ := reading_exists c x.label
  by_cases hk : 0 < k
  · exact .inl ⟨⟨k, hk, b, fun j => x.jet (r.place j)⟩, ⟨⟨r, fun _ => rfl⟩⟩⟩
  · exact .inr fun j => r.new j fun i => absurd i.pos hk

/-- Background letters are even. -/
theorem WordReading.degree_eq (hb : Background F G c) {x : JetWord ν H} {y : JetWord ι H}
    (r : WordReading c x y) : degree G.odd y = degree F.odd x := by
  unfold degree
  rw [oddPlaces_reading hb r.reading, Finset.card_map]

/-- `X` consists of the bodies of the words of `B`, with their momenta and weights. The words of `B`
which are not used have background letters only. -/
def Bodies (c : ν → ι ⊕ S) (a : S → ℂ) (m : S → Mom H) {f : F.SpaceAt P d}
    (B : Presentation F P d f) (X : WaveSum G P d) : Prop :=
  ∃ e : X.Index → B.Index, Function.Injective e ∧
    (∀ i, Nonempty (WordReading c (B.word (e i)) (X.word i)) ∧
      X.momentum i = wordMomentum c m (B.word (e i)) ∧ X.parity i = B.parity (e i) ∧
      X.coeff i = wordWeight c a m (B.word (e i)) • B.coeff (e i)) ∧
    ∀ j, j ∉ Set.range e → ∀ i, ∃ s, c ((B.word j).label i) = .inr s

theorem bodies_exists (hb : Background F G c) (a : S → ℂ) (m : S → Mom H) {f : F.SpaceAt P d}
    (B : Presentation F P d f) : ∃ X : WaveSum G P d, Bodies c a m B X := by
  let I := {j : B.Index // ∃ y : JetWord ι H, Nonempty (WordReading c (B.word j) y)}
  refine ⟨{ Index := I
            finite := inferInstance
            word := fun i => i.prop.choose
            momentum := fun i => wordMomentum c m (B.word i.val)
            parity := fun i => B.parity i.val
            coeff := fun i => wordWeight c a m (B.word i.val) • B.coeff i.val
            degree_eq := fun i => ?_
            mem := fun i => ?_
            homogeneous := fun i => ?_ }, Subtype.val, Subtype.val_injective,
    fun i => ⟨i.prop.choose_spec, rfl, rfl, rfl⟩, fun j hj => ?_⟩
  · rw [i.prop.choose_spec.some.degree_eq hb]
    exact B.degree_eq _
  · rw [← algebraMap_smul R (wordWeight c a m (B.word i.val)), smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (B.mem _)
  · rw [map_smul, B.homogeneous, smul_comm]
  · refine (body_exists c (B.word j)).resolve_left fun h => hj ⟨⟨j, h⟩, rfl⟩

variable {a : S → ℂ} {m : S → Mom H} {f f' : F.SpaceAt P d} {B : Presentation F P d f}
  {B' : Presentation F P d f'} {X X' : WaveSum G P d}

/-- The value of the plane waves on a coupling. -/
theorem Bodies.value_eq (hb : Background F G c) (h : Bodies c a m B X) :
    X.value = (waveValue hb.odd_eq a m).rTensor R f.val := by
  obtain ⟨e, he, h1, h2⟩ := h
  rw [← B.presents, PairingData.present, map_sum]
  refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_
  · rw [LinearMap.rTensor_tmul]
    exact (congrArg (· ⊗ₜ[ℂ] B.coeff j) (waveValue_background hb a m (h2 j hj))).trans
      (zero_tmul _ _)
  · obtain ⟨h3, h4, _, h5⟩ := h1 i
    rw [LinearMap.rTensor_tmul, h5, h4, tmul_smul, smul_tmul']
    exact (congrArg (· ⊗ₜ[ℂ] B.coeff (e i)) (waveValue_word hb a m h3)).symm

/-- The bodies of the sum of two couplings. -/
theorem Bodies.append (h : Bodies c a m B X) (h' : Bodies c a m B' X') :
    ∃ B'' : Presentation F P d (f + f'), Bodies c a m B'' (X.append X') := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨e', he', h1', h2'⟩ := h'
  refine ⟨Defect.Oriented.combine B B', Sum.map e e', he.sumMap he', ?_, ?_⟩
  · rintro (i | i)
    · exact h1 i
    · exact h1' i
  · rintro (j | j) hj
    · exact h2 j fun ⟨i, hi⟩ => hj ⟨.inl i, congrArg Sum.inl hi⟩
    · exact h2' j fun ⟨i, hi⟩ => hj ⟨.inr i, congrArg Sum.inr hi⟩

/-- The brackets are multilinear in the coefficients. -/
theorem waveBracket_weights {n : ℕ} (y : Fin (n+1) → JetWord ι H) (μ : Fin (n+1) → Mom H)
    (t : Fin (n+1) → ℕ) (z : Fin (n+1) → ℂ) (r : Fin (n+1) → R) (ℏ : R) :
    G.waveBracket y μ t (fun i => z i • r i) ℏ = (∏ i, z i) • G.waveBracket y μ t r ℏ := by
  simp only [PairingData.waveBracket, collect_smul, mul_smul_comm, tmul_smul, Finset.smul_sum]

/-- **The vector field on couplings with background letters**, for plane waves. -/
theorem Bodies.eta_eq {f : F.SpaceAt P (H+T)} {B : Presentation F P (H+T) f}
    {X : WaveSum G P (H+T)} (hb : Background F G c) (hF : F.fields.Compatible) (hd : 0 < H+T)
    (h : Bodies c a m B X) : X.eta = (waveValue hb.odd_eq a m).rTensor R
      (F.eta hd hF (P.withLoop (loopSign (H+T))) f).val := by
  obtain ⟨e, he, h1, h2⟩ := h
  rw [F.eta_eq hd hF (P.withLoop (loopSign (H+T))) f B.word B.parity B.coeff P.nil B.degree_eq
    B.mem B.homogeneous B.presents, finiteEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PairingData.etaOrder, WaveSum.etaOrder, map_smul, map_sum]
  refine congrArg _ (Fintype.sum_of_injective (e ∘ ·) he.comp_left _ _ (fun j hj => ?_) fun i => ?_)
  · have hn : ∃ l, j l ∉ Set.range e := by
      by_contra hn
      push Not at hn
      choose i hi using hn
      exact hj ⟨i, funext hi⟩
    obtain ⟨l, hl⟩ := hn
    rw [wordBracket_background hb hd _ l (h2 _ hl), map_zero]
  · refine Eq.trans ?_ (waveValue_wordBracket hb a m hd _ (X.word ∘ i) (fun l => (h1 (i l)).1) _ _
      _).symm
    rw [← waveBracket_weights]
    congr 1
    · exact funext fun l => (h1 (i l)).2.1
    · exact funext fun l => (h1 (i l)).2.2.1
    · exact funext fun l => (h1 (i l)).2.2.2

/-- The bodies of a coupling shifted by an odd parameter. -/
theorem Bodies.shift (hb : Background F G c) {f : F.SpaceAt P (H+T)} {z : F.SpaceAt P (H+T+1)}
    {B : Presentation F P (H+T) f} {V : Presentation F P (H+T+1) z} {X : WaveSum G P (H+T)}
    {Z : WaveSum G P (H+T+1)} (h : Bodies c a m B X) (h' : Bodies c a m V Z) :
    Bodies c a m (Defect.Oriented.shift B V) (X.shift Z) := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨e', he', h1', h2'⟩ := h'
  refine ⟨Sum.map e e', he.sumMap he', ?_, ?_⟩
  · rintro (i | i)
    · obtain ⟨h3, h4, h5, h6⟩ := h1 i
      refine ⟨h3, h4, h5, ?_⟩
      change base P.parity (X.coeff i) = _ • base P.parity (B.coeff (e i))
      rw [h6, map_smul]
      rfl
    · obtain ⟨h3, h4, h5, h6⟩ := h1' i
      refine ⟨h3, h4, congrArg (· + 1) h5, ?_⟩
      change (-1 : ℂ) ^ degree G.odd (Z.word i) • (gen P.parity * base P.parity (Z.coeff i)) =
        wordWeight c a m (V.word (e' i)) • ((-1 : ℂ) ^ degree F.odd (V.word (e' i)) •
          (gen P.parity * base P.parity (V.coeff (e' i))))
      rw [h6, h3.some.degree_eq hb, map_smul, mul_smul_comm, smul_comm]
  · rintro (j | j) hj
    · exact h2 j fun ⟨i, hi⟩ => hj ⟨.inl i, congrArg Sum.inl hi⟩
    · exact h2' j fun ⟨i, hi⟩ => hj ⟨.inr i, congrArg Sum.inr hi⟩

end Wave
end HTProof.Pairing
end
