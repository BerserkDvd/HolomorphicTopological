module

public import HTProof.Fields.Wall.DifferenceSum
public import HTProof.Fields.Wall.Theorem

/-!
# Walls between two couplings whose difference contains only unpaired fields

Layer F, for statement D13 of `SPEC.md`. Let `S` be a set of fields of the bulk, no two of which
are paired, for example the fields `X^i` of a theory in which they are paired with their momenta.
Let the coupling `δ` on the wall contain only fields of the wall and restrictions of fields from `S`
(`LettersFrom`). It can have a finite part as in statement D12.

* `eta_difference`: let every term of the coupling `g₀` for `u < 0` have at most one letter which is
  not from `S`, and let the difference `g₁ - g₀` of the two couplings of the bulk have only letters
  from `S`. Then

    `η_Y(g₀, g₁, δ) = (-1)^(h+t) (g₁ - g₀)|_Y + η_Y(g₀, δ)`.

  The second term is the vector field of statement D12 for the coupling `g₀` on both sides.
* `eta_common`: `η_Y(g₀, δ)` does not change if a coupling in letters from `S` is added to `g₀`.
* `eta_unpaired`, `isTheory_unpaired`: if `g₀` and `g₁` have only letters from `S`, then `η(g₀)` and
  `η(g₁)` are zero, and the three couplings define a theory if and only if

    `(-1)^(h+t) (g₁ - g₀)|_Y + η_Y(0, δ) = 0`.

  Here `η_Y(0, δ)` is the vector field of the theory on the wall alone, with the fields from `S` as
  background fields. So the condition is the Maurer–Cartan equation for `δ` in the theory on the
  wall, with the difference of the two couplings of the bulk as its curvature.
* `eta_density`, `isTheory_density`: the formula and the criterion for couplings with densities.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

section Letters

/-- The words whose letters are all from `S`. -/
def wordsFrom {ν : Type} (S : Set ν) (H : ℕ) : Set (JetWord ν H) := {x | ∀ a, x.label a ∈ S}

/-- The words with at most one letter which is not from `S`. -/
def wordsNear {ν : Type} (S : Set ν) (H : ℕ) : Set (JetWord ν H) :=
  {x | ∀ a c, x.label a ∉ S → x.label c ∉ S → a = c}

/-- **The coupling `δ` on the wall contains only fields of the wall and restrictions of fields of
the bulk from the set `S`**: it is given by such words. -/
def LettersFrom (S : Set ι) (δ : FiniteCoupling G A P) : Prop :=
  ∃ y, Presents G A P y δ.val ∧ ∀ k a c, (y.word k).label a = .inl c → c.1 ∈ S

/-- If a density `W` is a sum of words with the property `C`, so is the coupling `W ⊗ x`. -/
theorem density_mem {ν : Type} {H T k : ℕ} (F : PairingData ν H T) {W : Alg F.odd H}
    {C : (n : ℕ) → (Fin n → ν) → Prop} (hW : Homogeneous F.odd k W) (hC : W ∈ wordSpan F.odd C)
    {x : R} (hx : x ∈ P.ideal) :
    F.localClass W ⊗ₜ[ℂ] x ∈ smallSpan F P {x | C x.len x.label} := by
  obtain ⟨w, rfl⟩ := exists_words F.odd hC hW
  rw [← F.present_input w x]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, w.good i.val, _,
    (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hx, rfl⟩

/-- The condition on the letters for a small coupling on the wall. -/
theorem lettersFrom_small {S : Set ι} {δ : Coupling G.odd A P 0}
    (hδ : δ.val ∈ smallSpan (theory G.odd A 0) P {x | ∀ a c, x.label a = .inl c → c.1 ∈ S}) :
    LettersFrom S (.ofSmall δ : FiniteCoupling G A P) := by
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family (theory G.odd A 0) P δ.prop hδ
  exact ⟨b, .ofPresentation (Family.presentation m0 s0 v0), fun k => k0 k⟩

end Letters

section Main

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) {S : Set ι}
  (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0) {g g₀ g₁ : G.SpaceAt P (h+0+(t+1))}
  {δ : FiniteCoupling G A P} (hδ : LettersFrom S δ)

include hG hA hS hδ

/-- **The vector field for a wall if the couplings of the bulk differ by an interaction in unpaired
fields**, `η_Y(g₀, g₁, δ) = (-1)^(h+t) (g₁ - g₀)|_Y + η_Y(g₀, δ)`. Every term of `g₀` has at most
one letter which is not from `S`, and `g₁ - g₀` and `δ` have none. -/
theorem eta_difference (h0 : g₀.val ∈ smallSpan G P (wordsNear S (h+0)))
    (h1 : g₁.val - g₀.val ∈ smallSpan G P (wordsFrom S (h+0))) :
    (eta hd g₀ g₁ δ).val = (-1 : ℂ)^(h+t) • (restrictClass G A).rTensor R (g₁.val - g₀.val) +
      (FiniteCoupling.eta hd one_pos g₀ δ).val := by
  obtain ⟨y, hy, hy'⟩ := hδ
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family G P g₀.prop h0
  obtain ⟨w, k1, m1, s1, v1⟩ := exists_family G P (Submodule.sub_mem _ g₁.prop g₀.prop) h1
  let z : Family ι (h+0) R := noWords
  let N := max 3 (max (Finite.vertexBound P (bulkLift (withDifference b w)))
    (Finite.vertexBound P (bulkLift (withDifference b z))))
  have hw : SeparatedLetters G S b w y := ⟨hS, k0, k1, hy'⟩
  have hz : SeparatedLetters G S b z y := ⟨hS, k0, fun k => k.elim, hy'⟩
  have e1 := eta_sum m0 m1 s0 s1 hy hG hA hd hw v0 v1 (N := N)
    ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
  have z1 : z.Homogeneous G P (h+0+(t+1)) := fun k => k.elim
  have z2 : z.Small P := fun k => k.elim
  have e2 := eta_sum m0 z1 s0 z2 hy hG hA hd hz v0
    ((noWords_value G).trans (sub_self g₀.val).symm) (N := N)
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  rw [eta_same hG hA hd, sub_self, map_zero, smul_zero] at e2
  simp only [fun k j => tupleValue_congr (P := P) (A := A) hw hz k j] at e1
  rw [e1, e2]
  abel

/-- If a coupling in letters from `S` is added to the coupling of the bulk on both sides, the
vector field on the coupling of the wall does not change. -/
theorem eta_common (h0 : g₀.val ∈ smallSpan G P (wordsNear S (h+0)))
    (h1 : g.val - g₀.val ∈ smallSpan G P (wordsFrom S (h+0))) :
    FiniteCoupling.eta hd one_pos g δ = FiniteCoupling.eta hd one_pos g₀ δ := by
  obtain ⟨y, hy, hy'⟩ := hδ
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family G P g₀.prop h0
  obtain ⟨u, k1, m1, s1, v1⟩ := exists_family G P (Submodule.sub_mem _ g.prop g₀.prop) h1
  let z : Family ι (h+0) R := noWords
  let N := max 3 (max (Finite.vertexBound P (bulkLift (withDifference (b.add u) z)))
    (Finite.vertexBound P (bulkLift (withDifference b z))))
  have hz : SeparatedLetters G S b z y := ⟨hS, k0, fun k => k.elim, hy'⟩
  have hu : SeparatedLetters G S (b.add u) z y :=
    ⟨hS, Sum.forall.mpr ⟨k0, fun k a _ ha => absurd (k1 k a) ha⟩, fun k => k.elim, hy'⟩
  have z1 : z.Homogeneous G P (h+0+(t+1)) := fun k => k.elim
  have z2 : z.Small P := fun k => k.elim
  have v2 : (b.add u).value G = g.val := by
    rw [Family.value_add, v0, v1]
    abel
  have e1 := eta_sum (m0.add m1) z1 (Sum.forall.mpr ⟨s0, s1⟩) z2 hy hG hA hd hu v2
    ((noWords_value G).trans (sub_self g.val).symm) (N := N)
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
  have e2 := eta_sum m0 z1 s0 z2 hy hG hA hd hz v0
    ((noWords_value G).trans (sub_self g₀.val).symm) (N := N)
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  have e3 : ∑ k : (b.add u).Index, ∑ j : y.Index, tupleValue (t := t) G A (b.add u) z y P.hbar
      ![.inl (.inl k), .inr (.inl j)] = ∑ k : b.Index, ∑ j : y.Index,
        tupleValue G A b z y P.hbar ![.inl (.inl k), .inr (.inl j)] := by
    refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => tupleValue_add hz hu k j) (Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun j _ => tupleValue_unpaired hu P.hbar (.inr k) (k1 k) j)).trans
          (add_zero _))
  rw [eta_same hG hA hd, sub_self] at e1 e2
  rw [e3] at e1
  exact Subtype.ext (e1.trans e2.symm)

omit hA hd hδ in
/-- For a coupling `g` of the bulk with only letters from `S` the vector field `η(g)` is zero. -/
theorem bulkEta_unpaired (h0 : g.val ∈ smallSpan G P (wordsFrom S (h+0))) :
    bulkEta hG (dim_pos one_pos) g = 0 := by
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family G P g.prop h0
  exact G.eta_isolated b.word (dim_pos one_pos) hG (P.withLoop _) g b.parity b.coeff
    (fun k => (m0 k).1) s0 (fun k => (m0 k).2) v0 fun k l a c => hS _ (k0 k a) _ (k0 l c)

/-- **The vector field for a wall without paired letters in the bulk**,
`η_Y(g₀, g₁, δ) = (-1)^(h+t) (g₁ - g₀)|_Y + η_Y(0, δ)`. -/
theorem eta_unpaired (h0 : g₀.val ∈ smallSpan G P (wordsFrom S (h+0)))
    (h1 : g₁.val ∈ smallSpan G P (wordsFrom S (h+0))) :
    (eta hd g₀ g₁ δ).val = (-1 : ℂ)^(h+t) • (restrictClass G A).rTensor R (g₁.val - g₀.val) +
      (FiniteCoupling.eta hd one_pos 0 δ).val := by
  have h2 : g₀.val ∈ smallSpan G P (wordsNear S (h+0)) := by
    refine Submodule.span_mono ?_ h0
    rintro _ ⟨x, hx, r, hr, rfl⟩
    exact ⟨x, fun a c ha => absurd (hx a) ha, r, hr, rfl⟩
  rw [eta_difference hG hA hd hS hδ h2 (Submodule.sub_mem _ h1 h0),
    eta_common hG hA hd hS hδ (g := g₀) (g₀ := 0) (Submodule.zero_mem _)
      ((sub_zero g₀.val).symm ▸ h0)]

/-- **The existence theorem for a wall without paired letters in the bulk.** The couplings `g₀` for
`u < 0`, `g₁` for `u > 0` and `δ` on the wall define a theory if and only if
`(-1)^(h+t) (g₁ - g₀)|_Y + η_Y(0, δ) = 0`. -/
theorem isTheory_unpaired (h0 : g₀.val ∈ smallSpan G P (wordsFrom S (h+0)))
    (h1 : g₁.val ∈ smallSpan G P (wordsFrom S (h+0))) : IsTheory g₀ g₁ δ ↔
      (-1 : ℂ)^(h+t) • (restrictClass G A).rTensor R (g₁.val - g₀.val) +
        (FiniteCoupling.eta hd one_pos 0 δ).val = 0 := by
  rw [isTheory_iff hG hA hd, and_iff_right (bulkEta_unpaired hG hS h0),
    and_iff_right (bulkEta_unpaired hG hS h1), ← eta_unpaired hG hA hd hS hδ h0 h1]
  exact ⟨fun h2 => congrArg Subtype.val h2, fun h2 => Subtype.ext h2⟩

end Main

section Densities

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) {S : Set ι}
  (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0) {F W₀ W₁ : Alg G.odd (h+0)}
  (hF : Homogeneous G.odd (h+0+(t+1)) F)
  (hF' : F ∈ wordSpan G.odd fun _ a => ∀ i j, a i ∉ S → a j ∉ S → i = j)
  (p₀ : Homogeneous G.odd (h+0+(t+1)) W₀) (h₀ : W₀ ∈ wordSpan G.odd fun _ a => ∀ i, a i ∈ S)
  (p₁ : Homogeneous G.odd (h+0+(t+1)) W₁) (h₁ : W₁ ∈ wordSpan G.odd fun _ a => ∀ i, a i ∈ S)
  {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)
  {δ : FiniteCoupling G A P} (hδ : LettersFrom S δ)

/-- The difference of the couplings `W₁ ⊗ x` and `W₀ ⊗ x`, restricted to the wall. -/
theorem restrictClass_coupling : (restrictClass G A).rTensor R
    ((G.coupling P p₁ hx hx').val - (G.coupling P p₀ hx hx').val) =
      (theory G.odd A 0).localClass (restrictOp G A (W₁ - W₀)) ⊗ₜ[ℂ] x := by
  rw [show (G.coupling P p₁ hx hx').val = G.localClass W₁ ⊗ₜ[ℂ] x from rfl,
    show (G.coupling P p₀ hx hx').val = G.localClass W₀ ⊗ₜ[ℂ] x from rfl, ← sub_tmul, ← map_sub,
    LinearMap.rTensor_tmul, restrictClass_class]

include hG hA hS h₀ h₁ hδ

/-- **The existence theorem for a wall without paired letters in the bulk, for densities.** The
couplings `W₀ ⊗ x` for `u < 0`, `W₁ ⊗ x` for `u > 0` and `δ` on the wall define a theory if and only
if `(-1)^(h+t) (W₁ - W₀)|_Y ⊗ x + η_Y(0, δ) = 0`. -/
theorem isTheory_density : IsTheory (G.coupling P p₀ hx hx') (G.coupling P p₁ hx hx') δ ↔
    (-1 : ℂ)^(h+t) • (theory G.odd A 0).localClass (restrictOp G A (W₁ - W₀)) ⊗ₜ[ℂ] x +
      (FiniteCoupling.eta hd one_pos 0 δ).val = 0 := by
  rw [isTheory_unpaired hG hA hd hS hδ (g₀ := G.coupling P p₀ hx hx')
    (g₁ := G.coupling P p₁ hx hx') (density_mem G p₀ h₀ hx) (density_mem G p₁ h₁ hx),
    restrictClass_coupling p₀ p₁ hx hx']

include hF'

/-- **The vector field for a wall, for couplings with densities.** The coupling of the bulk is
`F ⊗ y + W₀ ⊗ x` for `u < 0` and `F ⊗ y + W₁ ⊗ x` for `u > 0`. Every term of `F` has at most one
letter which is not from `S`, and `W₀`, `W₁` and `δ` have none. Then the vector field on the
coupling of the wall is `(-1)^(h+t) (W₁ - W₀)|_Y ⊗ x + η_Y(F ⊗ y, δ)`. -/
theorem eta_density :
    (eta hd (G.coupling P hF hy hy' + G.coupling P p₀ hx hx')
      (G.coupling P hF hy hy' + G.coupling P p₁ hx hx') δ).val =
        (-1 : ℂ)^(h+t) • (theory G.odd A 0).localClass (restrictOp G A (W₁ - W₀)) ⊗ₜ[ℂ] x +
          (FiniteCoupling.eta hd one_pos (G.coupling P hF hy hy') δ).val := by
  let f := G.coupling P hF hy hy'
  let w₀ := G.coupling P p₀ hx hx'
  let w₁ := G.coupling P p₁ hx hx'
  have k0 : f.val ∈ smallSpan G P (wordsNear S (h+0)) := density_mem G hF hF' hy
  have k1 : w₀.val ∈ smallSpan G P (wordsFrom S (h+0)) := density_mem G p₀ h₀ hx
  have k2 : w₁.val ∈ smallSpan G P (wordsFrom S (h+0)) := density_mem G p₁ h₁ hx
  have k3 : w₀.val ∈ smallSpan G P (wordsNear S (h+0)) := by
    refine Submodule.span_mono ?_ k1
    rintro _ ⟨x, hx, r, hr, rfl⟩
    exact ⟨x, fun a c ha => absurd (hx a) ha, r, hr, rfl⟩
  have k4 : (f + w₁).val - (f + w₀).val = w₁.val - w₀.val := add_sub_add_left_eq_sub _ _ _
  have k5 : (f + w₀).val - f.val = w₀.val := add_sub_cancel_left _ _
  have e1 := eta_difference hG hA hd hS hδ (g₀ := f + w₀) (g₁ := f + w₁) (add_mem k0 k3)
    (by rw [k4]; exact Submodule.sub_mem _ k2 k1)
  have e2 := eta_common hG hA hd hS hδ (g := f + w₀) (g₀ := f) k0 (by rw [k5]; exact k1)
  rw [k4, e2, show _ = _ from restrictClass_coupling p₀ p₁ hx hx'] at e1
  exact e1

end Densities

end HTProof.Pairing.Defect.Intrinsic.Wall
end
