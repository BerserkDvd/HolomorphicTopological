module

public import HTProof.Uniform.DefectNames
public import HTProof.Uniform.LetterCounts

/-!
# Walls between two couplings of the bulk, for all sizes

Layer D, for statement D13 of `SPEC.md` with matrices as in section 8. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall
`ℂ^h × ℝ^t` is where the last coordinate vanishes. Let `g₀` and `g₁` be the uniform couplings of the bulk on the two
sides, with the same free fields, and `δ` a uniform coupling on the wall. Some fields have the kind `K`, for example the
momenta. The assumptions are:

* fields which do not have the kind `K` are not paired with each other,
* each term of `g₀` has at most one letter of the kind `K`, and the terms of `g₁ - g₀` and of `δ` have none.

So the couplings on the two sides differ only in terms without momenta, for example by a Chern–Simons term with another
level or by another superpotential. By `Wall.eta_difference` the vector field on the coupling of the wall is then

  `(-1)^(h+t) (g₁ - g₀)|_Y + η_Y(g₀, δ)`,

and both terms can be written in words.

* `restrictInteraction`: the restriction of an interaction in words to the wall. Its values are the restrictions of the
  values (`value_restrict`).
* `wallEta g₀ g₁ δ = (-1)^(h+t) (g₁ - g₀)|_Y + η_(Y,∞)(g₀, δ)`.
* `wallEta_ev`: for every finite set of indices and every even `ħ` its value is the vector field on the coupling of the
  wall between the values of `g₀` and `g₁`. `wallEta_value` is the same in a theory with other names of the entries.
* `wallSolution_iff`: the vector fields of `g₀` and of `g₁` and `wallEta g₀ g₁ δ` are zero if and only if the values
  define a wall between two theories for all finite sets of indices and all even `ħ`.
* `defectEta_common`: terms without momenta which are the same on both sides do not change `η_(Y,∞)(g₀, δ)`.

For arbitrary pairs of couplings of the bulk `η_Y` has further terms, with the difference at vertices in the bulk. These
are not treated here.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## The values -/

section Values

variable {ι A R I : Type} [Ring R] [Algebra ℂ R] {q : Types ι A} {H T : ℕ} {P : Parameters R} {K : ι → Prop} {d : ℕ}
  {τ : I → A} [Fintype I]

/-- The entries of the matrices of the fields which do not have the kind `K`. -/
def otherEntries (q : Types ι A) (τ : I → A) (K : ι → Prop) : Set (Entry q τ) := {x | ¬K x.1.1}

/-- The value of a uniform coupling with at most one letter of the kind `K` in each term has at most one such letter in
each term. -/
theorem value_near {G : PairingData ι H T} {y : Classes G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ fewCouplings G.odd q H P (fun _ => False) K 1 d) : value (G.matrices q τ) (Names.self G) P y ∈
      smallSpan (G.matrices q τ) P (Wall.wordsNear (otherEntries q τ K) H) := by
  obtain ⟨f, hf, rfl, h⟩ := exists_family_few le_rfl hy
  obtain ⟨-, h2⟩ := hf.expand (G.matrices q τ) (Names.self G)
  rw [f.value_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, fun a c ha hc => ?_, _, (h2 i).resolve_right ?_, rfl⟩
  · have h3 := Fintype.card_le_one_iff_subsingleton.mp (h i.1)
    exact congrArg Subtype.val (h3.elim ⟨a, not_not.mp ha⟩ ⟨c, not_not.mp hc⟩)
  · rintro h
    obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand (Names.self G) P).word i).pos⟩
    exact hx

/-- The value of a uniform coupling without letters of the kind `K` has no such letters. -/
theorem value_from {G : PairingData ι H T} {y : Classes G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ fewCouplings G.odd q H P (fun _ => False) K 0 d) : value (G.matrices q τ) (Names.self G) P y ∈
      smallSpan (G.matrices q τ) P (Wall.wordsFrom (otherEntries q τ K) H) := by
  obtain ⟨f, hf, rfl, h⟩ := exists_family_few (Nat.zero_le 1) hy
  obtain ⟨-, h2⟩ := hf.expand (G.matrices q τ) (Names.self G)
  rw [f.value_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, fun a ha => ?_, _, (h2 i).resolve_right ?_, rfl⟩
  · exact (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp (h i.1))).elim ⟨a, ha⟩
  · rintro h
    obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand (Names.self G) P).word i).pos⟩
    exact hx

end Values

/-! ## The restriction to the wall -/

section Restriction

variable {ι κ C I R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {q : Types ι C} {q' : Types κ C} {τ : I → C} [Fintype I]
  (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t) {P : Parameters R}

/-- **The restriction of an interaction in words to the wall.** Every letter is replaced by its restriction. -/
def restrictInteraction : Classes G.odd (h+0) →ₗ[ℂ] Classes (theory G.odd A 0).odd h :=
  mapInteraction (H := h) (odd := G.odd) (odd' := (theory G.odd A 0).odd) (fun i => .inl (i, 0)) fun _ => rfl

/-- The values of the restrictions are the restrictions of the values. -/
theorem value_restrict (y : Classes G.odd (h+0) ⊗[ℂ] Coeff C R) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) 0) (Names.defect G A) P
      ((restrictInteraction G A).rTensor _ y) = (Wall.restrictClass (G.matrices q τ) (A.matrices q' τ)).rTensor R
        (value (G.matrices q τ) (Names.self G) P y) := by
  refine value_mapInteraction (H := h) (T := t + 1) (T' := t) (q := q) (q' := defectTypes q q' 0) (odd := G.odd)
    (F := G.matrices q τ) (F' := theory (G.matrices q τ).odd (A.matrices q' τ) 0) (e := Names.self G)
    (e' := Names.defect G A) (Φ := restrictOp (G.matrices q τ) (A.matrices q' τ)) _ _
      (Wall.restrictClass_class (G.matrices q τ) (A.matrices q' τ)) (fun j p p' => ?_) P y
  by_cases h' : τ p = q.src j.1 ∧ τ p' = q.tgt j.1
  · refine (block_typed _ (q := defectTypes q q' 0) (j := mapLetter _ j) h').trans ?_
    refine Eq.trans ?_ (congrArg (restrictOp (G.matrices q τ) (A.matrices q' τ))
      (block_typed (Names.self G) h')).symm
    refine Eq.trans ?_ (restrictOp_jet (G.matrices q τ) (A.matrices q' τ) _ _).symm
    exact congrArg (fun b => jet (theory (G.matrices q τ).odd (A.matrices q' τ) 0).odd
      (.inl (⟨(j.1, p, p'), h'⟩, b)) j.2) (Subsingleton.elim _ _)
  · refine (block_zero _ (q := defectTypes q q' 0) (j := mapLetter _ j) h').trans ?_
    exact ((congrArg (restrictOp (G.matrices q τ) (A.matrices q' τ)) (block_zero (Names.self G) h')).trans
      (map_zero _)).symm

/-- The restrictions of uniform couplings are uniform couplings. -/
theorem restrict_mem {y : Classes G.odd (h+0) ⊗[ℂ] Coeff C R} {d : ℕ}
    (hy : y ∈ couplings G.odd q (h+0) P (fun _ => False) d) : (restrictInteraction G A).rTensor _ y ∈
      couplings (theory G.odd A 0).odd (defectTypes q q' 0) h P (fun _ => False) d :=
  mapInteraction_mem (H := h) (odd := G.odd) (odd' := (theory G.odd A 0).odd) (q := q) (q' := defectTypes q q' 0) _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => id) hy

end Restriction

/-! ## The vector field -/

section VectorField

variable {ι κ C R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {q : Types ι C} {q' : Types κ C}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t} {P : Parameters R} (hd : 0 < h+t) (hA : A.fields.Compatible)
  (hq : Opposite q G) (hq' : Opposite q' A)

/-- **The vector field on the coupling of a wall** between the two uniform couplings `g₀` and `g₁` of the bulk, whose
difference has no paired fields: `(-1)^(h+t) (g₁ - g₀)|_Y + η_(Y,∞)(g₀, δ)`. -/
def wallEta (g₀ g₁ : Space q G P (h+0+(t+1))) (δ : DefectSpace q q' G A P) :
    Space (defectTypes q q' 0) (theory G.odd A 0) P (h+t+1) :=
  ⟨(-1 : ℂ) ^ (h+t) • (restrictInteraction G A).rTensor _ (g₁.val - g₀.val) +
      (defectEta hd one_pos hA hq hq' g₀ δ).val,
    add_mem (Submodule.smul_mem _ _ (restrict_mem G A (sub_mem g₁.2 g₀.2))) (Subtype.property _)⟩

/-- An entry of a letter on the wall which is the restriction of an entry of the kind `K` has the kind `K`. -/
theorem wallKind_entry {I : Type} {τ : I → C} (K : ι → Prop) (x : Entry (defectTypes q q' 0) τ)
    {c : Entry q τ × (Fin 0 → ℕ)} (hx : labelEntry x = .inl c) (hc : K c.1.1.1) : wallKind K x.1.1 := by
  obtain ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ := x
  · obtain rfl := Sum.inl_injective hx
    exact hc
  · exact absurd hx Sum.inr_ne_inl

variable {K : ι → Prop} (hG : G.fields.Compatible) (hK : ∀ i j, ¬K i → ¬K j → G.pair i j = 0)
  {g₀ g₁ : Space q G P (h+0+(t+1))} {δ : DefectSpace q q' G A P}
  (h₀ : g₀.val ∈ fewCouplings G.odd q (h+0) P (fun _ => False) K 1 (h+0+(t+1)))
  (h₁ : g₁.val - g₀.val ∈ fewCouplings G.odd q (h+0) P (fun _ => False) K 0 (h+0+(t+1)))
  (h₂ : δ.val ∈ fewCouplings (theory G.odd A 0).odd (defectTypes q q' 0) h P (fun l => l.isLeft = true) (wallKind K) 0
    (h+t))

omit [Ring R] [Algebra ℂ R] in
include hK in
/-- The entries of unpaired fields are not paired. -/
theorem entries_unpaired {I : Type} (τ : I → C) : ∀ i ∈ otherEntries q τ K, ∀ j ∈ otherEntries q τ K,
    (G.matrices q τ).pair i j = 0 := fun i hi j hj => by
  change (if _ then G.pair i.1.1 j.1.1 else 0) = 0
  rw [hK _ _ hi hj, ite_self]

include h₂ in
/-- The value of the coupling of the wall contains only letters of the wall and restrictions of entries of fields which
do not have the kind `K`. -/
theorem lettersFrom_ev {I : Type} [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ) :
    LettersFrom (otherEntries q τ K) (δ.ev τ ħ he) := by
  obtain ⟨f, hf, hf', h5⟩ := exists_family_few (Nat.zero_le 1) h₂
  refine ⟨f.expand (Names.defect G A) (P.atLoop ħ he), ?_, fun k a c hc => ?_⟩
  · have h6 := TraceFamily.Good.presents (P := P.atLoop ħ he) hf τ
    rwa [hf'] at h6
  · refine fun hc' => (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp (h5 k.1))).false ⟨a, ?_⟩
    exact wallKind_entry K (entries (f.word k.1).closed k.2 a) hc hc'

include hG hK h₀ h₂

include h₁ in
/-- **D13 for matrices: the values.** Let the fields which do not have the kind `K` not be paired with each other. Let
every term of the coupling `g₀` of the bulk have at most one letter of the kind `K`, and let the terms of `g₁ - g₀` and
of `δ` have none. Then for every finite set `I` of indices and every even `ħ` the value of `wallEta g₀ g₁ δ` is the
vector field of the wall between the values of `g₀` and `g₁`. -/
theorem wallEta_ev {I : Type} [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ) :
    (wallEta hd hA hq hq' g₀ g₁ δ).evDefect τ ħ he = Wall.eta hd (g₀.ev τ ħ he) (g₁.ev τ ħ he) (δ.ev τ ħ he) := by
  have h5 := Wall.eta_difference (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd
    (entries_unpaired hK τ) (lettersFrom_ev h₂ τ ħ he)
    (g₀ := g₀.ev τ ħ he) (g₁ := g₁.ev τ ħ he) (value_near (P := P.atLoop ħ he) (τ := τ) h₀) (by
      have h6 := value_from (P := P.atLoop ħ he) (τ := τ) h₁
      rwa [map_sub] at h6)
  refine Subtype.ext (Eq.trans ?_ h5.symm)
  change value _ _ (P.atLoop ħ he) (_ + _) = _
  rw [map_add, map_smul, value_restrict, map_sub]
  exact congrArg₂ (· + ·) rfl (congrArg Subtype.val (defectEta_ev hd one_pos hA hq hq' g₀ δ τ ħ he))

/-- **Terms without paired fields in the bulk** which are the same on both sides of the wall do not change the vector
field on the coupling of the wall. -/
theorem defectEta_common {g : Space q G P (h+0+(t+1))}
    (h₁ : g.val - g₀.val ∈ fewCouplings G.odd q (h+0) P (fun _ => False) K 0 (h+0+(t+1))) :
    defectEta hd one_pos hA hq hq' g δ = defectEta hd one_pos hA hq hq' g₀ δ := by
  refine Space.ext_evDefect fun I _ τ ħ _ => ?_
  rw [defectEta_ev, defectEta_ev]
  refine Wall.eta_common (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd (entries_unpaired hK τ)
    (lettersFrom_ev h₂ τ _ (P.parity.commutes ħ)) (value_near (P := P.atNumber ħ) (τ := τ) h₀) ?_
  have h6 := value_from (P := P.atNumber ħ) (τ := τ) h₁
  rwa [map_sub] at h6

include h₁ in
/-- **D13 for matrices: the values in a theory with other names** `e` and `e'` of the matrix entries. -/
theorem wallEta_value {ν ω I : Type} [Fintype I] {τ : I → C} {F : PairingData ν (h+0) (t+1)} {B : PairingData ω h t}
    {e : Names q τ G.odd F.odd} {e' : Names q' τ A.odd B.odd} (hF : F.fields.Compatible) (hB : B.fields.Compatible)
    (he : e.Respects) (he' : e'.Respects) {ħ : R} (hħ : P.parity ħ = ħ)
    (g₀' g₁' : F.SpaceAt (P.atLoop ħ hħ) (h+0+(t+1))) (h₀' : g₀'.val = value F e (P.atLoop ħ hħ) g₀.val)
    (h₁' : g₁'.val = value F e (P.atLoop ħ hħ) g₁.val) (δ' : FiniteCoupling F B (P.atLoop ħ hħ))
    (hδ : δ'.val = value (theory F.odd B 0) (e.onDefect e') (P.atLoop ħ hħ) δ.val) :
    value (theory F.odd B 0) (e.onDefect e') (P.atLoop ħ hħ) (wallEta hd hA hq hq' g₀ g₁ δ).val =
      (Wall.eta hd g₀' g₁' δ').val := by
  rw [Names.wall_eta hd hG hF hA hB he he' hħ g₀ g₁ δ g₀' g₁' h₀' h₁' δ' hδ, value_onDefect]
  exact congrArg _ (congrArg Subtype.val (wallEta_ev hd hA hq hq' hG hK h₀ h₁ h₂ τ ħ hħ))

include h₁ in
/-- **D13 for matrices: theories for all sizes.** The vector fields of the two couplings of the bulk and of the wall are
zero if and only if the values of the couplings define a wall between two theories for all finite sets of indices and
all even `ħ`. -/
theorem wallSolution_iff : eta (dim_pos one_pos) hG hq g₀ = 0 ∧ eta (dim_pos one_pos) hG hq g₁ = 0 ∧
    wallEta hd hA hq hq' g₀ g₁ δ = 0 ↔ ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ),
      Wall.IsTheory (g₀.ev τ ħ he) (g₁.ev τ ħ he) (δ.ev τ ħ he) := by
  constructor
  · rintro ⟨e₀, e₁, e₂⟩ I _ τ ħ he
    refine (Wall.isTheory_iff (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd).mpr
      ⟨((solution_iff _ hG hq g₀).mp e₀ I τ ħ he).zero, ((solution_iff _ hG hq g₁).mp e₁ I τ ħ he).zero, ?_⟩
    rw [← wallEta_ev hd hA hq hq' hG hK h₀ h₁ h₂ τ ħ he, e₂]
    exact Subtype.ext (map_zero _)
  · intro h
    have h3 (I : Type) [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ) :=
      (Wall.isTheory_iff (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd).mp (h I τ ħ he)
    refine ⟨(solution_iff _ hG hq g₀).mpr fun I _ τ ħ he => Bulk.solve _ _ _ _ _ (h3 I τ ħ he).1,
      (solution_iff _ hG hq g₁).mpr fun I _ τ ħ he => Bulk.solve _ _ _ _ _ (h3 I τ ħ he).2.1, ?_⟩
    refine Space.ext_evDefect fun I _ τ ħ _ => ?_
    rw [wallEta_ev hd hA hq hq' hG hK h₀ h₁ h₂, (h3 I τ _ (P.parity.commutes ħ)).2.2]
    exact (Subtype.ext (map_zero _)).symm

end VectorField

end HTProof.Uniform
end
