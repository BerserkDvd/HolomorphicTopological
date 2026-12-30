module

public import HTProof.Uniform.MesonDefectEta
public import HTProof.Uniform.SingletDefectEta
public import HTProof.Uniform.SingletMesonEta

/-!
# The vector field on the coupling of a defect with singlets and mesons

Layer D, for statements M8 and M9 of `SPEC.md`, section 8, together, with one defect as in M6. Let `o` and `f` be two
types, `o ≠ f`, of each of which there is exactly one index, for the fields of the bulk and of the defect, and let no
field have only one of its two types equal to `o`. For example the fields of the bulk have no indices, and there are
matrices and fundamental fields on the defect. The uniform couplings on the defect are the space
`SingletMesonDefectSpace q q' o f G A P`. As in D12 the products with only letters of the bulk fields can have arbitrary
coefficients. If there is only one word, a singlet, its coefficient has no constant term.

The theorems follow from those of `SingletDefectEta.lean` by the map `Φ` of M9 (`SingletDefectSpace.mesons`), which is
surjective and does not change the values.

* `singletMesonDefectEta_ev`, `singletMesonDefectEta_unique`: the values of `singletMesonDefectEta g δ` are the vector
  fields on the coupling of the defect in the theories of the matrix entries, for the loop parameter `κ²`, and it is the
  only map with these values.
* `singletMesonDefectEta_mesons`: the vector field at `(Φ(g), Φ(δ))` is `Φ(η^o_(Y,∞)(g, δ))`.
* `singletMesonDefectEta_eq`: it is the sum over the graphs for every presentation by words which `Φ` maps to `g` and
  `δ`. For one graph with vertices of both kinds see `toMesons_defectTerm`.
* `singletMesonDefectSolution_iff`: both vector fields are zero at `(g, δ)` if and only if the values are theories with
  a defect for all finite sets of indices with one index of the type `o` and one of the type `f`, and all even `κ`.
* `singletMesonDefectEta_square`: the vector field on pairs squares to zero.
* `SingletMesonDefectSpace.ext_ev`: the values determine `δ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Pairing.OddExtension (base coeff)
open Strings.Lines (sizes)

variable {ι κ C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {o f : C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## Uniform couplings on the defect with singlets and mesons -/

variable (q q' o f G A P) in
/-- **The uniform couplings on the defect with singlets and mesons.** They have the parity `h + t`. The products with
only letters of the bulk fields can have arbitrary coefficients, as in D12. If there is only one word, a singlet, its
coefficient has no constant term. -/
abbrev SingletMesonDefectSpace :=
  ↥(singletMesonCouplings (theory G.odd A r).odd (defectTypes q q' r) o f h P (fun l => l.isLeft = true) (h+t))

variable (hof : o ≠ f)

/-- **The map `Φ` of M9** on the uniform couplings with singlets of the defect. -/
def SingletDefectSpace.mesons : SingletDefectSpace q q' o G A P →ₗ[ℂ] SingletMesonDefectSpace q q' o f G A P :=
  (toMesons (defectTypes q q' r) f).restrict fun _ hy => toMesons_singlets hof hy

/-- **The map `Φ` is surjective** on the couplings with singlets of the defect. -/
theorem singletDefectMesons_surjective : Function.Surjective
    (SingletDefectSpace.mesons hof : SingletDefectSpace q q' o G A P →ₗ[ℂ] SingletMesonDefectSpace q q' o f G A P) :=
  fun δ => by
    obtain ⟨x, hx, h⟩ := exists_singletLift hof δ.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

namespace SingletMesonDefectSpace

variable (δ : SingletMesonDefectSpace q q' o f G A P)

/-- A uniform coupling with singlets on the defect which `Φ` maps to `δ`. -/
def lift : SingletDefectSpace q q' o G A P := (singletDefectMesons_surjective hof δ).choose

theorem lift_mesons : (δ.lift hof).mesons hof = δ := (singletDefectMesons_surjective hof δ).choose_spec

/-- **The value of a uniform coupling with singlets and mesons on the defect** for the finite set `I` of indices with
the types `τ` and an even `κ`. It is a coupling on the defect of the theory of the matrix entries for the loop
parameter `κ²`. -/
def ev (τ : I → C) [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ)) :=
  ⟨singletMesonValue o f (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.evenCentral κ hκ)
    (sizes τ) δ.val, by
      obtain ⟨F, hF, hF'⟩ := mem_couplings_iff.mp (singletMesonCouplings_le δ.2)
      obtain ⟨h1, h2⟩ := hF.expand_singletMeson (o := o) (f := f) (theory (G.matrices q τ).odd (A.matrices q' τ) r)
        (Names.defect G A) (sizes τ) hκ (P.parity_sq hκ)
      refine ⟨_, h1, fun i => (h2 i).imp_right fun h3 s => ?_, ?_⟩
      · obtain ⟨⟨⟨l, p, p'⟩, h4⟩, h5, h6⟩ := h3 s
        rw [h6]
        obtain ⟨j, rfl⟩ := Sum.isLeft_iff.mp h5
        rfl
      · rw [← hF', F.singletMesonValue_sum]⟩

/-- The value for a complex number `κ`. -/
abbrev evNumber (τ : I → C) [Fintype I] (κ : ℂ) : FiniteCoupling (G.matrices q τ) (A.matrices q' τ)
    (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) :=
  δ.ev τ (algebraMap ℂ R κ) (P.parity.commutes κ)

variable {δ}

include hof in
/-- **M5 on the defect with singlets and mesons: the values determine a uniform coupling.** It is enough to know them
for complex `κ ≠ 0` and for the finite sets of indices with one index of the type `o` and one of the type `f`. -/
theorem ext_ev {δ' : SingletMesonDefectSpace q q' o f G A P} (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ),
    sizes τ o = 1 → sizes τ f = 1 → κ ≠ 0 → δ.evNumber τ κ = δ'.evNumber τ κ) : δ = δ' := by
  refine Subtype.ext (sub_eq_zero.mp (singletMeson_eq_zero_of_values hof (sub_mem δ.2 δ'.2) fun I _ τ ho hf =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ κ ho hf h0)

end SingletMesonDefectSpace

/-- The value of an interaction with singlets and mesons on the defect with coefficients in the ideal. -/
def SingletMesonSpace.evDefect {d : ℕ} (z : SingletMesonSpace (defectTypes q q' r) o f (theory G.odd A r) P d)
    (τ : I → C) [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    (theory (G.matrices q τ).odd (A.matrices q' τ) r).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) d :=
  ⟨singletMesonValue o f _ (Names.defect G A) (P.evenCentral κ hκ) (sizes τ) z.val,
    singletMesonValue_mem _ (Names.defect G A) (singletMesonCouplings_le z.2) _ hκ⟩

include hof in
/-- The values determine an interaction with singlets and mesons on the defect with coefficients in the ideal. -/
theorem SingletMesonSpace.ext_evDefect {d : ℕ}
    {z z' : SingletMesonSpace (defectTypes q q' r) o f (theory G.odd A r) P d}
    (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ), sizes τ o = 1 → sizes τ f = 1 → κ ≠ 0 →
      z.evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ) = z'.evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ)) :
    z = z' := by
  refine Subtype.ext (sub_eq_zero.mp (singletMeson_eq_zero_of_values hof (sub_mem z.2 z'.2) fun I _ τ ho hf =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ κ ho hf h0)

section Values

variable (τ : I → C) [Fintype I] (hf : sizes τ f = 1) (κ : R) (hκ : P.parity κ = κ)
include hf

/-- **The map `Φ` does not change the values** of the couplings with singlets of the defect, if there is one index of
the type `f`. -/
theorem SingletDefectSpace.mesons_ev (δ : SingletDefectSpace q q' o G A P) :
    (δ.mesons hof).ev τ κ hκ = δ.ev τ κ hκ :=
  Subtype.ext (singletMesonValue_toMesons hof hf _ (Names.defect G A) (P.evenCentral κ hκ) δ.2)

/-- The map `Φ` does not change the values of the interactions with singlets on the defect with coefficients in the
ideal. -/
theorem SingletSpace.mesons_evDefect {d : ℕ} (z : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P d) :
    (z.mesons hof).evDefect τ κ hκ = z.evDefect τ κ hκ :=
  Subtype.ext (singletMesonValue_toMesons hof hf _ (Names.defect G A) (P.evenCentral κ hκ) z.2)

end Values

/-! ## The vector field -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)
  (hs : SingletType q o) (hs' : SingletType q' o)

/-- **The vector field on the coupling of the defect** with singlets and mesons: the image under `Φ` of the vector field
at uniform couplings with singlets which `Φ` maps to `g` and `δ`. By `singletMesonDefectEta_mesons` it does not depend
on the choice. -/
def singletMesonDefectEta (g : SingletMesonSpace q o f G P (h+r+(t+s))) (δ : SingletMesonDefectSpace q q' o f G A P) :
    SingletMesonSpace (defectTypes q q' r) o f (theory G.odd A r) P (h+t+1) :=
  (singletDefectEta hd hc hA hq hq' hs hs' (g.lift hof) (δ.lift hof)).mesons hof

/-- **M6 with singlets and mesons: the values.** For every finite set of indices with one index of the type `o` and one
of the type `f` and every even `κ` the value of the vector field at `(g, δ)` is the vector field on the coupling of the
defect for the values of `g` and `δ` in the theory of the matrix entries, for the loop parameter `κ²`. -/
theorem singletMesonDefectEta_ev (g : SingletMesonSpace q o f G P (h+r+(t+s)))
    (δ : SingletMesonDefectSpace q q' o f G A P) (τ : I → C) [Fintype I] (ho : sizes τ o = 1) (hf : sizes τ f = 1)
    (κ : R) (hκ : P.parity κ = κ) :
    (singletMesonDefectEta hof hd hc hA hq hq' hs hs' g δ).evDefect τ κ hκ =
      Defect.defectEta (G.matrices q τ) (A.matrices q' τ) hd hc (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
        (δ.ev τ κ hκ) := by
  rw [singletMesonDefectEta, SingletSpace.mesons_evDefect hof τ hf, singletDefectEta_ev hd hc hA hq hq' hs hs' _ _ τ ho,
    ← SingletSpace.mesons_ev hof _ τ hf, g.lift_mesons, ← SingletDefectSpace.mesons_ev hof τ hf, δ.lift_mesons]

/-- **M6 with singlets and mesons: uniqueness.** There is only one map with these values. It is enough to know them for
complex `κ ≠ 0`. -/
theorem singletMesonDefectEta_unique (η : SingletMesonSpace q o f G P (h+r+(t+s)) →
      SingletMesonDefectSpace q q' o f G A P → SingletMesonSpace (defectTypes q q' r) o f (theory G.odd A r) P (h+t+1))
    (hη : ∀ g δ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ), sizes τ o = 1 → sizes τ f = 1 → κ ≠ 0 →
      (η g δ).evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ) = Defect.defectEta (G.matrices q τ) (A.matrices q' τ)
        hd hc (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) (g.evNumber τ κ)
          (δ.evNumber τ κ)) : η = singletMesonDefectEta hof hd hc hA hq hq' hs hs' :=
  funext fun g => funext fun δ => SingletMesonSpace.ext_evDefect hof fun I _ τ κ ho hf h0 =>
    (hη g δ I τ κ ho hf h0).trans (singletMesonDefectEta_ev hof hd hc hA hq hq' hs hs' g δ τ ho hf (algebraMap ℂ R κ)
      (P.parity.commutes κ)).symm

/-- **The vector fields and the map `Φ`**: the vector field at `(Φ(g), Φ(δ))` is `Φ(η^o_(Y,∞)(g, δ))`. -/
theorem singletMesonDefectEta_mesons (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) :
    singletMesonDefectEta hof hd hc hA hq hq' hs hs' (g.mesons hof) (δ.mesons hof) =
      (singletDefectEta hd hc hA hq hq' hs hs' g δ).mesons hof :=
  SingletMesonSpace.ext_evDefect hof fun I _ τ κ ho hf _ => by
    rw [singletMesonDefectEta_ev hof hd hc hA hq hq' hs hs' _ _ τ ho hf, SingletSpace.mesons_evDefect hof τ hf,
      SingletSpace.mesons_ev hof _ τ hf, SingletDefectSpace.mesons_ev hof τ hf,
      singletDefectEta_ev hd hc hA hq hq' hs hs' _ _ τ ho]

/-- **M6 with singlets and mesons: the sum over the graphs.** Let `F` and `F'` be families of products of closed words
whose sums are mapped to `g` and `δ` by `Φ`, for example those in which the mesons of each term are joined to one closed
word (`TraceFamily.join`). Then the vector field is the image under `Φ` of the sum over the graphs of section 7 at
`ν_o = 1`. -/
theorem singletMesonDefectEta_eq (g : SingletMesonSpace q o f G P (h+r+(t+s)))
    (δ : SingletMesonDefectSpace q q' o f G A P) {F : TraceFamily q (h+r) (Coeff C R)}
    (hF : F.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : toMesons q f (F.sum G.odd) = g.val)
    {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hF' : F'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : toMesons (defectTypes q q' r) f (F'.sum (theory G.odd A r).odd) = δ.val) {N : ℕ}
    (hN : F.vertexBound P ≤ N) : (singletMesonDefectEta hof hd hc hA hq hq' hs hs' g δ).val =
      toMesons (defectTypes q q' r) f (mapAtOne o (F.defectEta G A F' N)) := by
  let x : Space q G P (h+r+(t+s)) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let x' : DefectSpace q q' G A P := ⟨F'.sum (theory G.odd A r).odd, mem_couplings_iff.mpr ⟨F', hF', rfl⟩⟩
  let y : Space q G P (h+r+(t+s)) := (g.lift hof).toSpace
  let y' : DefectSpace q q' G A P := (δ.lift hof).toSpace
  -- the images of `(x, x')` and `(y, y')` under `Φ` are equal, so also those of their vector fields
  have h1 : x.mesons f = y.mesons f := Subtype.ext (hg.trans (congrArg Subtype.val (g.lift_mesons hof)).symm)
  have h2 : x'.mesons f = y'.mesons f := Subtype.ext (hδ.trans (congrArg Subtype.val (δ.lift_mesons hof)).symm)
  have h3 : (defectEta hd hc hA hq hq' x x').mesons f = (defectEta hd hc hA hq hq' y y').mesons f := by
    rw [← mesonDefectEta_mesons, ← mesonDefectEta_mesons, h1, h2]
  have h4 : toMesons (defectTypes q q' r) f (defectEta hd hc hA hq hq' x x').val =
      toMesons (defectTypes q q' r) f (defectEta hd hc hA hq hq' y y').val := congrArg Subtype.val h3
  change toMesons (defectTypes q q' r) f (mapAtOne o (defectEta hd hc hA hq hq' y y').val) = _
  rw [toMesons_mapAtOne hof (defectEta hd hc hA hq hq' y y').2, ← h4,
    ← toMesons_mapAtOne hof (defectEta hd hc hA hq hq' x x').2, defectEta_eq hd hc hA hq hq' x x' hF rfl hF' rfl hN]

variable (hG : G.fields.Compatible)

/-- **M6 with singlets and mesons: theories with a defect for all sizes.** Both vector fields are zero at `(g, δ)` if
and only if the values of `g` and `δ` are a solution, that is, define a theory with a defect, for all finite sets of
indices with one index of the type `o` and one of the type `f` and all even `κ`. -/
theorem singletMesonDefectSolution_iff (g : SingletMesonSpace q o f G P (h+r+(t+s)))
    (δ : SingletMesonDefectSpace q q' o f G A P) : singletMesonEta hof (Defect.dim_pos hc) hG hq hs g = 0 ∧
      singletMesonDefectEta hof hd hc hA hq hq' hs hs' g δ = 0 ↔
        ∀ (I : Type) [Fintype I] (τ : I → C) (κ : R) (hκ : P.parity κ = κ), sizes τ o = 1 → sizes τ f = 1 →
          Defect.Solution (G.matrices q τ) (A.matrices q' τ) hd hc (matrices_compatible q τ hG)
            (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ) (δ.ev τ κ hκ) := by
  constructor
  · rintro ⟨h1, h2⟩ I _ τ κ hκ ho hf
    refine ⟨((singletMesonSolution_iff hof _ hG hq hs g).mp h1 I τ κ hκ ho hf).zero,
      (singletMesonDefectEta_ev hof hd hc hA hq hq' hs hs' g δ τ ho hf κ hκ).symm.trans ?_⟩
    rw [h2]
    exact Subtype.ext (map_zero _)
  · intro h1
    refine ⟨(singletMesonSolution_iff hof _ hG hq hs g).mpr fun I _ τ κ hκ ho hf =>
      Bulk.solve _ _ _ _ _ (h1 I τ κ hκ ho hf).bulk, ?_⟩
    refine SingletMesonSpace.ext_evDefect hof fun I _ τ κ ho hf _ => ?_
    refine (singletMesonDefectEta_ev hof hd hc hA hq hq' hs hs' g δ τ ho hf _ (P.parity.commutes κ)).trans
      ((h1 I τ _ (P.parity.commutes κ) ho hf).defect.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-! ## The square of the vector field -/

include hof in
/-- **The coupling `δ + θ z`** on the defect with a new odd parameter `θ`, with singlets and mesons. -/
def SingletMesonDefectSpace.shift (δ : SingletMesonDefectSpace q q' o f G A P)
    (z : SingletMesonSpace (defectTypes q q' r) o f (theory G.odd A r) P (h+t+1)) :
    SingletMesonDefectSpace q q' o f G A P.extend :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ δ.val +
    (-1 : ℂ) ^ (h+t+1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      have h1 : toMesons (defectTypes q q' r) f ((δ.lift hof).shift (z.lift hof)).val = _ :=
        map_add (toMesons (defectTypes q q' r) f) _ _
      rw [map_smul, toMesons_mapBy, toMesons_mapBy, show toMesons (defectTypes q q' r) f (δ.lift hof).toSpace.val =
        δ.val from congrArg Subtype.val (δ.lift_mesons hof), show toMesons (defectTypes q q' r) f
          (z.lift hof).toSpace.val = z.val from congrArg Subtype.val (z.lift_mesons hof)] at h1
      rw [← h1]
      exact toMesons_singlets hof ((δ.lift hof).shift (z.lift hof)).2⟩

/-- The map `Φ` for the coupling `δ + θ z`. -/
theorem SingletDefectSpace.mesons_shift (δ : SingletDefectSpace q q' o G A P)
    (z : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P (h+t+1)) :
    (δ.shift z).mesons hof = (δ.mesons hof).shift hof (z.mesons hof) := Subtype.ext (by
  refine (map_add (toMesons (defectTypes q q' r) f) _ _).trans ?_
  rw [map_smul, toMesons_mapBy, toMesons_mapBy]
  rfl)

/-- **M6 with singlets and mesons: the vector field on pairs squares to zero.** Let `(z, z')` be the vector field at
`(g, δ)`. The coefficient of `θ` in the vector field on the coupling of the defect at `(g + θ z, δ + θ z')` is zero. The
coefficient of `θ` in that of the bulk at `g + θ z` is zero by `singletMesonEta_square`. -/
theorem singletMesonDefectEta_square (g : SingletMesonSpace q o f G P (h+r+(t+s)))
    (δ : SingletMesonDefectSpace q q' o f G A P) : (Coeff.mapBy (coeff P.parity)).lTensor _
      (singletMesonDefectEta hof hd hc hA hq hq' hs hs'
        (g.shift hof (singletMesonEta hof (Defect.dim_pos hc) hG hq hs g))
          (δ.shift hof (singletMesonDefectEta hof hd hc hA hq hq' hs hs' g δ))).val = 0 := by
  have h1 : g.shift hof (singletMesonEta hof (Defect.dim_pos hc) hG hq hs g) =
      ((g.lift hof).shift (singletEta (Defect.dim_pos hc) hG hq hs (g.lift hof))).mesons hof := by
    rw [SingletSpace.mesons_shift, g.lift_mesons]
    rfl
  have h2 : δ.shift hof (singletMesonDefectEta hof hd hc hA hq hq' hs hs' g δ) =
      ((δ.lift hof).shift (singletDefectEta hd hc hA hq hq' hs hs' (g.lift hof) (δ.lift hof))).mesons hof := by
    rw [SingletDefectSpace.mesons_shift, δ.lift_mesons]
    rfl
  rw [h1, h2, singletMesonDefectEta_mesons]
  refine (toMesons_mapBy (q := defectTypes q q' r) (f := f) (coeff P.parity) _).symm.trans ?_
  exact (congrArg (toMesons (defectTypes q q' r) f) (singletDefectEta_square hd hc hA hq hq' hs hs' hG (g.lift hof)
    (δ.lift hof))).trans (map_zero _)

end HTProof.Uniform
end
