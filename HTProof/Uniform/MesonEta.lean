module

public import HTProof.Uniform.EtaSquare
public import HTProof.Uniform.MesonCouplings
public import HTProof.Uniform.MesonMatching

/-!
# The vector field on uniform couplings with mesons

Layer D, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. The uniform
couplings with mesons over the parameters `P` are the space `MesonSpace q f G P d`. For a finite set of indices with one
index of the type `f` and for an even `ħ` the value of such a coupling `g` is `g.ev τ ħ he`, a coupling of the theory of
the matrix entries. The map `Φ` of `SPEC.md` is `Space.mesons f`, from the uniform couplings of `Eta.lean` onto those
with mesons.

* `Space.mesons_ev`: `Φ` does not change the values. `mesons_surjective`: it is surjective.
* `mesonEta_ev`, `mesonEta_unique`: the values of `mesonEta g` are the vector fields of the theories of the matrix
  entries, and it is the only map with these values.
* `mesonEta_mesons`: `η^f_∞(Φ(g)) = Φ(η_∞(g))`.
* `mesonEta_eq`: it is the sum over the graphs for every presentation by words which `Φ` maps to `g`, for example if the
  mesons of each term are joined to one closed word. For one graph see `toMesons_bracketTerm` in `MesonMatching.lean`.
* `mesonEta_square`: it squares to zero.
* `mesonSolution_iff`: it is zero at `g` if and only if the values of `g` are theories for all finite sets of indices
  with one index of the type `f` and all even `ħ`.
* `MesonSpace.ext_ev`: the values determine `g`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.OddExtension (Ext base coeff)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {f : A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι H T}
  {P : Parameters R}

/-! ## Uniform couplings with mesons -/

variable (q f G P) in
/-- **The uniform couplings with mesons** of the parity `d` over the parameters `P`, with coefficients in the
polynomials in the variable `ħ` and the `ν_a`, `a ≠ f`, over the ideal. For `d = H + T` this is the space `𝔤^f_∞(R)` of
`SPEC.md`. It does not depend on the loop parameter of `P`. -/
abbrev MesonSpace (d : ℕ) := ↥(mesonCouplings G.odd q f H P (fun _ => False) d)

variable (f) in
/-- **The map `Φ` of `SPEC.md`** on the uniform couplings of the bulk. -/
def Space.mesons {d : ℕ} : Space q G P d →ₗ[ℂ] MesonSpace q f G P d :=
  (toMesons q f).restrict fun _ hy => toMesons_mem hy

/-- **The map `Φ` is surjective.** -/
theorem mesons_surjective {d : ℕ} : Function.Surjective (Space.mesons f : Space q G P d →ₗ[ℂ] MesonSpace q f G P d) :=
  fun g => by
    obtain ⟨x, hx, h⟩ := exists_lift g.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

namespace MesonSpace

variable {d : ℕ} (g : MesonSpace q f G P d)

/-- A uniform coupling with mesons is the sum of a family of products of mesons and closed words. -/
theorem exists_family : ∃ F : TraceFamily q H (Coeff A R),
    F.Good G.odd P (fun _ => False) d ∧ F.Mesonic f ∧ F.sum G.odd = g.val := mem_mesonCouplings_iff.mp g.2

/-- A uniform coupling as in M2 which `Φ` maps to `g`. -/
def lift : Space q G P d := (mesons_surjective g).choose

theorem lift_mesons : g.lift.mesons f = g := (mesons_surjective g).choose_spec

/-- **The value** `ev_{I,ħ}(g)` for the finite set `I` of indices with the types `τ` and for an even `ħ`. It is a
coupling of the theory of the matrix entries. -/
def ev (τ : I → A) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) : (G.matrices q τ).SpaceAt (P.atLoop ħ he) d :=
  ⟨mesonValue f (G.matrices q τ) (Names.self G) (P.atLoop ħ he) (sizes τ) g.val,
    mesonValue_mem (P := P.atLoop ħ he) (G.matrices q τ) (Names.self G) (mesonCouplings_le g.2) _⟩

/-- The value for a complex loop parameter. -/
abbrev evNumber (τ : I → A) [Fintype I] (ħ : ℂ) : (G.matrices q τ).SpaceAt (P.atNumber ħ) d :=
  g.ev τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)

variable {g}

/-- **M5 with mesons: the values determine a uniform coupling.** It is enough to know them for complex `ħ ≠ 0` and for
the finite sets of indices with one index of the type `f`. -/
theorem ext_ev {g' : MesonSpace q f G P d} (h : ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), sizes τ f = 1 → ħ ≠ 0 →
    g.evNumber τ ħ = g'.evNumber τ ħ) : g = g' := by
  refine Subtype.ext (sub_eq_zero.mp (meson_eq_zero_of_values (sub_mem g.2 g'.2) fun I _ τ hτ =>
    ⟨_, T, G.matrices q τ, Names.self G, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ ħ hτ h0)

end MesonSpace

/-- **The map `Φ` does not change the values**, if there is one index of the type `f`. -/
theorem Space.mesons_ev {d : ℕ} (g : Space q G P d) (τ : I → A) [Fintype I] (hτ : sizes τ f = 1) (ħ : R)
    (he : P.parity ħ = ħ) : (g.mesons f).ev τ ħ he = g.ev τ ħ he :=
  Subtype.ext (mesonValue_toMesons (G.matrices q τ) (Names.self G) (P.atLoop ħ he) hτ g.2)

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **The vector field `η^f_∞`** on the uniform couplings with mesons: the image under `Φ` of the vector field at a
uniform coupling which `Φ` maps to `g`. By `mesonEta_mesons` it does not depend on the choice. -/
def mesonEta (g : MesonSpace q f G P (H + T)) : MesonSpace q f G P (H + T + 1) := (eta hd hG hq g.lift).mesons f

/-- **M2 with mesons: the values.** For every finite set `I` of indices with one index of the type `f` and every even
`ħ` the value of `η^f_∞(g)` is the vector field of the theory of the matrix entries at the value of `g`. -/
theorem mesonEta_ev (g : MesonSpace q f G P (H + T)) (τ : I → A) [Fintype I] (hτ : sizes τ f = 1) (ħ : R)
    (he : P.parity ħ = ħ) : (mesonEta hd hG hq g).ev τ ħ he = (G.matrices q τ).eta hd (matrices_compatible q τ hG)
      (Bulk.signed H T (P.atLoop ħ he)) (g.ev τ ħ he) := by
  rw [mesonEta, Space.mesons_ev _ τ hτ, eta_ev, ← Space.mesons_ev (f := f) _ τ hτ, g.lift_mesons]

/-- **M2 with mesons: uniqueness.** There is only one map with these values. It is enough to know them for complex
`ħ ≠ 0`. -/
theorem mesonEta_unique (η : MesonSpace q f G P (H + T) → MesonSpace q f G P (H + T + 1))
    (h : ∀ g (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), sizes τ f = 1 → ħ ≠ 0 → (η g).evNumber τ ħ =
      (G.matrices q τ).eta hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atNumber ħ)) (g.evNumber τ ħ)) :
    η = mesonEta hd hG hq :=
  funext fun g => MesonSpace.ext_ev fun I _ τ ħ hτ h0 =>
    (h g I τ ħ hτ h0).trans (mesonEta_ev hd hG hq g τ hτ (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm

/-- **The vector fields and the map `Φ`**: `η^f_∞(Φ(g)) = Φ(η_∞(g))`. -/
theorem mesonEta_mesons (g : Space q G P (H + T)) :
    mesonEta hd hG hq (g.mesons f) = (eta hd hG hq g).mesons f := MesonSpace.ext_ev fun I _ τ ħ hτ _ => by
  rw [MesonSpace.evNumber, mesonEta_ev hd hG hq _ τ hτ, Space.mesons_ev _ τ hτ, MesonSpace.evNumber,
    Space.mesons_ev _ τ hτ, eta_ev]

/-- **M2 with mesons: the sum over the graphs.** Let `F` be a family of products of closed words whose sum is mapped to
`g` by `Φ`, for example the family of a presentation of `g` in which the mesons of each term are joined to one closed
word (`TraceFamily.join`). Then `η^f_∞(g)` is the image under `Φ` of the sum over the graphs. For one graph see
`toMesons_bracketTerm`. -/
theorem mesonEta_eq (g : MesonSpace q f G P (H + T)) {F : TraceFamily q H (Coeff A R)}
    (hF : F.Good G.odd P (fun _ => False) (H + T)) (hg : toMesons q f (F.sum G.odd) = g.val) {N : ℕ}
    (hN : P.ideal ^ N = ⊥) : (mesonEta hd hG hq g).val = toMesons q f (F.eta G (loopSign (H + T)) N) := by
  let g' : Space q G P (H + T) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  have h : g'.mesons f = g := Subtype.ext hg
  rw [← h, mesonEta_mesons, ← eta_eq hd hG hq g' hF rfl hN]
  rfl

/-- **The values in a theory with other names**: a theory `F` in which the entries of the matrices have the names `e`.
-/
theorem mesonEta_value (g : MesonSpace q f G P (H + T)) {τ : I → A} [Fintype I] (hτ : sizes τ f = 1)
    {F : PairingData ν H T} (hF : F.fields.Compatible) (e : Names q τ G.odd F.odd) (he : e.Respects) {ħ : R}
    (hħ : P.parity ħ = ħ) (g' : F.SpaceAt (P.atLoop ħ hħ) (H + T))
    (hg : g'.val = mesonValue f F e (P.atLoop ħ hħ) (sizes τ) g.val) :
    mesonValue f F e (P.atLoop ħ hħ) (sizes τ) (mesonEta hd hG hq g).val =
      (F.eta hd hF ((P.atLoop ħ hħ).withLoop (loopSign (H + T))) g').val := by
  obtain ⟨K, hK, hK'⟩ := g.lift.exists_family
  have h1 : toMesons q f g.lift.val = g.val := congrArg Subtype.val g.lift_mesons
  have h2 : mesonValue f F e (P.atLoop ħ hħ) (sizes τ) (mesonEta hd hG hq g).val =
      value F e (P.atLoop ħ hħ) (eta hd hG hq g.lift).val :=
    mesonValue_toMesons F e _ hτ (eta hd hG hq g.lift).2
  rw [h2, eta_eq hd hG hq g.lift hK hK' P.nil]
  refine TraceFamily.Good.eta_value (P := P.atLoop ħ hħ) hd hq hK hF e he _ P.nil g' ?_
  rw [hg, hK', ← h1]
  exact mesonValue_toMesons F e _ hτ g.lift.2

/-- **M2 with mesons: theories for all sizes.** `η^f_∞(g) = 0` if and only if the value of `g` is a solution, that is,
defines a theory, for all finite sets of indices with one index of the type `f` and all even `ħ`. -/
theorem mesonSolution_iff (g : MesonSpace q f G P (H + T)) : mesonEta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : R) (he : P.parity ħ = ħ), sizes τ f = 1 →
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atLoop ħ he) (g.ev τ ħ he) := by
  constructor
  · intro h I _ τ ħ he hτ
    refine Bulk.solve _ hd _ _ _ (Eq.trans (mesonEta_ev hd hG hq g τ hτ ħ he).symm ?_)
    rw [h]
    exact Subtype.ext (map_zero _)
  · intro h
    refine MesonSpace.ext_ev fun I _ τ ħ hτ _ => ?_
    refine (mesonEta_ev hd hG hq g τ hτ _ (P.parity.commutes ħ)).trans
      ((h I τ _ (P.parity.commutes ħ) hτ).zero.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-- It is enough that the values are theories for complex `ħ ≠ 0`. -/
theorem mesonSolution_iff_complex (g : MesonSpace q f G P (H + T)) : mesonEta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), sizes τ f = 1 → ħ ≠ 0 →
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atNumber ħ) (g.evNumber τ ħ) := by
  refine ⟨fun h I _ τ ħ hτ _ => (mesonSolution_iff hd hG hq g).mp h I τ _ (P.parity.commutes ħ) hτ, fun h => ?_⟩
  refine MesonSpace.ext_ev fun I _ τ ħ hτ h0 => ?_
  refine (mesonEta_ev hd hG hq g τ hτ _ (P.parity.commutes ħ)).trans ((h I τ ħ hτ h0).zero.trans ?_)
  exact (Subtype.ext (map_zero _)).symm

/-! ## The square of the vector field -/

/-- **The coupling `g + θ z`** over the parameters with a new odd parameter `θ`, for uniform couplings with mesons. In
`θ z` the parameter is moved to the right, past `z`. -/
def MesonSpace.shift (g : MesonSpace q f G P (H + T)) (z : MesonSpace q f G P (H + T + 1)) :
    MesonSpace q f G P.extend (H + T) :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ g.val +
    (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      have h : toMesons q f (g.lift.shift z.lift).val = _ := map_add (toMesons q f) _ _
      rw [map_smul, toMesons_mapBy, toMesons_mapBy, show toMesons q f g.lift.val = g.val from
        congrArg Subtype.val g.lift_mesons, show toMesons q f z.lift.val = z.val from
          congrArg Subtype.val z.lift_mesons] at h
      rw [← h]
      exact toMesons_mem (g.lift.shift z.lift).2⟩

/-- The map `Φ` for the coupling `g + θ z`. -/
theorem Space.mesons_shift (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) :
    (g.shift z).mesons f = (g.mesons f).shift (z.mesons f) := Subtype.ext (by
  refine (map_add (toMesons q f) _ _).trans ?_
  rw [map_smul, toMesons_mapBy, toMesons_mapBy]
  rfl)

/-- **M2 with mesons: the vector field squares to zero.** The coefficient of `θ` in `η^f_∞(g + θ η^f_∞(g))` is zero. -/
theorem mesonEta_square (g : MesonSpace q f G P (H + T)) : (Coeff.mapBy (coeff P.parity)).lTensor _
    (mesonEta hd hG hq (g.shift (mesonEta hd hG hq g))).val = 0 := by
  have h : g.shift (mesonEta hd hG hq g) = (g.lift.shift (eta hd hG hq g.lift)).mesons f := by
    rw [Space.mesons_shift, g.lift_mesons]
    rfl
  rw [h, mesonEta_mesons]
  refine (toMesons_mapBy (q := q) (f := f) (coeff P.parity) _).symm.trans ?_
  exact (congrArg (toMesons q f) (eta_square hd hG hq g.lift)).trans (map_zero _)

end HTProof.Uniform
end
