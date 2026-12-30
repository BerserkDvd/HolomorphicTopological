module

public import HTProof.Uniform.MesonEta
public import HTProof.Uniform.SingletEta
public import HTProof.Uniform.SingletMesonCouplings

/-!
# The vector field on uniform couplings with singlets and mesons

Layer D, for statements M8 and M9 of `SPEC.md`, section 8, together. Let `o` and `f` be two types, `o ≠ f`, of each of
which there is exactly one index, and let no field have only one of its two types equal to `o`. The fields of the type
`o` are the singlets, and the closed words in which exactly one letter has rows of the type `f` are the mesons. The
uniform couplings are the space `SingletMesonSpace q o f G P d`. For a finite set of indices with one index of the type
`o` and one of the type `f` and for an even `κ` the value of such a coupling `g` is `g.ev τ κ hκ`, a coupling of the
theory of the matrix entries for the loop parameter `κ²`.

The map `Φ` of M9 on the uniform couplings with singlets of M8 (`SingletSpace.mesons`) is surjective and does not change
the values. So the theorems follow from those for `SingletEta.lean`, as those of `MesonEta.lean` from `Eta.lean`.

* `singletMesonEta_ev`, `singletMesonEta_unique`: the values of `singletMesonEta g` are the vector fields of the
  theories of the matrix entries, and it is the only map with these values.
* `singletMesonEta_mesons`: `η^(o,f)_∞(Φ(g)) = Φ(η^o_∞(g))`.
* `singletMesonEta_eq`: it is the sum over the graphs for every presentation by words which `Φ` maps to `g`. For one
  graph see `toMesons_bracketTerm`.
* `singletMesonSolution_iff`: it is zero at `g` if and only if the values of `g` are theories for all such sets of
  indices and all even `κ`.
* `singletMesonEta_square`: it squares to zero.
* `SingletMesonSpace.ext_ev`: the values determine `g`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.OddExtension (base coeff)
open Strings.Lines (sizes)

variable {ι A I : Type} {q : Types ι A} {o f : A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι H T}
  {P : Parameters R}

/-! ## Uniform couplings with singlets and mesons -/

variable (q o f G P) in
/-- **The uniform couplings with singlets and mesons** of the parity `d` over the parameters `P`. -/
abbrev SingletMesonSpace (d : ℕ) := ↥(singletMesonCouplings G.odd q o f H P (fun _ => False) d)

variable (hof : o ≠ f) {d : ℕ}

/-- **The map `Φ` of M9** on the uniform couplings with singlets. -/
def SingletSpace.mesons : SingletSpace q o G P d →ₗ[ℂ] SingletMesonSpace q o f G P d :=
  (toMesons q f).restrict fun _ hy => toMesons_singlets hof hy

/-- **The map `Φ` is surjective** on the couplings with singlets. -/
theorem singletMesons_surjective : Function.Surjective
    (SingletSpace.mesons hof : SingletSpace q o G P d →ₗ[ℂ] SingletMesonSpace q o f G P d) := fun g => by
  obtain ⟨x, hx, h⟩ := exists_singletLift hof g.2
  exact ⟨⟨x, hx⟩, Subtype.ext h⟩

namespace SingletMesonSpace

variable (g : SingletMesonSpace q o f G P d)

/-- A uniform coupling with singlets which `Φ` maps to `g`. -/
def lift : SingletSpace q o G P d := (singletMesons_surjective hof g).choose

theorem lift_mesons : (g.lift hof).mesons hof = g := (singletMesons_surjective hof g).choose_spec

/-- **The value** `ev_{I,κ}(g)` for the finite set `I` of indices with the types `τ` and for an even `κ`. It is a
coupling of the theory of the matrix entries for the loop parameter `κ²`. -/
def ev (τ : I → A) [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    (G.matrices q τ).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) d :=
  ⟨singletMesonValue o f (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) (sizes τ) g.val,
    singletMesonValue_mem _ _ (singletMesonCouplings_le g.2) _ hκ⟩

/-- The value for a complex number `κ`. -/
abbrev evNumber (τ : I → A) [Fintype I] (κ : ℂ) :
    (G.matrices q τ).SpaceAt (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) d :=
  g.ev τ (algebraMap ℂ R κ) (P.parity.commutes κ)

variable {g}

include hof in
/-- **M5 with singlets and mesons: the values determine a uniform coupling.** It is enough to know them for complex
`κ ≠ 0` and for the finite sets of indices with one index of the type `o` and one of the type `f`. -/
theorem ext_ev {g' : SingletMesonSpace q o f G P d} (h : ∀ (I : Type) [Fintype I] (τ : I → A) (κ : ℂ),
    sizes τ o = 1 → sizes τ f = 1 → κ ≠ 0 → g.evNumber τ κ = g'.evNumber τ κ) : g = g' := by
  refine Subtype.ext (sub_eq_zero.mp (singletMeson_eq_zero_of_values hof (sub_mem g.2 g'.2) fun I _ τ ho hf =>
    ⟨_, T, G.matrices q τ, Names.self G, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ κ ho hf h0)

end SingletMesonSpace

/-- **The map `Φ` does not change the values** of the couplings with singlets, if there is one index of the type
`f`. -/
theorem SingletSpace.mesons_ev (g : SingletSpace q o G P d) (τ : I → A) [Fintype I] (hf : sizes τ f = 1) (κ : R)
    (hκ : P.parity κ = κ) : (g.mesons hof).ev τ κ hκ = g.ev τ κ hκ :=
  Subtype.ext (singletMesonValue_toMesons hof hf (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) g.2)

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hs : SingletType q o)

/-- **The vector field** on the uniform couplings with singlets and mesons: the image under `Φ` of the vector field at a
uniform coupling with singlets which `Φ` maps to `g`. By `singletMesonEta_mesons` it does not depend on the choice. -/
def singletMesonEta (g : SingletMesonSpace q o f G P (H + T)) : SingletMesonSpace q o f G P (H + T + 1) :=
  (singletEta hd hG hq hs (g.lift hof)).mesons hof

/-- **M2 with singlets and mesons: the values.** For every finite set of indices with one index of the type `o` and one
of the type `f` and every even `κ` the value of the vector field at `g` is the vector field of the theory of the matrix
entries at the value of `g`, for the loop parameter `κ²`. -/
theorem singletMesonEta_ev (g : SingletMesonSpace q o f G P (H + T)) (τ : I → A) [Fintype I] (ho : sizes τ o = 1)
    (hf : sizes τ f = 1) (κ : R) (hκ : P.parity κ = κ) : (singletMesonEta hof hd hG hq hs g).ev τ κ hκ =
      (G.matrices q τ).eta hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atLoop (κ ^ 2) (P.parity_sq hκ)))
        (g.ev τ κ hκ) := by
  rw [singletMesonEta, SingletSpace.mesons_ev hof _ τ hf, singletEta_ev hd hG hq hs _ τ ho,
    ← SingletSpace.mesons_ev hof _ τ hf, g.lift_mesons]

/-- **M2 with singlets and mesons: uniqueness.** There is only one map with these values. It is enough to know them for
complex `κ ≠ 0`. -/
theorem singletMesonEta_unique (η : SingletMesonSpace q o f G P (H + T) → SingletMesonSpace q o f G P (H + T + 1))
    (h : ∀ g (I : Type) [Fintype I] (τ : I → A) (κ : ℂ), sizes τ o = 1 → sizes τ f = 1 → κ ≠ 0 →
      (η g).evNumber τ κ = (G.matrices q τ).eta hd (matrices_compatible q τ hG)
        (Bulk.signed H T (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ)))) (g.evNumber τ κ)) :
    η = singletMesonEta hof hd hG hq hs :=
  funext fun g => SingletMesonSpace.ext_ev hof fun I _ τ κ ho hf h0 => (h g I τ κ ho hf h0).trans
    (singletMesonEta_ev hof hd hG hq hs g τ ho hf (algebraMap ℂ R κ) (P.parity.commutes κ)).symm

/-- **The vector fields and the map `Φ`**: the vector field at `Φ(g)` is `Φ(η^o_∞(g))`. -/
theorem singletMesonEta_mesons (g : SingletSpace q o G P (H + T)) :
    singletMesonEta hof hd hG hq hs (g.mesons hof) = (singletEta hd hG hq hs g).mesons hof :=
  SingletMesonSpace.ext_ev hof fun I _ τ κ ho hf _ => by
    rw [SingletMesonSpace.evNumber, singletMesonEta_ev hof hd hG hq hs _ τ ho hf, SingletSpace.mesons_ev hof _ τ hf,
      SingletMesonSpace.evNumber, SingletSpace.mesons_ev hof _ τ hf, singletEta_ev hd hG hq hs _ τ ho]

include hof in
/-- The map `Φ` commutes with the value at `ν_o = 1`. -/
theorem toMesons_mapAtOne {odd : ι → Bool} {free : ι → Prop} {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ couplings odd q H P free d) : toMesons q f (mapAtOne o y) = mapAtOne o (toMesons q f y) := by
  obtain ⟨F, -, rfl⟩ := mem_couplings_iff.mp hy
  rw [F.toMesons_sum, TraceFamily.sum, map_sum, map_sum, TraceFamily.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ((F.word i).toMesons_class _).trans (congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  change _ = Coeff.atOne o (Coeff.loop _ * Coeff.fold f (F.coeff i))
  rw [map_mul, Coeff.atOne_loop, Coeff.atOne_fold_comm hof]
  rfl

/-- **M2 with singlets and mesons: the sum over the graphs.** Let `F` be a family of products of closed words whose sum
is mapped to `g` by `Φ`, for example the family of a presentation of `g` in which the mesons of each term are joined to
one closed word (`TraceFamily.join`). Then the vector field is the image under `Φ` of the sum over the graphs at
`ν_o = 1`. For one graph see `toMesons_bracketTerm`. -/
theorem singletMesonEta_eq (g : SingletMesonSpace q o f G P (H + T)) {F : TraceFamily q H (Coeff A R)}
    (hF : F.Good G.odd P (fun _ => False) (H + T)) (hg : toMesons q f (F.sum G.odd) = g.val) {N : ℕ}
    (hN : P.ideal ^ N = ⊥) : (singletMesonEta hof hd hG hq hs g).val =
      toMesons q f (mapAtOne o (F.eta G (loopSign (H + T)) N)) := by
  let x : Space q G P (H + T) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let y : Space q G P (H + T) := (g.lift hof).toSpace
  -- the images of `x` and `y` under `Φ` are equal, so also those of their vector fields
  have h1 : x.mesons f = y.mesons f := Subtype.ext (hg.trans (congrArg Subtype.val (g.lift_mesons hof)).symm)
  have h2 : toMesons q f (eta hd hG hq x).val = toMesons q f (eta hd hG hq y).val := congrArg Subtype.val
    ((mesonEta_mesons hd hG hq x).symm.trans ((congrArg _ h1).trans (mesonEta_mesons hd hG hq y)))
  change toMesons q f (mapAtOne o (eta hd hG hq y).val) = _
  rw [toMesons_mapAtOne hof (eta hd hG hq y).2, ← h2, ← toMesons_mapAtOne hof (eta hd hG hq x).2,
    eta_eq hd hG hq x hF rfl hN]

/-- **M2 with singlets and mesons: theories for all sizes.** The vector field is zero at `g` if and only if the value of
`g` is a solution, that is, defines a theory, for all finite sets of indices with one index of the type `o` and one of
the type `f` and all even `κ`. -/
theorem singletMesonSolution_iff (g : SingletMesonSpace q o f G P (H + T)) : singletMesonEta hof hd hG hq hs g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (κ : R) (hκ : P.parity κ = κ), sizes τ o = 1 → sizes τ f = 1 →
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
        (g.ev τ κ hκ) := by
  constructor
  · intro h I _ τ κ hκ ho hf
    refine Bulk.solve _ hd _ _ _ (Eq.trans (singletMesonEta_ev hof hd hG hq hs g τ ho hf κ hκ).symm ?_)
    rw [h]
    exact Subtype.ext (map_zero _)
  · intro h
    refine SingletMesonSpace.ext_ev hof fun I _ τ κ ho hf _ => ?_
    refine (singletMesonEta_ev hof hd hG hq hs g τ ho hf _ (P.parity.commutes κ)).trans
      ((h I τ _ (P.parity.commutes κ) ho hf).zero.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-! ## The square of the vector field -/

include hof in
/-- **The coupling `g + θ z`** with a new odd parameter `θ`, for uniform couplings with singlets and mesons. -/
def SingletMesonSpace.shift (g : SingletMesonSpace q o f G P (H + T)) (z : SingletMesonSpace q o f G P (H + T + 1)) :
    SingletMesonSpace q o f G P.extend (H + T) :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ g.val +
    (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      have h : toMesons q f ((g.lift hof).shift (z.lift hof)).val = _ := map_add (toMesons q f) _ _
      rw [map_smul, toMesons_mapBy, toMesons_mapBy, show toMesons q f (g.lift hof).toSpace.val = g.val from
        congrArg Subtype.val (g.lift_mesons hof), show toMesons q f (z.lift hof).toSpace.val = z.val from
          congrArg Subtype.val (z.lift_mesons hof)] at h
      rw [← h]
      exact toMesons_singlets hof ((g.lift hof).shift (z.lift hof)).2⟩

/-- The map `Φ` for the coupling `g + θ z`. -/
theorem SingletSpace.mesons_shift (g : SingletSpace q o G P (H + T)) (z : SingletSpace q o G P (H + T + 1)) :
    (g.shift z).mesons hof = (g.mesons hof).shift hof (z.mesons hof) := Subtype.ext (by
  refine (map_add (toMesons q f) _ _).trans ?_
  rw [map_smul, toMesons_mapBy, toMesons_mapBy]
  rfl)

/-- **M2 with singlets and mesons: the vector field squares to zero.** The coefficient of `θ` in the vector field at
`g + θ z`, where `z` is the vector field at `g`, is zero. -/
theorem singletMesonEta_square (g : SingletMesonSpace q o f G P (H + T)) : (Coeff.mapBy (coeff P.parity)).lTensor _
    (singletMesonEta hof hd hG hq hs (g.shift hof (singletMesonEta hof hd hG hq hs g))).val = 0 := by
  have h : g.shift hof (singletMesonEta hof hd hG hq hs g) =
      ((g.lift hof).shift (singletEta hd hG hq hs (g.lift hof))).mesons hof := by
    rw [SingletSpace.mesons_shift, g.lift_mesons]
    rfl
  rw [h, singletMesonEta_mesons]
  refine (toMesons_mapBy (q := q) (f := f) (coeff P.parity) _).symm.trans ?_
  exact (congrArg (toMesons q f) (singletEta_square hd hG hq hs (g.lift hof))).trans (map_zero _)

end HTProof.Uniform
end
