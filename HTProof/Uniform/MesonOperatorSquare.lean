module

public import HTProof.Uniform.MesonOperators

/-!
# The square of the operator on local operators with mesons

Layer D, for statement M4 (c) of `SPEC.md`, section 8, with the mesons of M9. Let `g` be a uniform coupling with mesons
and `Q^f = mesonDifferential g` its operator on the local operators with mesons.

* `mesonDifferential_square`: if `η^f_∞(g) = 0`, that is, for a theory with mesons for all sizes of the matrices, the
  operator `Q^f` squares to zero, with nothing divided out.
* `mesonVariation_lift`: `Q^f` is the operator of the theories of the matrix entries, for all finite sets of indices
  with one index of the type `f` and all even `ħ`.

Let `Q` be the operator of a uniform coupling `h` with `Φ(h) = g`. Then `Q^f(Φ(y)) = Φ(Q(y))`, but the vector field at
`h` need not be zero. So one needs `Φ(Q(Q(O))) = 0` for the case that only `Φ(η_∞(h))` is zero
(`toMesonOperators_square`). It follows from the vector field in second order (`exists_second`), because the square of
`η^f_∞` is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (degree)
open Strings.Lines (sizes)
open OddExtension (base coeff)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {f : A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι H T}
  {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-! ## The square -/

/-- **The vector field in second order in the theory with one more field** `s` without pairing: the identity of
`exists_second` for a product `O` of closed words of the given theory. -/
theorem exists_second_added (a : A) (g : Space q G P (H + T)) (O : TraceWord q H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) :
    ∃ (z : Space (addType q a) (addField G) P.extend (H + T))
      (Y : Space (addType q a) (addField G) P.extend (H + T + 1)),
        (eta hd (addField_compatible hG) (addField_opposite hq a) z).val =
          (Coeff.mapBy (base P.parity).toLinearMap).lTensor _ ((liftInteraction G).rTensor _ (eta hd hG hq g).val) +
            Y.val ∧
        (Coeff.mapBy (coeff P.extend.parity)).lTensor _
          (eta hd (addField_compatible hG) (addField_opposite hq a) (z.shift Y)).val =
            (Coeff.mapBy (timesTheta P)).lTensor _ ((smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c).lTensor _
              (withCoefficients (localDifferential hd hG hq g)
                (localDifferential hd hG hq g (O.operator G.odd))))) := by
  obtain ⟨F, hF, hg⟩ := g.exists_family
  have hF' : (F.lift a).Good (addField G).odd P (fun _ => False) (H + T) := hF
  let g₀ : Space (addType q a) (addField G) P (H + T) := ⟨_, mem_couplings_iff.mpr ⟨_, hF', rfl⟩⟩
  obtain ⟨z, Y, -, -, h3, h4⟩ := exists_second hd (addField_compatible hG) (addField_opposite hq a) (g := g₀)
    (s := none) rfl rfl (fun j => ⟨rfl, by cases j <;> rfl⟩) hF' rfl (fun _ _ => Option.some_ne_none _)
      (O := liftWord a O) (fun _ => Option.some_ne_none _) h1 h2
  refine ⟨z, Y, by rw [h3, eta_lift hd hG hq a hF hg rfl], h4.trans ?_⟩
  refine congrArg _ ?_
  have hO : O.operator G.odd ∈ localOperators q H G.odd := Submodule.subset_span (.inr ⟨O, rfl⟩)
  rw [liftWord_operator G a, localDifferential_lift hd hG hq a hF hg rfl hO,
    withCoefficients_lift hd hG hq a hF hg rfl (localDifferential_mem_localOperators hd hG hq hO), smear_apply,
    smearAdded, LinearMap.rTensor_comp, LinearMap.rTensor_comp, lTensor_rTensor, lTensor_rTensor, lTensor_rTensor]
  rfl

/-- The operator of a uniform coupling maps local operators with coefficients to local operators with coefficients. -/
theorem withCoefficients_mem_operatorsWith (g : Space q G P (H + T)) {y : Words G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ operatorsWith G.odd q H R) :
    withCoefficients (localDifferential hd hG hq g) y ∈ operatorsWith G.odd q H R := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add]; exact add_mem hy hy'
  | tmul v c =>
    rw [LinearMap.rTensor_tmul, withCoefficients_tmul]
    exact lTensor_mem_operatorsWith _ (localDifferential_mem_localOperators hd hG hq v.2)

/-- The interaction `∫ Q(Q(O)) [s] c` in mesons is zero, if `Φ(η_∞(g)) = 0`. The parities of the product `O` of closed
words and of the coefficient `c` add up to `H + T + 1`. -/
theorem toMesons_smear_square (g : Space q G P (H + T)) (h0 : toMesons q f (eta hd hG hq g).val = 0)
    (O : TraceWord q H) {t : ℕ} {c : Coeff A R} (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1))
    (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) : toMesons (addType q f) f ((smearAdded G).rTensor _
      ((LinearMap.mulRight ℂ c).lTensor _ (withCoefficients (localDifferential hd hG hq g)
        (localDifferential hd hG hq g (O.operator G.odd))))) = 0 := by
  let hG' := addField_compatible hG
  let hq' := addField_opposite hq f
  obtain ⟨z, Y, h3, h4⟩ := exists_second_added hd hG hq f g O h1 h2
  -- in mesons the vector field at `z` is `Y`
  have h5 : (eta hd hG' hq' z).mesons f = Y.mesons f := Subtype.ext (by
    change toMesons (addType q f) f (eta hd hG' hq' z).val = toMesons (addType q f) f Y.val
    rw [h3, map_add, toMesons_mapBy, toMesons_lift f (eta hd hG hq g), h0, map_zero, map_zero, zero_add])
  -- the square of the vector field in mesons is zero
  have h6 := mesonEta_square (P := P.extend) hd hG' hq' (z.mesons f)
  have h7 : (z.mesons f).shift (mesonEta hd hG' hq' (z.mesons f)) = (z.shift Y).mesons f := by
    rw [mesonEta_mesons, h5, Space.mesons_shift]
  rw [h7, mesonEta_mesons] at h6
  have h8 : toMesons (addType q f) f ((Coeff.mapBy (coeff P.extend.parity)).lTensor _
      (eta hd hG' hq' (z.shift Y)).val) = 0 := (toMesons_mapBy _ _).trans h6
  rw [h4, toMesons_mapBy] at h8
  exact timesTheta_injective P h8

/-- **The square of `Q` in mesons.** If `Φ(η_∞(g)) = 0` for a uniform coupling `g`, then `Φ(Q(Q(O))) = 0` for every
product `O` of closed words. -/
theorem toMesonOperators_square (g : Space q G P (H + T)) (h0 : toMesons q f (eta hd hG hq g).val = 0)
    (O : TraceWord q H) : toMesonOperators q f (withCoefficients (localDifferential hd hG hq g)
      (localDifferential hd hG hq g (O.operator G.odd))) = 0 := by
  obtain ⟨t, u, h1, h2, h3, h4⟩ := exists_factor (A := A) P (O.degree G.odd) (H + T + 1)
  -- the coupling over the parameters with a new odd parameter
  let β := base P.parity
  let g₁ := g.shift 0
  have hβ : g₁.val = (Coeff.mapAlg A β).toLinearMap.lTensor _ g.val := by
    change _ + _ • (Coeff.mapBy (timesTheta P)).lTensor _ 0 = _
    rw [map_zero, smul_zero, add_zero]
    rfl
  have hp (r : R) : P.extend.parity (β r) = β (P.parity r) := OddExtension.parity_base P.parity r
  have hi (r : R) (hr : r ∈ P.ideal) : β r ∈ P.extend.ideal := by
    change OddExtension.body P.parity (β r) ∈ P.ideal
    rwa [OddExtension.body_base]
  have hO : O.operator G.odd ∈ localOperators q H G.odd := Submodule.subset_span (.inr ⟨O, rfl⟩)
  have hQ := localDifferential_mem_localOperators hd hG hq (g := g) hO
  have h5 : toMesons q f (eta hd hG hq g₁).val = 0 := by
    rw [eta_change β hp hi hd hG hq (g := g) (g' := g₁) hβ]
    exact (toMesons_mapBy β.toLinearMap _).trans (by rw [h0, map_zero])
  have h6 := toMesonOperators_eq_zero (lTensor_mem_operatorsWith _ (withCoefficients_mem_operatorsWith hd hG hq g₁
    (localDifferential_mem_localOperators hd hG hq hO)))
      (toMesons_smear_square hd hG hq g₁ h5 O h1 (h2 1 (map_one _)))
  -- the operators of both couplings
  have h7 {y : Words G.odd H ⊗[ℂ] Coeff A R} (hy : y ∈ operatorsWith G.odd q H R) :
      (LinearMap.mulRight ℂ (Coeff.mapBy u 1)).lTensor _ (withCoefficients (localDifferential hd hG hq g₁)
        ((Coeff.mapAlg A β).toLinearMap.lTensor _ y)) =
          (Coeff.mapBy u).lTensor _ (withCoefficients (localDifferential hd hG hq g) y) := by
    obtain ⟨y, rfl⟩ := hy
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul v b =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, withCoefficients_tmul, withCoefficients_tmul,
        Submodule.subtype_apply, localDifferential_change β hp hi hd hG hq (g := g) (g' := g₁) hβ v.2]
      generalize localDifferential hd hG hq g _ = m
      induction m using TensorProduct.inductionOn with
      | add m m' hm hm' => simp only [map_add, hm, hm']
      | tmul w e =>
        refine congrArg (w ⊗ₜ[ℂ] ·) ?_
        change Coeff.base A P e * Coeff.base A P b * Coeff.mapBy u 1 = Coeff.mapBy u (e * b)
        rw [← map_mul, ← h3, mul_one]
  rw [localDifferential_change β hp hi hd hG hq (g := g) (g' := g₁) hβ hO, h7 hQ, cutOperators_mapBy] at h6
  exact h4 h6

variable {hd hG hq} in
/-- **M4 (c) with mesons: the operator `Q^f` squares to zero at a zero of the vector field.** Let `g` be a uniform
coupling with mesons and `η^f_∞(g) = 0`, that is, a theory for all sizes of the matrices. Then `Q^f(Q^f(x)) = 0` for
every local operator `x` with mesons, with nothing divided out. Here `Q^f(y c) = Q^f(y) c` for coefficients `c`. -/
theorem mesonDifferential_square {g : MesonSpace q f G P (H + T)} (h0 : mesonEta hd hG hq g = 0)
    {x : Words G.odd H} (hx : x ∈ mesonOperators G.odd q f H) :
    withCoefficients (mesonDifferential hd hG hq g) (mesonDifferential hd hG hq g x) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul z x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  | mem x hx =>
    rcases hx with rfl | ⟨O, -, rfl⟩
    · rw [mesonDifferential_one, map_zero]
    · have h1 := mesonDifferential_mesons (f := f) hd hG hq g.lift (localDifferential_mem_localOperators hd hG hq
        (g := g.lift) (Submodule.subset_span (.inr ⟨O.join f, rfl⟩)))
      rw [g.lift_mesons, ← mesonDifferential_lift] at h1
      exact h1.trans (toMesonOperators_square hd hG hq g.lift (congrArg Subtype.val h0) (O.join f))

/-! ## The theories of the matrix entries -/

section Values

variable {I : Type} [Fintype I] (τ : I → A) (hτ : sizes τ f = 1) (ħ : R) (he : P.parity ħ = ħ)
include hτ

/-- **The linear part and the values.** For every finite set of indices with one index of the type `f` and every even
`ħ` the value of the coefficient of `θ` in `η^f_∞(g + θ z)` is the coefficient of `θ` in the vector field of the theory
of the matrix entries at `ev(g) + θ ev(z)`. -/
theorem mesonValue_coeff_eta (g : MesonSpace q f G P (H + T)) (z : MesonSpace q f G P (H + T + 1)) :
    mesonValue f (G.matrices q τ) (Names.self G) (P.atLoop ħ he) (sizes τ)
      ((Coeff.mapBy (coeff P.parity)).lTensor _ (mesonEta hd hG hq (g.shift z)).val) =
        (G.matrices q τ).variation hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atLoop ħ he))
          (g.ev τ ħ he) (z.ev τ ħ he) := by
  have h1 : g.shift z = (g.lift.shift z.lift).mesons f := by rw [Space.mesons_shift, g.lift_mesons, z.lift_mesons]
  have h2 {d : ℕ} (g : MesonSpace q f G P d) : g.ev τ ħ he = g.lift.ev τ ħ he := by
    rw [← Space.mesons_ev (f := f) _ τ hτ, g.lift_mesons]
  rw [h1, mesonEta_mesons, h2 g, h2 z, ← value_coeff_eta_shift hd hG hq]
  obtain ⟨F, -, hF⟩ := (eta hd hG hq (g.lift.shift z.lift)).exists_family
  have h3 : (F.map (Coeff.mapBy (coeff P.parity))).sum G.odd =
      (Coeff.mapBy (coeff P.parity)).lTensor _ (eta hd hG hq (g.lift.shift z.lift)).val := by
    rw [← hF]
    exact F.sum_map _
  have h4 := TraceFamily.mesonValue_toMesons (G.matrices q τ) (Names.self G) (P.atLoop ħ he) hτ
    (F.map (Coeff.mapBy (coeff P.parity)))
  rw [h3, toMesons_mapBy] at h4
  exact h4

/-- **M4 (c) with mesons: `Q^f` is the operator of the theory for all sizes of the matrices.** To any theory let an even
field `s` without pairing be added, whose rows and columns have a type `a ≠ f`. Let `I` be a finite set of indices with
one index of the type `f`, and let `ħ` be even. In the theory of the matrix entries the coefficient of `θ` in the vector
field at `ev(g) + θ ev(∫ O [s] c)` is `(-1)^(H+T+1)` times the value of `∫ Q^f(O) [s] c`. Here `O` is a product of
mesons and closed words of the given theory, `g'` is its coupling `g` in the theory with the field `s`, and
`z = ∫ O [s] c`. -/
theorem mesonVariation_lift {a : A} (ha : a ≠ f) {g : MesonSpace q f G P (H + T)}
    {g' : MesonSpace (addType q a) f (addField G) P (H + T)} (hg' : g'.val = (liftInteraction G).rTensor _ g.val)
    {O : TraceWord q H} (hO : O.Mesonic f) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    (h3 : Coeff.atOne f c = c) {z : MesonSpace (addType q a) f (addField G) P (H + T + 1)}
    (hz : z.val = smearAdded G (O.operator G.odd) ⊗ₜ[ℂ] c) :
    ((addField G).matrices (addType q a) τ).variation hd
        (matrices_compatible (addType q a) τ (addField_compatible hG)) (Bulk.signed H T (P.atLoop ħ he))
        (g'.ev τ ħ he) (z.ev τ ħ he) =
      mesonValue f ((addField G).matrices (addType q a) τ) (Names.self (addField G)) (P.atLoop ħ he) (sizes τ)
        ((-1 : ℂ) ^ (H + T + 1) • (smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c).lTensor _
          (mesonDifferential hd hG hq g (O.operator G.odd)))) := by
  rw [← mesonValue_coeff_eta hd (addField_compatible hG) (addField_opposite hq a) τ hτ ħ he g' z]
  exact congrArg _ (coeff_mesonEta_lift hd hG hq ha hO h1 h2 h3 (by rw [← hg', ← hz]; rfl))

end Values

end HTProof.Uniform
end
