module

public import HTProof.Uniform.EtaSquare

/-!
# Uniform couplings at special values of the `ν_a`

Layers F and D, for statements M4 (c) and M8 of `SPEC.md`, section 8. Let `w` be a homomorphism of the algebra of the
polynomials in `ħ²` and the `ν_a` to itself with `w² = w`. The example for M8 is the value at `ν_o = 1`. It acts on the
coefficients of the uniform couplings (`Coeff.specialize w`, `Space.specialize w`) and commutes with the maps of the
parameters.

* `specialize_eta`: the image of `η_∞(g)` under `w` depends only on the image of `g`.
* `specialize_eta_square`: so the image of the vector field under `w` squares to zero, too.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (degree)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {H T d : ℕ} {R S V : Type} [Ring R] [Algebra ℂ R] [Ring S]
  [Algebra ℂ S] [AddCommGroup V] [Module ℂ V] (w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ)

/-! ## Coefficients -/

namespace Coeff

/-- **The action of a homomorphism `w` of the polynomials** in `ħ²` and the `ν_a` on the coefficients. -/
def specialize : Coeff A R →ₐ[ℂ] Coeff A R := Algebra.TensorProduct.map w (AlgHom.id ℂ R)

theorem specialize_tmul (f : MvPolynomial (Option A) ℂ) (r : R) :
    specialize w (f ⊗ₜ[ℂ] r : Coeff A R) = w f ⊗ₜ[ℂ] r := Algebra.TensorProduct.map_tmul _ _ _ _

theorem specialize_mapBy (u : R →ₗ[ℂ] S) (c : Coeff A R) : specialize w (mapBy u c) = mapBy u (specialize w c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => rw [mapBy_tmul, specialize_tmul, specialize_tmul, mapBy_tmul]

variable (P : Parameters R)

theorem parity_specialize (c : Coeff A R) : parity A P (specialize w c) = specialize w (parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => rw [specialize_tmul, parity_tmul, parity_tmul, specialize_tmul]

theorem specialize_mem_ideal {c : Coeff A R} (hc : c ∈ ideal A P) : specialize w c ∈ ideal A P := by
  obtain ⟨x, rfl⟩ := hc
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r => rw [LinearMap.lTensor_tmul, specialize_tmul]; exact tmul_mem_ideal P _ r.2

variable {w} in
theorem specialize_specialize (hw : ∀ f, w (w f) = w f) (c : Coeff A R) :
    specialize w (specialize w c) = specialize w c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => rw [specialize_tmul, specialize_tmul, hw]

end Coeff

/-- The action of `w` on elements with coefficients in the polynomials. -/
abbrev specializeBy : V ⊗[ℂ] Coeff A R →ₗ[ℂ] V ⊗[ℂ] Coeff A R := (Coeff.specialize w).toLinearMap.lTensor V

theorem specializeBy_id (y : V ⊗[ℂ] Coeff A R) : specializeBy (AlgHom.id ℂ _) y = y := by
  have h : (Coeff.specialize (AlgHom.id ℂ _)).toLinearMap = (LinearMap.id : Coeff A R →ₗ[ℂ] Coeff A R) :=
    TensorProduct.ext' fun _ _ => rfl
  rw [specializeBy, h, LinearMap.lTensor_id, LinearMap.id_apply]

theorem specializeBy_mapBy (u : R →ₗ[ℂ] S) (y : V ⊗[ℂ] Coeff A R) :
    specializeBy w ((Coeff.mapBy u).lTensor V y) = (Coeff.mapBy u).lTensor V (specializeBy w y) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.specialize_mapBy w u c)) y

variable {w} in
theorem specializeBy_specializeBy (hw : ∀ f, w (w f) = w f) (y : V ⊗[ℂ] Coeff A R) :
    specializeBy w (specializeBy w y) = specializeBy w y := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.specialize_specialize hw c)) y

/-! ## Couplings -/

variable {P : Parameters R} {free : ι → Prop}

theorem TraceFamily.Good.specialize {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) :
    (f.map (Coeff.specialize w)).Good odd P free d := fun i => by
  obtain ⟨h1, h2, h3⟩ := hf i
  refine ⟨h1, ?_, h3.imp_left (Coeff.specialize_mem_ideal w P)⟩
  change Coeff.parity A P (Coeff.specialize w (f.coeff i)) = _ • Coeff.specialize w (f.coeff i)
  rw [Coeff.parity_specialize, h2, map_smul]
  rfl

theorem specializeBy_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P free d) :
    specializeBy w y ∈ couplings odd q H P free d := by
  obtain ⟨f, hf, rfl⟩ := mem_couplings_iff.mp hy
  exact mem_couplings_iff.mpr ⟨_, hf.specialize w, f.sum_map (Coeff.specialize w).toLinearMap⟩

variable {G : PairingData ι H T}

/-- **The image of a uniform coupling under `w`.** -/
def Space.specialize (g : Space q G P d) : Space q G P d := ⟨specializeBy w g.val, specializeBy_mem w g.2⟩

theorem Space.specialize_shift (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) :
    (g.shift z).specialize w = (g.specialize w).shift (z.specialize w) := Subtype.ext (by
  change specializeBy w (_ + _ • _) = (Coeff.mapBy _).lTensor _ (specializeBy w g.val) +
    _ • (Coeff.mapBy _).lTensor _ (specializeBy w z.val)
  rw [map_add, map_smul, specializeBy_mapBy, specializeBy_mapBy])

variable {w} (hw : ∀ f, w (w f) = w f)
include hw

/-- For the image of a bracket only the images of the coefficients matter. -/
theorem specialize_bracket (ε : ℂ) {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) :
    specializeBy w (bracket G ε x t (Coeff.specialize w ∘ c)) = specializeBy w (bracket G ε x t c) := by
  rw [bracket, bracket, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bracketTerm, bracketTerm, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_mul, map_mul, collect_map, collect_map]
  exact congrArg (fun c => _ ⊗ₜ[ℂ] (_ * collect _ _ c _)) (funext fun v => Coeff.specialize_specialize hw (c v))

theorem TraceFamily.specialize_eta (f : TraceFamily q H (Coeff A R)) (ε : ℂ) (N : ℕ) :
    specializeBy w ((f.map (Coeff.specialize w)).eta G ε N) = specializeBy w (f.eta G ε N) := by
  rw [TraceFamily.eta, TraceFamily.eta, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, map_sum, map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => specialize_bracket hw ε (f.word ∘ u) _ (f.coeff ∘ u))

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **The image of the vector field under `w`** depends only on the image of the coupling. -/
theorem specialize_eta (g : Space q G P (H + T)) :
    (eta hd hG hq (g.specialize w)).specialize w = (eta hd hG hq g).specialize w := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  refine Subtype.ext ?_
  change specializeBy w (eta hd hG hq (g.specialize w)).val = specializeBy w (eta hd hG hq g).val
  rw [eta_eq hd hG hq g hf hg P.nil, eta_eq hd hG hq (g.specialize w) (hf.specialize w)
    ((f.sum_map (Coeff.specialize w).toLinearMap).trans (congrArg _ hg)) P.nil, f.specialize_eta hw]

/-- **The image of the vector field under `w` squares to zero.** The image of the coefficient of `θ` in
`η_∞(g + θ w(η_∞(g)))` is zero. -/
theorem specialize_eta_square (g : Space q G P (H + T)) : specializeBy w ((Coeff.mapBy (coeff P.parity)).lTensor _
    (eta hd hG hq (g.shift ((eta hd hG hq g).specialize w))).val) = 0 := by
  have h1 : (g.shift ((eta hd hG hq g).specialize w)).specialize w = (g.shift (eta hd hG hq g)).specialize w := by
    rw [Space.specialize_shift, Space.specialize_shift]
    exact congrArg (g.specialize w).shift (Subtype.ext (specializeBy_specializeBy hw _))
  have h2 : (eta hd hG hq (g.shift ((eta hd hG hq g).specialize w))).specialize w =
      (eta hd hG hq (g.shift (eta hd hG hq g))).specialize w := by
    rw [← specialize_eta hw hd hG hq (g.shift ((eta hd hG hq g).specialize w)), h1, specialize_eta hw]
  have h3 : specializeBy w (eta hd hG hq (g.shift ((eta hd hG hq g).specialize w))).val =
      specializeBy w (eta hd hG hq (g.shift (eta hd hG hq g))).val := congrArg Subtype.val h2
  rw [specializeBy_mapBy, h3, ← specializeBy_mapBy, eta_square, map_zero]

end HTProof.Uniform
end
