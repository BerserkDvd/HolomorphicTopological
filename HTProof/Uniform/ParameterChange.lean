module

public import HTProof.Uniform.LocalDifferential

/-!
# The vector field and the operator for other parameters

Layers F and D, for statement M4 (c) of `SPEC.md`, section 8. Let `u` be a homomorphism of the parameters which
respects the parities and the ideals. The vector field `η_∞` and the operator `Q` on local operators commute with `u`
(`eta_change`, `localDifferential_change`).

Two cases are used. One is the inclusion of the parameters in those with a new odd parameter `θ`. The other one is the
map `a + b θ ↦ a` (`bodyHom`). An element whose part without `θ` is zero is a multiple of `θ` (`eq_timesTheta`), and in
a product with a multiple of `θ` only the part without `θ` of the other factor counts (`mulRight_theta`). The value of
the vector field at `g + θ z` is `η_∞(g)` plus the multiple of `θ` which is computed in `LocalDifferential.lean`
(`eta_shift`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open Pairing.OddExtension (Ext)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R R' : Type} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R'] {H T : ℕ}

/-! ## A change of the parameters -/

section Change

variable (A) in
/-- A homomorphism of the parameters, for polynomials with coefficients in the parameters. -/
def Coeff.mapAlg (u : R →ₐ[ℂ] R') : Coeff A R →ₐ[ℂ] Coeff A R' := Algebra.TensorProduct.map (AlgHom.id ℂ _) u

variable (u : R →ₐ[ℂ] R')

theorem Coeff.mapAlg_apply (c : Coeff A R) : Coeff.mapAlg A u c = Coeff.mapBy u.toLinearMap c := rfl

variable {G : PairingData ι H T} (ε : ℂ)

/-- The weights of the surfaces do not contain parameters. -/
theorem tupleSurface_map {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x))) :
    Coeff.mapAlg A u (tupleSurface x p R) = tupleSurface x p R' := congrArg (_ ⊗ₜ[ℂ] ·) (map_one u)

/-- The terms of the operator for other parameters. -/
theorem operatorTerm_map {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    (Coeff.mapAlg A u).toLinearMap.lTensor _ (operatorTerm G ε x t c p) =
      operatorTerm G ε x t (Coeff.mapAlg A u ∘ c) p := by
  rw [operatorTerm, operatorTerm, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_mul, tupleSurface_map,
    collect_map]

/-- The terms of the brackets for other parameters. -/
theorem bracketTerm_map {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    (Coeff.mapAlg A u).toLinearMap.lTensor _ (bracketTerm G ε x t c p) =
      bracketTerm G ε x t (Coeff.mapAlg A u ∘ c) p := by
  rw [bracketTerm, bracketTerm, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_mul, tupleSurface_map,
    collect_map]

/-- The sum over the graphs with a local operator for other parameters. -/
theorem TraceFamily.localOperator_map (f : TraceFamily q H (Coeff A R)) (N : ℕ) (O : TraceWord q H) :
    (Coeff.mapAlg A u).toLinearMap.lTensor _ (f.localOperator G ε N O) =
      (f.map (Coeff.mapAlg A u)).localOperator G ε N O := by
  rw [TraceFamily.localOperator, TraceFamily.localOperator, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => (operatorTerm_map u ε _ _ _ p).trans ?_
  rw [final_comp, map_one]
  rfl

/-- The sum over the graphs of the vector field for other parameters. -/
theorem TraceFamily.eta_map (f : TraceFamily q H (Coeff A R)) (N : ℕ) :
    (Coeff.mapAlg A u).toLinearMap.lTensor _ (f.eta G ε N) = (f.map (Coeff.mapAlg A u)).eta G ε N := by
  rw [TraceFamily.eta, TraceFamily.eta, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [bracket, map_sum]
  exact Finset.sum_congr rfl fun p _ => bracketTerm_map u ε _ _ _ p

variable {P : Parameters R} {P' : Parameters R'} (hp : ∀ r, P'.parity (u r) = u (P.parity r))
  (hi : ∀ r ∈ P.ideal, u r ∈ P'.ideal)
include hp hi

/-- The parities and the coefficients of a coupling for other parameters. -/
theorem TraceFamily.Good.map {odd : ι → Bool} {free : ι → Prop} {d : ℕ} {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good odd P free d) : (f.map (Coeff.mapAlg A u)).Good odd P' free d := fun i => by
  obtain ⟨h1, h2, h3⟩ := hf i
  refine ⟨h1, ?_, h3.imp_left ?_⟩
  · have h (c : Coeff A R) : Coeff.parity A P' (Coeff.mapAlg A u c) = Coeff.mapAlg A u (Coeff.parity A P c) := by
      induction c using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul f r => exact congrArg (f ⊗ₜ[ℂ] ·) (hp r)
    change Coeff.parity A P' (Coeff.mapAlg A u (f.coeff i)) = _ • Coeff.mapAlg A u (f.coeff i)
    rw [h, h2, map_smul]
    rfl
  · rintro ⟨x, hx⟩
    change Coeff.mapAlg A u (f.coeff i) ∈ _
    rw [← hx]
    clear hx
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul f r => exact Coeff.tmul_mem_ideal P' f (hi _ r.2)

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) {g : Space q G P (H + T)}
  {g' : Space q G P' (H + T)} (hg : g'.val = (Coeff.mapAlg A u).toLinearMap.lTensor _ g.val)
include hg

/-- **The vector field commutes with a change of the parameters.** -/
theorem eta_change : (eta hd hG hq g').val = (Coeff.mapAlg A u).toLinearMap.lTensor _ (eta hd hG hq g).val := by
  obtain ⟨f, hf, h1⟩ := g.exists_family
  let N := max P.bound P'.bound
  rw [eta_eq hd hG hq g hf h1 (P.nil_of_le (le_max_left _ _) : P.ideal ^ N = ⊥), TraceFamily.eta_map]
  exact eta_eq hd hG hq g' (hf.map u hp hi) (by rw [hg, ← h1]; exact f.sum_map _)
    (P'.nil_of_le (le_max_right _ _) : P'.ideal ^ N = ⊥)

/-- **The operator `Q` commutes with a change of the parameters.** -/
theorem localDifferential_change {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    localDifferential hd hG hq g' x = (Coeff.mapAlg A u).toLinearMap.lTensor _ (localDifferential hd hG hq g x) := by
  obtain ⟨f, hf, h1⟩ := g.exists_family
  let N := max P.bound P'.bound
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul z x _ hx => simp only [map_smul, hx]
  | mem x h =>
    rcases h with rfl | ⟨O, rfl⟩
    · rw [localDifferential_one, localDifferential_one, map_zero]
    · rw [localDifferential_operator hd hG hq g hf h1 (P.nil_of_le (le_max_left _ _) : P.ideal ^ N = ⊥),
        TraceFamily.localOperator_map]
      exact localDifferential_operator hd hG hq g' (hf.map u hp hi) (by rw [hg, ← h1]; exact f.sum_map _)
        (P'.nil_of_le (le_max_right _ _) : P'.ideal ^ N = ⊥) O

end Change

/-! ## The part without the odd parameter -/

section Body

variable (P : Parameters R)

/-- The part `a` of `a + b θ` as a homomorphism. -/
def bodyHom : Ext P.parity →ₐ[ℂ] R :=
  AlgHom.ofLinearMap (OddExtension.body P.parity) (OddExtension.body_one P.parity) (OddExtension.body_mul P.parity)

theorem bodyHom_parity (r : Ext P.parity) : P.parity (bodyHom P r) = bodyHom P (P.extend.parity r) :=
  (OddExtension.body_parity P.parity r).symm

theorem bodyHom_mem (r : Ext P.parity) (hr : r ∈ P.extend.ideal) : bodyHom P r ∈ P.ideal := hr

namespace Coeff

theorem body_base (c : Coeff A R) : mapAlg A (bodyHom P) (base A P c) = c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => exact congrArg (f ⊗ₜ[ℂ] ·) (OddExtension.body_base P.parity r)

theorem body_theta (c : Coeff A (Ext P.parity)) : mapAlg A (bodyHom P) (c * theta A P) = 0 := by
  rw [map_mul]
  have h : mapAlg A (bodyHom P) (theta A P) = 0 := by
    refine (congrArg (1 ⊗ₜ[ℂ] ·) ?_).trans (tmul_zero _ _)
    change OddExtension.body P.parity (OddExtension.gen P.parity) = 0
    rw [← OddExtension.pair_gen, OddExtension.body_pair]
  rw [h, mul_zero]

/-- An element is the sum of its part without `θ` and a multiple of `θ`. -/
theorem decompose (c : Coeff A (Ext P.parity)) :
    base A P (mapAlg A (bodyHom P) c) + mapBy (timesTheta P) (mapBy (OddExtension.coeff P.parity) c) = c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  | tmul f r =>
    refine (tmul_add f _ _).symm.trans (congrArg (f ⊗ₜ[ℂ] ·) ?_)
    have h1 (b : R) : OddExtension.body P.parity (timesTheta P b) = 0 := by
      change OddExtension.body P.parity (OddExtension.base P.parity b * OddExtension.gen P.parity) = 0
      rw [OddExtension.body_mul, ← OddExtension.pair_gen, OddExtension.body_pair, mul_zero]
    have h2 (b : R) : OddExtension.coeff P.parity (timesTheta P b) = b := by
      change OddExtension.coeff P.parity (OddExtension.base P.parity b * OddExtension.gen P.parity) = b
      rw [OddExtension.coeff_mul, OddExtension.coeff_base, zero_mul, add_zero, OddExtension.body_base,
        ← OddExtension.pair_gen, OddExtension.coeff_pair, mul_one]
    refine OddExtension.ext_pair P.parity ?_ ?_
    · rw [map_add, h1, add_zero]
      exact OddExtension.body_base P.parity _
    · rw [map_add, h2]
      exact (congrArg (· + _) (OddExtension.coeff_base P.parity _)).trans (zero_add _)

/-- In a product with a multiple of `θ` only the part without `θ` counts. -/
theorem mul_theta (y : Coeff A (Ext P.parity)) (b : Coeff A R) :
    y * mapBy (timesTheta P) b = mapBy (timesTheta P) (mapAlg A (bodyHom P) y * b) := by
  nth_rw 1 [← decompose P y]
  rw [mapBy_timesTheta, mapBy_timesTheta, mapBy_timesTheta, add_mul, map_mul, mul_assoc (base A P _) (theta A P),
    ← mul_assoc (theta A P), theta_mul, mul_assoc (base A P (parity A P b)), ← pow_two, theta_sq, mul_zero, mul_zero,
    add_zero, mul_assoc]

end Coeff

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem body_lTensor_base (y : V ⊗[ℂ] Coeff A R) : (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor V
    ((Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor V y) = y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c => exact congrArg (v ⊗ₜ[ℂ] ·) (Coeff.body_base P c)

theorem body_lTensor_theta (y : V ⊗[ℂ] Coeff A R) : (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor V
    ((Coeff.mapBy (timesTheta P)).lTensor V y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul v c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Coeff.mapBy_timesTheta, AlgHom.toLinearMap_apply,
      Coeff.body_theta, tmul_zero]

/-- A multiple of `θ` which is zero has the coefficient zero. -/
theorem timesTheta_injective {y : V ⊗[ℂ] Coeff A R} (h : (Coeff.mapBy (timesTheta P)).lTensor V y = 0) : y = 0 := by
  have h1 : (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor V ((Coeff.mapBy (timesTheta P)).lTensor V y) = y := by
    clear h
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v c =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Coeff.mapBy_timesTheta, Coeff.coeff_theta]
  rw [← h1, h, map_zero]

/-- An element with coefficients is the sum of its part without `θ` and a multiple of `θ`. -/
theorem decompose_theta (y : V ⊗[ℂ] Coeff A (Ext P.parity)) :
    (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor V
        ((Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor V y) +
      (Coeff.mapBy (timesTheta P)).lTensor V ((Coeff.mapBy (OddExtension.coeff P.parity)).lTensor V y) = y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  | tmul v c => exact (tmul_add v _ _).symm.trans (congrArg (v ⊗ₜ[ℂ] ·) (Coeff.decompose P c))

/-- An element without a part without `θ` is a multiple of `θ`. -/
theorem eq_timesTheta {y : V ⊗[ℂ] Coeff A (Ext P.parity)}
    (h : (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor V y = 0) :
    y = (Coeff.mapBy (timesTheta P)).lTensor V ((Coeff.mapBy (OddExtension.coeff P.parity)).lTensor V y) := by
  have h1 := decompose_theta P y
  rw [h, map_zero, zero_add] at h1
  exact h1.symm

/-- The product with a multiple of `θ` for elements with coefficients. -/
theorem mulRight_theta (y : V ⊗[ℂ] Coeff A (Ext P.parity)) (b : Coeff A R) :
    (LinearMap.mulRight ℂ (Coeff.mapBy (timesTheta P) b)).lTensor V y = (Coeff.mapBy (timesTheta P)).lTensor V
      ((LinearMap.mulRight ℂ b).lTensor V ((Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor V y)) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c => exact congrArg (v ⊗ₜ[ℂ] ·) (Coeff.mul_theta P c b)

variable {P} in
/-- **The value of the vector field at `g + θ z`** is `η_∞(g) + y θ`, where `y` is the coefficient of `θ` which is
computed in `coeff_eta_shift` and `coeff_eta_shift_letter`. -/
theorem eta_shift {G : PairingData ι H T} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
    (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) : (eta hd hG hq (g.shift z)).val =
      (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ (eta hd hG hq g).val +
        (Coeff.mapBy (timesTheta P)).lTensor _
          ((Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val) := by
  have h : g.val = (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor _ (g.shift z).val := by
    change _ = (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor _ (_ + _ • _)
    rw [map_add, map_smul, body_lTensor_base, body_lTensor_theta, smul_zero, add_zero]
  rw [eta_change (bodyHom P) (bodyHom_parity P) (bodyHom_mem P) hd hG hq (g := g.shift z) (g' := g) h]
  exact (decompose_theta P _).symm

end Body

end HTProof.Uniform
end
