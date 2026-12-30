module

public import HTProof.Fields.PlaneWaveSquare
public import HTProof.Uniform.Eta

/-!
# The vector field on the uniform couplings squares to zero

Layer D, for statement M2 of `SPEC.md`, section 8. Let `θ` be a new odd parameter with `θ² = 0`. For uniform
couplings `g` and `z` of the parities `H + T` and `H + T + 1` the coupling `g + θ z` is `g.shift z`. In `θ z` the
parameter is moved to the right, past `z`. The theorem `eta_square` says that the coefficient of `θ` in
`η_∞(g + θ η_∞(g))` is zero. It follows from D1 for the theories of the matrix entries, because the values determine a
uniform coupling.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {odd : ι → Bool} {q : Types ι A} {H T : ℕ} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S]
  [Algebra ℂ S]

/-! ## Maps of the coefficients -/

/-- A linear map of the parameters, for polynomials in `ħ²` and the `ν_a` with coefficients in the parameters. -/
def Coeff.mapBy (u : R →ₗ[ℂ] S) : Coeff A R →ₗ[ℂ] Coeff A S := u.lTensor _

theorem Coeff.mapBy_tmul (u : R →ₗ[ℂ] S) (f : MvPolynomial (Option A) ℂ) (r : R) :
    Coeff.mapBy u (f ⊗ₜ[ℂ] r) = f ⊗ₜ[ℂ] u r := LinearMap.lTensor_tmul _ _ _ _

section Values

variable {P : Parameters R} {P' : Parameters S} {u : R →ₗ[ℂ] S} (hu : ∀ r, u (P.hbar * r) = P'.hbar * u r)
include hu

theorem map_hbar_pow (n : ℕ) (r : R) : u (P.hbar ^ n * r) = P'.hbar ^ n * u r := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', pow_succ', mul_assoc, hu, ih, mul_assoc]

theorem Coeff.value_mapBy (N : A → ℕ) (c : Coeff A R) :
    Coeff.value P' N (Coeff.mapBy u c) = u (Coeff.value P N c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul f r =>
    rw [Coeff.mapBy_tmul, Coeff.value_tmul, Coeff.value_tmul]
    induction f using MvPolynomial.induction_on generalizing r with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      change algebraMap ℂ S c * u r = u (algebraMap ℂ R c * r)
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    | add f g hf hg => rw [map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, add_mul, add_mul, map_add, hf, hg]
    | mul_X f v hf =>
      have h1 (Q : Type) [Ring Q] [Algebra ℂ Q] (P : Parameters Q) (r : Q) :
          ((MvPolynomial.aeval (Coeff.point P N) (f * MvPolynomial.X v) : Subalgebra.center ℂ Q) : Q) * r =
            (MvPolynomial.aeval (Coeff.point P N) f : Subalgebra.center ℂ Q) * ((Coeff.point P N v : Q) * r) := by
        rw [map_mul, Subalgebra.coe_mul, mul_assoc, MvPolynomial.aeval_X]
      rw [h1, h1, ← hf]
      refine congrArg _ ?_
      cases v with
      | none => exact (map_hbar_pow hu 2 r).symm
      | some a =>
        have h (Q : Type) [Ring Q] [Algebra ℂ Q] (P : Parameters Q) :
            ((Coeff.point P N (some a) : Subalgebra.center ℂ Q) : Q) = (N a : ℂ) • P.hbar := by
          rw [Algebra.smul_def, map_natCast]
          exact congrArg (· * P.hbar) (map_natCast (Subalgebra.center ℂ Q).val (N a))
        rw [h, h, smul_mul_assoc, smul_mul_assoc, map_smul, hu]

/-- **Values and maps of the parameters.** The value of a coupling commutes with a linear map of the parameters which
respects the multiplication with the loop parameters. -/
theorem value_mapBy {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (y : Classes odd H ⊗[ℂ] Coeff A R) :
    value F e P' ((Coeff.mapBy u).lTensor _ y) = u.lTensor _ (value F e P y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x c =>
    obtain ⟨x, rfl⟩ : ∃ y, wordClass odd H y = x := Submodule.mkQ_surjective _ x
    have h : x ∈ Submodule.span ℂ (Set.range fun m : Content (letterOdd odd H) => wordProduct _ m.rep) := by
      rw [wordProduct_span]
      trivial
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      dsimp only
      rw [LinearMap.lTensor_tmul, value_words, value_words, LinearMap.lTensor_tmul, map_hbar_pow hu,
        Coeff.value_mapBy hu]
    | zero => simp only [map_zero, zero_tmul]
    | add x y _ _ hx hy => simp only [map_add, add_tmul, hx, hy]
    | smul z x _ hx => simp only [map_smul, ← smul_tmul', hx]

end Values

/-- **Maps of the parameters and couplings.** Let `u` change the parity by `s`. If `u` does not map the ideal to the
ideal, all letters have to be free. -/
theorem couplings_mapBy {P : Parameters R} {P' : Parameters S} {u : R →ₗ[ℂ] S} {s d : ℕ} {free : ι → Prop}
    (hp : ∀ r, P'.parity (u r) = (-1 : ℂ) ^ s • u (P.parity r)) (hi : (∀ r ∈ P.ideal, u r ∈ P'.ideal) ∨ ∀ i, free i)
    {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P free d) :
    (Coeff.mapBy u).lTensor _ y ∈ couplings odd q H P' free (d + s) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, t, c, h0, h1, h2, h3, h4, rfl⟩ := hy
    rw [LinearMap.lTensor_tmul]
    refine Submodule.subset_span ⟨L, t + s, _, h0, h1, ?_, ?_, ?_, rfl⟩
    · rcases hi with hi | hi
      · refine h2.imp_left fun h => ?_
        clear h2 h3
        obtain ⟨x, rfl⟩ := h
        induction x using TensorProduct.inductionOn with
        | tmul f r =>
          rw [LinearMap.lTensor_tmul, Coeff.mapBy_tmul]
          exact Coeff.tmul_mem_ideal P' _ (hi _ r.2)
        | add x x' hx hx' => rw [map_add, map_add]; exact add_mem hx hx'
      · exact .inr fun _ _ _ _ => hi _
    · have h (c : Coeff A R) : Coeff.parity A P' (Coeff.mapBy u c) =
          (-1 : ℂ) ^ s • Coeff.mapBy u (Coeff.parity A P c) := by
        induction c using TensorProduct.inductionOn with
        | tmul f r => rw [Coeff.mapBy_tmul, Coeff.parity_tmul, Coeff.parity_tmul, Coeff.mapBy_tmul, hp, tmul_smul]
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
      rw [h, h3, map_smul, smul_smul, ← pow_add, add_comm]
    · rw [← add_assoc, pow_add, h4, ← pow_add]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

theorem couplings_free {P : Parameters R} {free free' : ι → Prop} {d : ℕ} (h : ∀ i, free i → free' i) :
    couplings odd q H P free d ≤ couplings odd q H P free' d :=
  Submodule.span_mono fun _ ⟨L, t, c, h0, h1, h2, h3⟩ =>
    ⟨L, t, c, h0, h1, h2.imp_right fun h4 w hw j hj => h _ (h4 w hw j hj), h3⟩

/-! ## Shifts by an odd parameter -/

open OddExtension (base coeff gen)

/-- The map `r ↦ r θ`. -/
def timesTheta (P : Parameters R) : R →ₗ[ℂ] OddExtension.Ext P.parity :=
  (LinearMap.mulRight ℂ (gen P.parity)).comp (base P.parity).toLinearMap

theorem timesTheta_parity (P : Parameters R) (r : R) :
    P.extend.parity (timesTheta P r) = (-1 : ℂ) ^ 1 • timesTheta P (P.parity r) := by
  change OddExtension.parity P.parity (base P.parity r * gen P.parity) = _ • (base P.parity (P.parity r) * gen P.parity)
  rw [map_mul, OddExtension.parity_base, OddExtension.parity_gen, pow_one, neg_one_smul]
  exact mul_neg (base P.parity (P.parity r)) (gen P.parity)

theorem timesTheta_mem (P : Parameters R) (r : R) : timesTheta P r ∈ P.extend.ideal := by
  change OddExtension.body P.parity (base P.parity r * gen P.parity) ∈ P.ideal
  rw [OddExtension.body_mul, ← OddExtension.pair_gen, OddExtension.body_pair, mul_zero]
  exact zero_mem _

variable {G : PairingData ι H T} {P : Parameters R}

/-- **The coupling `g + θ z`** with a new odd parameter `θ`. Since `z` has the parity `H + T + 1`, `θ z` is
`(-1)^(H+T+1) z θ`. -/
def Space.shift (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) : Space q G P.extend (H + T) :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ g.val +
    (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · refine couplings_mapBy (s := 0) (fun r => ?_) (.inl fun r hr => ?_) g.2
        · rw [pow_zero, one_smul]
          exact OddExtension.parity_base P.parity r
        · change OddExtension.body P.parity (base P.parity r) ∈ P.ideal
          rwa [OddExtension.body_base]
      · have h := couplings_mapBy (s := 1) (timesTheta_parity P) (.inl fun r _ => timesTheta_mem P r) z.2
        rw [add_assoc] at h
        have h1 : couplings G.odd q H P.extend (fun _ => False) (H + T + (1 + 1)) =
            couplings G.odd q H P.extend (fun _ => False) (H + T) := by
          unfold couplings
          rw [show (-1 : ℂ) ^ (H + T + (1 + 1)) = (-1 : ℂ) ^ (H + T) by
            rw [pow_add, one_add_one_eq_two, neg_one_sq, mul_one]]
        rwa [h1] at h⟩

/-- For an element of parity `d` moving `θ` past the fields to the left of the coefficients is the same as writing it on
the right with the sign `(-1)^d`. -/
theorem moveTheta_eq (F : PairingData ν H T) {J : Ideal R} {d : ℕ} {y : In F.odd H ⊗[ℂ] R}
    (hy : y ∈ Operator.couplings P.parity F.odd H J d) :
    F.moveTheta P y = (-1 : ℂ) ^ d • (timesTheta P).lTensor _ y := by
  have h1 := (Submodule.mem_inf.mp hy).2
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h1
  have h2 := congrArg ((timesTheta P).lTensor _) h1
  rw [map_smul] at h2
  rw [← h2]
  generalize y = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul x r =>
    rw [PairingData.moveTheta, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul]
    refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
    change gen P.parity * base P.parity r = base P.parity (P.parity r) * gen P.parity
    exact Subtype.ext (OddExtension.theta_mul P.parity r)

theorem base_hbar (P : Parameters R) (r : R) :
    (base P.parity).toLinearMap (P.hbar * r) = P.extend.hbar * (base P.parity).toLinearMap r :=
  map_mul (base P.parity) _ _

theorem timesTheta_hbar (P : Parameters R) (r : R) : timesTheta P (P.hbar * r) = P.extend.hbar * timesTheta P r := by
  change base P.parity (P.hbar * r) * _ = base P.parity P.hbar * (base P.parity r * _)
  rw [map_mul, mul_assoc]

theorem coeff_hbar (P : Parameters R) (x : OddExtension.Ext P.parity) :
    coeff P.parity (P.extend.hbar * x) = P.hbar * coeff P.parity x := by
  change coeff P.parity (base P.parity P.hbar * x) = _
  rw [OddExtension.coeff_mul, OddExtension.coeff_base, OddExtension.body_base, zero_mul, add_zero]

/-- **The value of `g + θ z`** in a theory which contains the entries of the matrices is the shift of the values. -/
theorem value_shift (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) {τ : I → A} [Fintype I]
    (F : PairingData ν H T) (e : Names q τ G.odd F.odd) :
    value F e P.extend (g.shift z).val = (F.shiftCoupling P ⟨_, value_mem F e g.2⟩ ⟨_, value_mem F e z.2⟩).val := by
  change value F e P.extend (_ + _ • _) = (base P.parity).toLinearMap.lTensor _ (value F e P g.val) +
    F.moveTheta P (value F e P z.val)
  rw [map_add, map_smul, value_mapBy (P := P) (base_hbar P), value_mapBy (P := P) (timesTheta_hbar P),
    moveTheta_eq F (value_mem F e z.2)]

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **M2: the vector field squares to zero.** The coefficient of `θ` in `η_∞(g + θ η_∞(g))` is zero. -/
theorem eta_square (g : Space q G P (H + T)) :
    (Coeff.mapBy (coeff P.parity)).lTensor _ (eta hd hG hq (g.shift (eta hd hG hq g))).val = 0 := by
  let z := eta hd hG hq g
  have h1 : (Coeff.mapBy (coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val ∈
      couplings G.odd q H P (fun _ => True) (H + T + 1 + 1) := by
    refine couplings_mapBy (P := P.extend) (s := 1) (fun x => ?_) (.inr fun _ => trivial)
      (couplings_free (fun _ => False.elim) (eta hd hG hq (g.shift z)).2)
    rw [pow_one, neg_one_smul]
    exact (neg_eq_iff_eq_neg.mpr (OddExtension.coeff_parity P.parity x)).symm
  refine eq_zero_of_values h1 fun I _ τ => ⟨_, T, G.matrices q τ, Names.self G, fun ħ _ => ?_⟩
  let F := G.matrices q τ
  let hF := matrices_compatible q τ hG
  let Q := P.atNumber ħ
  refine (value_mapBy (P := Q.extend) (P' := Q) (coeff_hbar Q) F (Names.self G) _).trans ?_
  have h2 : value F (Names.self G) Q.extend (eta hd hG hq (g.shift z)).val =
      (F.eta hd hF (Q.withLoop (loopSign (H + T))).extend (F.shiftCoupling (Q.withLoop (loopSign (H + T)))
        (g.evNumber τ ħ) (F.eta hd hF (Q.withLoop (loopSign (H + T))) (g.evNumber τ ħ)))).val := by
    refine (congrArg Subtype.val (eta_ev (P := P.extend) hd hG hq (g.shift z) τ (base P.parity (algebraMap ℂ R ħ))
      Q.extend.even)).trans ?_
    refine eta_parameters F hd hF (Q.withLoop_extend _).symm _ _ ?_
    refine (value_shift (P := Q) g z F (Names.self G)).trans ?_
    refine congrArg (fun y => (F.shiftCoupling Q (g.evNumber τ ħ) y).val) ?_
    exact eta_ev hd hG hq g τ _ (P.parity.commutes ħ)
  rw [h2]
  exact F.eta_square hd hF (Q.withLoop (loopSign (H + T))) (g.evNumber τ ħ)

end HTProof.Uniform
end
