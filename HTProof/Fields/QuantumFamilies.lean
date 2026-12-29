module

public import HTProof.Fields.QuantumFlow

/-!
# The differential on natural functions of the couplings

Layer D, for statements D1, D4 and D5 of `SPEC.md`, section 5. A natural function of the couplings
assigns to every coupling over every algebra of parameters an element of this algebra, and commutes
with changes of the parameters (`Family`). The vector field eta acts on these functions: the
derivative of `F` at `g` is the coefficient of `θ` in `F(g + η(g) θ)`, with `θ` on the right
(`rightD`). With the parity applied to the result it is `differential`.

* `differential_sq`, `differential_mul`: the differential squares to zero, and it is an odd
  derivation of the algebra of natural functions.
* `differential_mc_iff`: the derivatives of all functions are zero at `g` if and only if `η(g) = 0`.
  By `linear_mc_iff` the linear functions of the interactions are enough for this. With statement D4
  this gives `Bulk.master_iff_linear`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open OddExtension Operator Operator.PairingData TensorProduct

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
  (P : Parameters R) (Q : Parameters V)
variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

/-- A coupling together with its algebra of parameters. -/
structure Stage (G : PairingData ι H T) where
  ring : Type
  [instRing : Ring ring]
  [instAlg : Algebra ℂ ring]
  param : Parameters ring
  coupling : G.SpaceAt param (H+T)

attribute [instance] Stage.instRing Stage.instAlg

/-- The coupling `g` over the parameters `P`. -/
def point (g : G.SpaceAt P (H+T)) : Stage G := ⟨R,P,g⟩

/-- **The algebra of the natural functions of the couplings**: an element assigns to every coupling
an element of its algebra of parameters, and it commutes with all changes of the parameters. -/
def functions : Subalgebra ℂ ((t : Stage G) → t.ring) where
  carrier := {F | ∀ {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
    {P : Parameters R} {Q : Parameters V} (f : Change P Q) (g : G.SpaceAt P (H+T)),
    f.alg (F (point P G g)) = F (point Q G (transport G f g))}
  add_mem' := by
    intro F K hF hK R V _ _ _ _ P Q f g
    exact (map_add f.alg _ _).trans (congrArg₂ (· + ·) (hF f g) (hK f g))
  mul_mem' := by
    intro F K hF hK R V _ _ _ _ P Q f g
    exact (map_mul f.alg _ _).trans (congrArg₂ (· * ·) (hF f g) (hK f g))
  algebraMap_mem' := by
    intro c R V _ _ _ _ P Q f g
    exact f.alg.commutes c

/-- A natural function of the couplings. -/
abbrev Family (G : PairingData ι H T) := ↥(functions G)

variable {G P Q}

/-- The value of the natural functions at the coupling `g`, a homomorphism of algebras. -/
def atPoint (P : Parameters R) (g : G.SpaceAt P (H+T)) : Family G →ₐ[ℂ] R where
  toFun F := F.val (point P G g)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The values of a natural function commute with changes of the parameters. -/
theorem natural (F : Family G) (f : Change P Q) (g : G.SpaceAt P (H+T)) :
    f.alg (atPoint P g F) = atPoint Q (transport G f g) F := F.prop f g

/-- A natural function is determined by its values. -/
theorem ext {F K : Family G}
    (h : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (g : G.SpaceAt P (H+T)),
      atPoint P g F = atPoint P g K) : F = K := by
  apply Subtype.ext
  funext t
  exact h t.param t.coupling

variable (G)

/-- The parity of the parameters, applied to every value of a natural function. -/
def flip : Family G →ₐ[ℂ] Family G where
  toFun F := ⟨fun t => t.param.parity (F.val t),by
    intro R V _ _ _ _ P Q f g
    change f.alg (P.parity (atPoint P g F)) = Q.parity (atPoint Q (transport G f g) F)
    rw [← f.graded,natural]⟩
  map_one' := by apply Subtype.ext; funext t; exact map_one t.param.parity
  map_zero' := by apply Subtype.ext; funext t; exact map_zero t.param.parity
  map_mul' _ _ := by apply Subtype.ext; funext t; exact map_mul t.param.parity _ _
  map_add' _ _ := by apply Subtype.ext; funext t; exact map_add t.param.parity _ _
  commutes' c := by apply Subtype.ext; funext t; exact t.param.parity.commutes c

/-- **The derivative along eta with `θ` on the right**: the coefficient of `θ` in `F(g + θ η(g))`,
with the sign `(-1)^(H+T+1)`. This is the coefficient of `θ` in `F(g + η(g) θ)`. -/
def rightD : Module.End ℂ (Family G) where
  toFun F := ⟨fun t => (-1 : ℂ)^(H+T+1) • coeff t.param.parity
    (atPoint t.param.extend (flow t.param G hd hG t.coupling) F),by
    intro R V _ _ _ _ P Q f g
    change f.alg ((-1 : ℂ)^(H+T+1) • coeff P.parity
      (atPoint P.extend (flow P G hd hG g) F)) = (-1 : ℂ)^(H+T+1) • coeff Q.parity
      (atPoint Q.extend (flow Q G hd hG (transport G f g)) F)
    rw [map_smul,← Change.coeff_prolong,natural,flow_natural]⟩
  map_add' F K := by
    apply Subtype.ext; funext t
    simp only [Subalgebra.coe_add,Pi.add_apply,map_add,smul_add]
  map_smul' c F := by
    apply Subtype.ext; funext t
    simp only [map_smul,RingHom.id_apply]
    rw [smul_comm]
    rfl

/-- **The differential on the natural functions**, the derivative along eta followed by the
parity. -/
def differential : Module.End ℂ (Family G) :=
  (flip G).toLinearMap.comp (rightD G hd hG)

variable {G} (F K : Family G)

/-- The value of `flip G F` is the parity of the value of `F`. -/
theorem at_flip (g : G.SpaceAt P (H+T)) :
    atPoint P g (flip G F) = P.parity (atPoint P g F) := rfl

/-- The value of `rightD G hd hG F` at `g` is `(-1)^(H+T+1)` times the coefficient of `θ` in the
value of `F` at the coupling `g + θ η(g)`. -/
theorem at_rightD (g : G.SpaceAt P (H+T)) :
    atPoint P g (rightD G hd hG F) = (-1 : ℂ)^(H+T+1) •
      coeff P.parity (atPoint P.extend (flow P G hd hG g) F) := rfl

/-- For `θ = 0` the value of `F` at `g + θ η(g)` is its value at `g`. -/
theorem body_flow (g : G.SpaceAt P (H+T)) :
    body P.parity (atPoint P.extend (flow P G hd hG g) F) = atPoint P g F := by
  exact (natural F (Change.forget P) _).trans (by rw [forget_flow])

/-- The parity is an involution. -/
theorem flip_flip : flip G (flip G F) = F := by
  apply ext
  intro R _ _ P g
  rw [at_flip,at_flip,P.invol]

/-- The derivative along eta changes the parity. -/
theorem rightD_flip : rightD G hd hG (flip G F) = -flip G (rightD G hd hG F) := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,at_flip,map_neg,at_flip,at_rightD,map_smul]
  change _ • coeff P.parity (parity P.parity _) = _
  rw [coeff_parity,smul_neg]

/-- The derivative along eta squares to zero, because the flow with two odd parameters has no term
with their product. -/
theorem rightD_sq : rightD G hd hG (rightD G hd hG F) = 0 := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,at_rightD,flow_twice,← natural,map_smul,Change.no_mixed,smul_zero,
    smul_zero,map_zero]

/-- The derivative along eta with `θ` on the right is an odd derivation from the right. -/
theorem rightD_mul :
    rightD G hd hG (F*K) = F * rightD G hd hG K + rightD G hd hG F * flip G K := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,map_mul,coeff_mul,body_flow,body_flow,map_add,map_mul,map_mul,
    at_rightD,at_rightD,at_flip,smul_add,mul_smul_comm,smul_mul_assoc]

/-- **The differential on the natural functions squares to zero.** -/
theorem differential_sq :
    differential G hd hG (differential G hd hG F) = 0 := by
  change flip G (rightD G hd hG (flip G _)) = 0
  rw [rightD_flip,rightD_sq,map_zero,neg_zero,map_zero]

/-- **The differential is an odd derivation**: `d(F K) = dF K + F̄ dK`, where `F̄` is `flip G F`,
that is, `F` with the parity applied to its values. -/
theorem differential_mul :
    differential G hd hG (F*K) =
      differential G hd hG F * K + flip G F * differential G hd hG K := by
  change flip G (rightD G hd hG (F*K)) = flip G _ * K + flip G F * flip G _
  rw [rightD_mul,map_add,map_mul,map_mul,flip_flip,add_comm]

/-- The differential changes the parity. -/
theorem differential_flip :
    differential G hd hG (flip G F) = -flip G (differential G hd hG F) := by
  change flip G (rightD G hd hG (flip G F)) = -flip G (flip G _)
  rw [rightD_flip,map_neg]

/-- Two natural functions of the parities `i` and `j` commute up to the sign `(-1)^(i j)`. -/
theorem graded_commute {i j : ℕ} (hf : flip G F = (-1 : ℂ)^i • F)
    (hk : flip G K = (-1 : ℂ)^j • K) :
    F*K = Koszul.interchange i j • (K*F) := by
  apply ext
  intro R _ _ P g
  rw [map_mul,map_smul,map_mul]
  have hf' := congrArg (atPoint P g) hf
  have hk' := congrArg (atPoint P g) hk
  rw [at_flip,map_smul] at hf' hk'
  exact P.graded hf' hk'

/-- At a zero of eta the derivatives of all natural functions vanish. -/
theorem differential_mc (g : G.SpaceAt P (H+T)) (hg : G.eta hd hG P g = 0) :
    atPoint P g (differential G hd hG F) = 0 := by
  have he := (flow_eq_iff P G hd hG g).mpr hg
  change atPoint P g (flip G _) = _
  rw [at_flip,at_rightD,he,← natural]
  change P.parity (_ • coeff P.parity (base P.parity _)) = 0
  rw [coeff_base,smul_zero,map_zero]

section Coordinates

/-- A linear functional `p` of `M`, applied to the first factor of `M ⊗ R`. -/
def readLinear {M : Type} [AddCommGroup M] [Module ℂ M] (p : M →ₗ[ℂ] ℂ)
    (R : Type) [Ring R] [Algebra ℂ R] : M ⊗[ℂ] R →ₗ[ℂ] R :=
  (TensorProduct.lid ℂ R).toLinearMap.comp (p.rTensor R)

/-- The value of a linear functional commutes with a change of the coefficients. -/
theorem readLinear_change {M : Type} [AddCommGroup M] [Module ℂ M] (p : M →ₗ[ℂ] ℂ)
    (f : R →ₗ[ℂ] V) (x : M ⊗[ℂ] R) :
    f (readLinear p R x) = readLinear p V (f.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m r => simp [readLinear]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The linear functions of the coupling**: a linear functional `p` of the interactions is a
natural function. -/
def linearFamily (G : PairingData ι H T) (p : In G.odd H →ₗ[ℂ] ℂ) : Family G :=
  ⟨fun t => readLinear p t.ring t.coupling.val, by
    intro R V _ _ _ _ P Q f g
    exact readLinear_change p f.alg.toLinearMap g.val⟩

/-- **The linear functions detect the zeros of eta**: the derivatives of all linear functions along
eta are zero at `g` if and only if `η(g) = 0`. The space of interactions can have infinite
dimension. -/
theorem linear_mc_iff (g : G.SpaceAt P (H+T)) :
    (∀ p, atPoint P g (differential G hd hG (linearFamily G p)) = 0) ↔
      G.eta hd hG P g = 0 := by
  refine ⟨fun h => ?_, fun hg p => differential_mc hd hG _ g hg⟩
  have hv (p : In G.odd H →ₗ[ℂ] ℂ) : readLinear p R (G.eta hd hG P g).val = 0 := by
    have he := h p
    change atPoint P g (flip G _) = 0 at he
    rw [at_flip, at_rightD] at he
    replace he := P.invol.injective (he.trans P.parity.map_zero.symm)
    have hn : (-1 : ℂ)^(H+T+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    replace he := (smul_eq_zero.mp he).resolve_left hn
    change coeff P.parity (readLinear p _ (flow P G hd hG g).val) = 0 at he
    rw [readLinear_change, coeff_flow, map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hn
  let b := Module.Free.chooseBasis ℂ (In G.odd H)
  apply Subtype.ext
  apply (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.mp
  ext i
  have hcoord (x : In G.odd H ⊗[ℂ] R) :
      TensorProduct.equivFinsuppOfBasisLeft b x i = readLinear (b.coord i) R x := by
    induction x using TensorProduct.inductionOn with
    | tmul m r => rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]; rfl
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add]
  exact (hcoord _).trans (hv _)

/-- **The derivatives of all natural functions are zero at `g` if and only if `η(g) = 0`.** -/
theorem differential_mc_iff (g : G.SpaceAt P (H+T)) :
    (∀ F, atPoint P g (differential G hd hG F) = 0) ↔ G.eta hd hG P g = 0 :=
  ⟨fun h => (linear_mc_iff hd hG g).mp fun p => h (linearFamily G p),
    fun hg F => differential_mc hd hG F g hg⟩

end Coordinates

end HTProof.Pairing.Quantum
end
