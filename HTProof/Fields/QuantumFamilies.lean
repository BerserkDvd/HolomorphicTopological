module

public import HTProof.Fields.QuantumFlow

/-!
# D1. The interacting differential on natural functions of couplings

Evaluate on every parameter algebra and commute with every admissible
change of parameters. Extract the last odd coefficient of the pullback
along the collision flow. With the right coefficient convention this
is a right odd derivation. The parity involution converts it to a left
odd derivation.

Evaluation kills exact functions precisely at the zeros of eta.
Linear functions already detect this condition by separation of the
interaction coordinates. No test field is involved.
With D4 this gives `Bulk.master_iff_linear`.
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

structure Stage (G : PairingData ι H T) where
  ring : Type
  [instRing : Ring ring]
  [instAlg : Algebra ℂ ring]
  param : Parameters ring
  coupling : G.SpaceAt param (H+T)

attribute [instance] Stage.instRing Stage.instAlg

def point (g : G.SpaceAt P (H+T)) : Stage G := ⟨R,P,g⟩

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

abbrev Family (G : PairingData ι H T) := ↥(functions G)

variable {G P Q}

def atPoint (P : Parameters R) (g : G.SpaceAt P (H+T)) : Family G →ₐ[ℂ] R where
  toFun F := F.val (point P G g)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem natural (F : Family G) (f : Change P Q) (g : G.SpaceAt P (H+T)) :
    f.alg (atPoint P g F) = atPoint Q (transport G f g) F := F.prop f g

theorem ext {F K : Family G}
    (h : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (g : G.SpaceAt P (H+T)),
      atPoint P g F = atPoint P g K) : F = K := by
  apply Subtype.ext
  funext t
  exact h t.param t.coupling

variable (G)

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

def differential : Module.End ℂ (Family G) :=
  (flip G).toLinearMap.comp (rightD G hd hG)

variable {G} (F K : Family G)

theorem at_flip (g : G.SpaceAt P (H+T)) :
    atPoint P g (flip G F) = P.parity (atPoint P g F) := rfl

theorem at_rightD (g : G.SpaceAt P (H+T)) :
    atPoint P g (rightD G hd hG F) = (-1 : ℂ)^(H+T+1) •
      coeff P.parity (atPoint P.extend (flow P G hd hG g) F) := rfl

theorem body_flow (g : G.SpaceAt P (H+T)) :
    body P.parity (atPoint P.extend (flow P G hd hG g) F) = atPoint P g F := by
  exact (natural F (Change.forget P) _).trans (by rw [forget_flow])

theorem flip_flip : flip G (flip G F) = F := by
  apply ext
  intro R _ _ P g
  rw [at_flip,at_flip,P.invol]

theorem rightD_flip : rightD G hd hG (flip G F) = -flip G (rightD G hd hG F) := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,at_flip,map_neg,at_flip,at_rightD,map_smul]
  change _ • coeff P.parity (parity P.parity _) = _
  rw [coeff_parity,smul_neg]

theorem rightD_sq : rightD G hd hG (rightD G hd hG F) = 0 := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,at_rightD,flow_twice,← natural,map_smul,Change.no_mixed,smul_zero,
    smul_zero,map_zero]

theorem rightD_mul :
    rightD G hd hG (F*K) = F * rightD G hd hG K + rightD G hd hG F * flip G K := by
  apply ext
  intro R _ _ P g
  rw [at_rightD,map_mul,coeff_mul,body_flow,body_flow,map_add,map_mul,map_mul,
    at_rightD,at_rightD,at_flip,smul_add,mul_smul_comm,smul_mul_assoc]

theorem differential_sq :
    differential G hd hG (differential G hd hG F) = 0 := by
  change flip G (rightD G hd hG (flip G _)) = 0
  rw [rightD_flip,rightD_sq,map_zero,neg_zero,map_zero]

theorem differential_mul :
    differential G hd hG (F*K) =
      differential G hd hG F * K + flip G F * differential G hd hG K := by
  change flip G (rightD G hd hG (F*K)) = flip G _ * K + flip G F * flip G _
  rw [rightD_mul,map_add,map_mul,map_mul,flip_flip,add_comm]

theorem differential_flip :
    differential G hd hG (flip G F) = -flip G (differential G hd hG F) := by
  change flip G (rightD G hd hG (flip G F)) = -flip G (flip G _)
  rw [rightD_flip,map_neg]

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

theorem differential_mc (g : G.SpaceAt P (H+T)) (hg : G.eta hd hG P g = 0) :
    atPoint P g (differential G hd hG F) = 0 := by
  have he := (flow_eq_iff P G hd hG g).mpr hg
  change atPoint P g (flip G _) = _
  rw [at_flip,at_rightD,he,← natural]
  change P.parity (_ • coeff P.parity (base P.parity _)) = 0
  rw [coeff_base,smul_zero,map_zero]

section Coordinates

/-- Extract a scalar coordinate of a coupling, retaining its parameter algebra. -/
def readLinear {M : Type} [AddCommGroup M] [Module ℂ M] (p : M →ₗ[ℂ] ℂ)
    (R : Type) [Ring R] [Algebra ℂ R] : M ⊗[ℂ] R →ₗ[ℂ] R :=
  (TensorProduct.lid ℂ R).toLinearMap.comp (p.rTensor R)

theorem readLinear_change {M : Type} [AddCommGroup M] [Module ℂ M] (p : M →ₗ[ℂ] ℂ)
    (f : R →ₗ[ℂ] V) (x : M ⊗[ℂ] R) :
    f (readLinear p R x) = readLinear p V (f.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m r => simp [readLinear]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Every linear functional of the interaction defines a natural scalar function. -/
def linearFamily (G : PairingData ι H T) (p : In G.odd H →ₗ[ℂ] ℂ) : Family G :=
  ⟨fun t => readLinear p t.ring t.coupling.val, by
    intro R V _ _ _ _ P Q f g
    exact readLinear_change p f.alg.toLinearMap g.val⟩

/-- Testing the differential on linear functions suffices, even for infinite-dimensional
spaces of interactions. -/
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

/-- Evaluation at a coupling kills all exact natural functions exactly at a solution. -/
theorem differential_mc_iff (g : G.SpaceAt P (H+T)) :
    (∀ F, atPoint P g (differential G hd hG F) = 0) ↔ G.eta hd hG P g = 0 :=
  ⟨fun h => (linear_mc_iff hd hG g).mp fun p => h (linearFamily G p),
    fun hg F => differential_mc hd hG F g hg⟩

end Coordinates

end HTProof.Pairing.Quantum
end
