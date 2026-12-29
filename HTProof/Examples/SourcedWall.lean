module

public import HTProof.Defect.Background
public import HTProof.Defect.Interface
public import HTProof.Examples.GaugeInterface

/-!
# A source on an interface is a jump

Layer D, for statements D13 and D21 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)` with a density
`F = ∑ b_a Q^a + W` which is linear in the momenta and defines a theory. Let `O` be an operator
without momenta, which is the first one of a descent along the interface `u = 0`. In
`Defect/Background.lean` a coupling which depends on the position is described by a field `e` of the
bulk with a source `f ⊗ k` on the defect. For an interface `e` stands for `-(k/2) sign u`. In
`Defect/Interface.lean` the couplings of the bulk are different on the two sides, and step functions
occur in the integrals. The two descriptions are equivalent (`solution_wall_iff`): with a coupling
`δ` on the interface which contains no momenta of the bulk,

* the couplings `(F + e O + …) ⊗ x` in the bulk and `δ + f ⊗ k` on the defect are a theory with a
  defect if and only if
* the couplings `F ⊗ x + ½ O ⊗ x k` for `u < 0` and `F ⊗ x - ½ O ⊗ x k` for `u > 0` and `δ` on the
  interface are a theory with an interface.

The proof compares the two criteria, `Defect.Background.solution_iff` and
`GaugeInterface.isTheory_jump_iff`, which are proved independently of each other. It uses that a
density `F = ∑ b_a Q^a + W` defines a theory only if `𝒬 Q^a = 0` for all `a` and `𝒬 W` is a total
derivative, up to a constant (`MomentumData.closed_of_consistent`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct
open Operator.PairingData
open Operator.MomentumData (Descent)
open scoped Classical

/-! ### The equations for the characteristics of a theory -/

namespace Operator.MomentumData

variable {κ : Type} {H T : ℕ} {o : κ → Bool} (D : MomentumData H T o)

/-- The derivatives of an operator without momenta contain no momenta. -/
theorem iterD_base (p : Fin H → ℕ) {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
    iterD _ p x ∈ baseJets H T o := by
  induction p using orders_induction with
  | zero => rwa [iterD_zero]
  | step p a ih =>
    rw [iterD_step]
    generalize iterD _ p x = x at ih
    induction ih using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
      rw [step]
      exact baseJets_jet _ _
    | algebraMap z =>
      rw [derivative_scalar]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivatives.leibniz]
      exact add_mem (mul_mem hx hy') (mul_mem hx' hy)

/-- The charge of an operator without momenta contains no momenta. -/
theorem charge_base {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
    D.charge x ∈ baseJets H T o := by
  have h1 {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
      twist _ 1 x ∈ baseJets H T o := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
      rw [twist_homogeneous 1 (homogeneous_jet _ _ _)]
      exact Subalgebra.smul_mem _ (baseJets_jet _ _) _
    | algebraMap z =>
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
    rw [charge_jet]
    exact iterD_base _ (D.baseQ c)
  | algebraMap z =>
    rw [charge_scalar]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [charge_mul]
    exact add_mem (mul_mem hx hy') (mul_mem (h1 hx') hy)

/-- **The equations of a theory which is linear in the momenta.** If `F = ∑ b_a Q^a + W` defines a
theory, then `𝒬 Q^a = 0` for all `a`, and `𝒬 W` is a total derivative, up to a constant. -/
theorem closed_of_consistent [Fintype κ] (hF : (cotangent H T o).Consistent D.density) :
    (∀ a, D.charge (D.Q a) = 0) ∧ (cotangent H T o).localClass (D.charge D.W) = 0 := by
  have h0 := D.classical hF
  let ε (a : κ) : ℂ := (-1) ^ (1 * ((cotangentOdd H T o) (.inr a)).toNat)
  have h1 : D.charge D.density =
      ∑ a, jet (cotangentOdd H T o) (.inr a) 0 * (ε a • D.charge (D.Q a)) + D.charge D.W := by
    rw [density, map_add, map_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [charge_mul, charge_momentum, zero_mul, zero_add,
      twist_homogeneous 1 (homogeneous_jet _ _ _), smul_mul_assoc, mul_smul_comm]
  have hQ (a : κ) : D.charge (D.Q a) = 0 := by
    have h2 := (cotangent H T o).euler_class (.inr a) h0
    have h3 (p : Fin H → ℕ) : partialJet (cotangentOdd H T o) (.inr a) p (D.charge D.density) =
        if p = 0 then ε a • D.charge (D.Q a) else 0 := by
      rw [h1, map_add, map_sum, partialJet_base a p (D.charge_base D.baseW), add_zero]
      refine (Finset.sum_eq_single a (fun c _ hc => ?_) fun h =>
        absurd (Finset.mem_univ a) h).trans ?_
      · rw [partialJet_mul, partialJet_jet, ite_eq_right fun h => hc (Sum.inr_injective h.1),
          zero_mul, zero_add, map_smul, partialJet_base a p (D.charge_base (D.baseQ c)), smul_zero,
          mul_zero]
      · rw [partialJet_mul, partialJet_jet, map_smul,
          partialJet_base a p (D.charge_base (D.baseQ a)), smul_zero, mul_zero, add_zero]
        by_cases hp : p = 0
        · subst hp
          simp
        · rw [ite_eq_right fun h => hp h.2.symm, zero_mul, ite_eq_right hp]
    have h4 : Operator.euler (cotangentOdd H T o) (.inr a) (D.charge D.density) =
        ε a • D.charge (D.Q a) := by
      rw [euler_partial _ _ _ fun p hp => by rw [h3, ite_eq_right hp], h3, ite_eq_left rfl]
    exact (smul_eq_zero.mp (h4.symm.trans h2)).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨hQ, ?_⟩
  rw [h1, Finset.sum_eq_zero fun a _ => by rw [hQ a, smul_zero, mul_zero], zero_add] at h0
  exact h0

end Operator.MomentumData

/-! ### The comparison -/

namespace Examples.SourcedWall

open Defect.Intrinsic
open HTProof.Defect.Background
open GaugeInterface (bulkCoupling isTheory_jump_iff)

variable {κ ν R : Type} [Fintype κ] [Ring R] [Algebra ℂ R] {h t : ℕ} {q : κ → Bool}
  {A : PairingData ν h t} {D : MomentumData (h+0) (t+1) q}
  (X : Descent (h := h) (r := 0) (t := t) (s := 1) D)
  (hF : (cotangent (h+0) (t+1) q).Consistent D.density) {P : Parameters R} {x k : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : P.parity k = k)

omit [Fintype κ] in
/-- The parity of the operator `O` is that of a density in the bulk. -/
theorem operator_parity (z : ℂ) :
    Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) (z • X.operator ∅) :=
  ((X.parity ∅).congr (by congr 1)).smul z

/-- **The coupling `F ⊗ x + z O ⊗ x k`** on one side of the interface. -/
abbrev sideCoupling (z : ℂ) : (cotangent (h+0) (t+1) q).SpaceAt P (h+0+(t+1)) :=
  bulkCoupling D hx hx' (P.ideal.mul_mem_right k hx) (by rw [map_mul, hx', hk])
    (operator_parity X z)

/-- **A source on an interface is a jump.** The bulk with the field `e` and the interface with the
source `f ⊗ k` are a theory with a defect if and only if the couplings `F ⊗ x + ½ O ⊗ x k` for
`u < 0` and `F ⊗ x - ½ O ⊗ x k` for `u > 0` are a theory with an interface. This is the coefficient
`-(k/2) sign u` of `O`. -/
theorem solution_wall_iff (hA : A.fields.Compatible) (hd : 0 < h+t)
    {δ : FiniteCoupling (r := 0) (s := 1) (cotangent (h+0) (t+1) q) A P}
    (hδ : NoMomenta (r := 0) (s := 1) δ) :
    HTProof.Defect.Solution (HTProof.Defect.Background.theory fun _ : Unit => X) A hd one_pos
        (consistent (fun _ : Unit => X) hF).compatible P (bulk (fun _ : Unit => X) hF hx hx')
          (defect (fun _ : Unit => X) δ (plainSources fun _ => k)
            (plainSources_even fun _ => hk)) ↔
      HTProof.Defect.Interface.Solution (cotangent (h+0) (t+1) q) A hd (cotangent_compatible _ _ _)
        P (sideCoupling X hx hx' hk (2 : ℂ)⁻¹) (sideCoupling X hx hx' hk (-(2 : ℂ)⁻¹)) δ := by
  have hb := X.base ∅
  have hO : (cotangent (h+0) (t+1) q).localClass (D.charge (X.operator ∅)) = 0 := by
    rw [X.closed, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, PairingData.localClass_derivative, smul_zero]
  have hz (z : ℂ) : (cotangent (h+0) (t+1) q).localClass (D.charge (z • X.operator ∅)) ⊗ₜ[ℂ]
      (x * (x * k)) = 0 := by
    rw [map_smul, map_smul, hO, smul_zero, zero_tmul]
  have hQW := D.closed_of_consistent hF
  obtain ⟨y, hy, hy'⟩ := hδ
  have hδ' : Wall.LettersFrom (Set.range Sum.inl) δ :=
    ⟨y, hy, fun k a c h => (Sum.isLeft_iff.mp (hy' k a c h)).imp fun _ h => h.symm⟩
  rw [HTProof.Defect.Interface.solution_iff_theory _ _ _ _ hA,
    solution_iff (fun _ : Unit => X) hF hx hx' hA hd one_pos _ _ ⟨y, hy, hy'⟩,
    isTheory_jump_iff D (Subalgebra.smul_mem _ hb _) (Subalgebra.smul_mem _ hb _) _ _ hx hx' _ _ hA
      hd hQW.1 hQW.2 hδ', inflow_plainSources, Fintype.sum_unique, and_iff_right (hz _),
    and_iff_right (hz _), ← sub_smul, show -(2 : ℂ)⁻¹ - (2 : ℂ)⁻¹ = -1 by norm_num, map_smul,
    map_smul, ← smul_tmul', smul_smul,
    show (-1 : ℂ) ^ (h+t) * -1 = (-1) ^ (h+0+(t+1)) by rw [← pow_succ]; congr 1]
  exact Eq.congr_left (add_comm _ _)

end Examples.SourcedWall

end HTProof.Pairing
end
