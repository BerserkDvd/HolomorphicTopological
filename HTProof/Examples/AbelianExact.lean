module

public import HTProof.Examples.LoopValue

/-!
# The exact condition for abelian gauge theories without topological directions

Layer D, statement D6 of `SPEC.md`. Let `T = 0` and `H ≥ 1`. As in `AbelianAnomaly.lean` an odd
gauge field `c` is coupled to finitely many fields `X^i` of parities `s_i` and charges `q_i` by the
density `F = ∑ q_i Ψ_i c X^i`, where `Ψ_i` is the momentum of `X^i`. Over every parameter algebra

  `η(F ⊗ r) = - ε / (H+1)! · ∑_i (-1)^(s_i) q_i^(H+1) · [A] ⊗ ħ r^(H+1)`   (`abelian_eta_eq`),
  `A = ∑_π sign(π) ∂_{π(0)} c ⋯ ∂_{π(H-1)} c · c`   (`Abelian.anomalyClass`),

where `ε = -1` if `4` divides `H` and `ε = 1` if not. This is the eta function of Lean, without the
sign `χ` of `SPEC.md`. The operator `A` is not a total derivative, up to a constant
(`Abelian.anomalyClass_ne_zero`). So `F` defines a theory if and only if

  `∑_i (-1)^(s_i) q_i^(H+1) = 0`   (`abelian_iff`),

for bosonic (`s_i = 0`) and fermionic (`s_i = 1`) matter in any combination. For matter of one
parity this is `∑_i q_i^(H+1) = 0` (`abelian_uniform_iff`). So one charged field does not define a
theory in any dimension `H` (`abelian_single`). For `H = 1` these are the theorems `betaGamma_eta`,
`betaGamma_iff` and `betaGamma_single`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct
open scoped Classical

namespace Abelian

open HolomorphicGauge (Pairings term_field loop_value loop_cycle card_loops anomalySign)

variable {β : Type}

/-- The class `[∑_π sign(π) ∂_{π(0)} c ⋯ ∂_{π(H-1)} c · c]` of the gauge field `c`. -/
def anomalyClass (H : ℕ) (s : β → Bool) : In (free H s).odd H :=
  (free H s).localClass (gradientDet _ fun _ => .inl (.inl ()))

variable (s : β → Bool) {H : ℕ}

/-- The anomaly is not a total derivative, up to a constant: its symmetrized coefficient is
`(H+1)!`. -/
theorem anomalyClass_ne_zero : anomalyClass H s ≠ 0 := fun h => by
  have h1 := ((free H s).sum_gradientDet_eq_zero_iff (H := H) (α := Unit)
    (g := fun _ => .inl (.inl ())) (Function.injective_of_subsingleton _) (fun _ => rfl)
      fun _ => 1).mp (by rw [Fintype.sum_unique, one_smul]; exact h) fun _ => ()
  simp at h1

/-- The sum over the closed loops of the matter field `X^i` through `H+1` words is
`-(-1)^(s_i) ε [A]`. -/
theorem loopTerm_eq (hH : 0 < H) (i : β) : loopTerm s (fun _ : Fin (H + 1) => i) =
    (-(-1) ^ (s i).toNat * anomalySign H) • anomalyClass H s := by
  let F (p : Pairings H H) : In (free H s).odd H := value s (fun _ => i) p
  have h0 (p : Pairings H H) (hp : F p ≠ 0) : Joined p ∧ (graph p).Laman H 0 :=
    ⟨joined (output_ne hp), ((free H s).output_support _ p _ (output_ne hp)).1⟩
  have h1 : ∀ p ∈ Finset.univ.filter fun p : Pairings H H =>
      (p.val.card = H + 1 ∧ Joined p) ∧ (graph p).Laman H 0, F p =
        (-(-1) ^ (s i).toNat * anomalySign H * (H.factorial : ℂ)⁻¹) • anomalyClass H s := by
    intro p hp
    obtain ⟨-, ⟨hc, hj⟩, hL⟩ := Finset.mem_filter.mp hp
    obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
    have hσ := loop_cycle hJ (hL.connected hH (by omega))
    have hb : (free H s).pair (.inr (.inr i)) (.inl (.inr i)) = 1 := ite_eq_left rfl
    refine (term_field (G := free H s) (cotangent_compatible _ _ _) hH hb
      (c := fun _ => .inl (.inl ())) (fun _ => rfl) hJ).trans
        ((loop_value (cotangent_compatible _ _ _) hH hb (fun _ => rfl) hJ hσ).trans ?_)
    change ((if s i = true then 1 else -1) * _ * _) • anomalyClass H s = _
    cases s i <;> simp
  rw [loopTerm, ← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun p => Joined p ∧
    (graph p).Laman H 0) fun p _ => h0 p, Finset.filter_filter]
  simp only [← and_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_loops hH, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr H.factorial_ne_zero), mul_one]

/-- The sum of the brackets of `H+1` words, with the charges as coefficients. -/
theorem sum_loops [Fintype β] (hH : 0 < H) (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R] (r h : R) :
    ∑ e : Fin (H + 1) → β, (free H s).wordBracket hH (word H ∘ e) (fun _ => 0)
      (fun v => q (e v) • r) h = (-anomalySign H * ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1)) •
        anomalyClass H s ⊗ₜ[ℂ] (h * r ^ (H + 1)) := by
  simp only [bracket_loop]
  rw [← Fintype.sum_of_injective (fun (i : β) (_ : Fin (H + 1)) => i) Function.const_injective
    (fun i => loopTerm s (fun _ : Fin (H + 1) => i) ⊗ₜ[ℂ] (h * (q i • r) ^ (H + 1))) _
    (fun e he => ?_) fun i => by rw [collect_const], Finset.mul_sum, Finset.sum_smul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [loopTerm_eq s hH, smul_pow, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul]
    congr 1
    ring
  · rw [not_not.mp fun h => he ⟨e 0, funext (loopTerm_ne s hH h).2⟩, zero_tmul]

end Abelian

open Abelian (anomalyClass anomalyClass_ne_zero)
open HolomorphicGauge (anomalySign)

variable {β : Type} [Fintype β] {H : ℕ}

/-- **The anomaly of abelian gauge theory** in `H` holomorphic directions. For the density
`F = ∑ q_i Ψ_i c X^i` eta of `F ⊗ r` is `-ε / (H+1)! · ∑_i (-1)^(s_i) q_i^(H+1) · [A] ⊗ ħ r^(H+1)`,
where `A = ∑_π sign(π) ∂_{π(0)} c ⋯ ∂_{π(H-1)} c · c`, and `ε = -1` if `4` divides `H`, `ε = 1` if
not. -/
theorem abelian_eta_eq (hH : 0 < H) (s : β → Bool) (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R]
    (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    ((cotangent H 0 (Abelian.parity s)).eta hH (cotangent_compatible H 0 _) P
      ((cotangent H 0 (Abelian.parity s)).coupling P (Abelian.density_parity s hH q) hr he)).val =
        (-anomalySign H * ((H + 1).factorial : ℂ)⁻¹ * ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1)) •
          anomalyClass H s ⊗ₜ[ℂ] (P.hbar * r ^ (H + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [(Abelian.free (d + 1) s).eta_eq hH (cotangent_compatible _ _ _) P _ (Abelian.word (d + 1))
    (fun _ => 0) (fun i => q i • r)
    (P.nil_of_le (le_max_left P.bound (d + 3)))
    (Abelian.word_degree s hH) (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (Abelian.present_word s q r),
    PairingData.finiteEta, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))
      fun k _ hk => ?_]
  · refine (congrArg _ (Abelian.sum_loops s hH q r P.hbar)).trans ?_
    rw [smul_smul]
    congr 1
    ring
  · obtain ⟨Z, h0, hZ⟩ := Abelian.sum_brackets s hH (k + 1)
    refine (congrArg _ (hZ q r P.hbar)).trans ?_
    rw [h0 (by omega), zero_tmul, smul_zero, smul_zero]

/-- **Abelian gauge theories without topological directions, exactly.** Let `T = 0` and `H ≥ 1`,
and let the matter fields `X^i` have the parities `s_i` and the charges `q_i`. The density
`∑ q_i Ψ_i c X^i` defines a theory if and only if `∑_i (-1)^(s_i) q_i^(H+1) = 0`. -/
theorem abelian_iff (hH : 0 < H) (s : β → Bool) (q : β → ℂ) :
    (cotangent H 0 (Abelian.parity s)).Consistent (Abelian.density H s q) ↔
      ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0 := by
  refine ⟨fun h => ?_, abelian hH s q⟩
  have hr := Parameters.coupling_mem (H + 3)
  have h1 := (abelian_eta_eq hH s q _ hr rfl).symm.trans (congrArg Subtype.val (h.eta _ hr rfl))
  have h2 := (smul_eq_zero.mp (Operator.PairingData.zero_of_tmul
    (Operator.PairingData.parameter_ne_zero H) h1)).resolve_right (anomalyClass_ne_zero s)
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (HolomorphicGauge.anomalySign_ne_zero H))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-- Matter fields of one parity: the condition is `∑ q_i^(H+1) = 0`. -/
theorem abelian_uniform_iff (hH : 0 < H) (b : Bool) (q : β → ℂ) :
    (cotangent H 0 (Abelian.parity fun _ => b)).Consistent (Abelian.density H (fun _ => b) q) ↔
      ∑ i, q i ^ (H + 1) = 0 := by
  rw [abelian_iff hH, ← Finset.mul_sum, mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num))]

/-- One charged field does not define a theory without topological directions. -/
theorem abelian_single (hH : 0 < H) (b : Bool) {q : ℂ} (hq : q ≠ 0) :
    ¬(cotangent H 0 (Abelian.parity fun _ : Unit => b)).Consistent
      (Abelian.density H (fun _ => b) fun _ => q) := by
  rw [abelian_uniform_iff hH]
  simp [hq]

end HTProof.Pairing.Examples
end
