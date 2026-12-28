module

public import HTProof.Fields.IntrinsicLift
public import HTProof.Universal.ExternalJets

/-!
# Test fields away from the defect

Layer F, for statement D12 of `SPEC.md`. The integral of a local operator over the bulk does not
change if the test field is translated (`integratedClass_translate`). The probes of
`ProbeField.lean` have their support in a ball around zero. So a translate of a probe (`farProbe`)
is zero near the defect, if the defect is not the whole space (`farProbe_away`). Together with the
zero field on the defect it gives the zero field for the letters on the defect, which contain the
normal derivatives of the bulk fields (`test_away`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Operator Filter Topology
open scoped Classical

namespace Pairing

variable {ι J σ : Type} [LinearOrder σ] {H T : ℕ}

/-- The test field translated by the vector `c`. -/
def TestField.translate {odd : ι → Bool} (φ : TestField odd H T σ J) (c : Space H T) :
    TestField odd H T σ J where
  fn i j x := φ.fn i j (x - c)
  smooth i j := (φ.smooth i j).comp (contDiff_id.sub contDiff_const)
  compact i j := (φ.compact i j).comp_homeomorph (Homeomorph.subRight c)
  forms := φ.forms
  params := φ.params
  parity i j hn := φ.parity i j fun h => hn (by rw [h]; rfl)

namespace Operator.PairingData

variable [Fintype σ] [Fintype J] (G : PairingData ι H T) (φ : TestField G.odd H T σ J)

/-- **The integral over the bulk is invariant under translations.** -/
theorem integratedClass_translate (c : Space H T) :
    G.integratedClass (φ.translate c) = G.integratedClass φ := by
  refine G.wordClass_ext fun w => ?_
  rw [G.integratedClass_word, G.integratedClass_word]
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun j _ =>
    congrArg (· • φ.coefficient w.label j) ?_)
  have h : (φ.translate c).remainderForm w.label j (fun _ => (0 : Fin 1))
      (Finsupp.toMultiset p).toList = fun x => φ.remainderForm w.label j (fun _ => 0)
        (Finsupp.toMultiset p).toList (x - fun _ => c) :=
    funext fun x => Finset.sum_congr rfl fun I _ => congrArg (· • _) (congrFun
      (positionWord_sub _ (Form.coeff I (φ.separated w.label j)) fun _ => c) _)
  rw [h]
  exact MeasureTheory.integral_sub_right_eq_self (vertexDensity _) _

/-- The integral of every local operator is zero if all components of the test field are zero. -/
theorem integratedClass_zero (h : ∀ i j, φ.fn i j = 0) : G.integratedClass φ = 0 := by
  refine G.wordClass_ext fun w => ?_
  rw [G.integratedClass_word]
  refine Finset.sum_eq_zero fun p _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  have h0 : φ.remainderForm w.label j (fun _ => (0 : Fin 1)) (Finsupp.toMultiset p).toList = 0 :=
    funext fun x => partialJet_separated_zero _ _ _ _ _ ⟨0, w.pos⟩ (by simp [h])
  simp [h0, vertexIntegral, vertexDensity]

end Operator.PairingData

namespace Defect

variable {κ : Type} {h t r s : ℕ}

/-- The function is zero in a neighbourhood of the defect. -/
def Away (h t r s : ℕ) (f : Space (h+r) (t+s) → ℂ) : Prop :=
  ∀ x : Space (h+r) (t+s), (∀ a : Fin r, x.1 (Fin.natAdd h a) = 0) →
    (∀ b : Fin s, x.2 (Fin.natAdd t b) = 0) → x ∉ tsupport f

/-- A probe, translated by a vector which is longer than the radius of its support. -/
def farProbe {k : ℕ} (odd : ι → Bool) (a : Fin (k+1) → ι) (T : ℕ) (p : Fin (k+1) × Fin H → ℂ) :
    TestField odd H T (Probe.Tags (k+1)) (Fin (k+1)) :=
  (Probe.field odd a T p).translate (fun _ => 5, fun _ => 5)

/-- **The translated probe is zero near the defect**, if the defect is not the whole space. -/
theorem farProbe_away (hc : 0 < r+s) {k : ℕ} (odd : ι → Bool) (a : Fin (k+1) → ι)
    (p : Fin (k+1) × Fin (h+r) → ℂ) (i : ι) (j : Fin (k+1)) :
    Away h t r s ((farProbe odd a (t+s) p).fn i j) := by
  intro x hx hy hn
  let c : Space (h+r) (t+s) := (fun _ => 5, fun _ => 5)
  have h1 : x - c ∈ tsupport ((Probe.field odd a (t+s) p).fn i j) :=
    tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) hn
  have h2 : ‖x - c‖ ≤ 4 := by
    simp only [Probe.field] at h1
    split at h1
    · exact mode_norm_le _ _ _ h1
    · simp at h1
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have h3 := (norm_le_pi_norm (x - c).2 (Fin.natAdd t ⟨0, by omega⟩)).trans
      ((norm_snd_le _).trans h2)
    rw [Prod.snd_sub, Pi.sub_apply, hy] at h3
    norm_num [c] at h3
  · have h3 := (norm_le_pi_norm (x - c).1 (Fin.natAdd h ⟨0, hr⟩)).trans ((norm_fst_le _).trans h2)
    rw [Prod.fst_sub, Pi.sub_apply, hx] at h3
    norm_num [c] at h3

namespace Intrinsic

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (hφ : ∀ i j, Away h t r s (φ.fn i j))

include hφ

/-- A test field which is zero near the defect and the zero field on the defect give the zero field
for the letters on the defect. -/
theorem test_away (i : Label ι κ r) (j : J) : (test G.odd A φ (.zero A.odd)).fn i j = 0 := by
  rcases i with ⟨i, b⟩ | i
  · change (if _ then Normal.trace b (φ.fn i j ∘ (split h t r s).symm) else 0) = 0
    split
    · funext x
      have h1 := (split h t r s).apply_symm_apply (x, 0)
      have h2 : φ.fn i j ∘ (split h t r s).symm =ᶠ[𝓝 (x, 0)] 0 :=
        (split h t r s).symm.continuous.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp (hφ i j _
            (fun a => congrFun (congrArg (fun z => z.2.1) h1) a)
            fun b => congrFun (congrArg (fun z => z.2.2) h1) b))
      exact (Normal.congr h2 _).eq_of_nhds.trans (congrFun (Normal.derive_zero _) _)
    · rfl
  · rfl

/-- The common test field for the graphs with both kinds of vertices is zero near the defect, if the
test field of the bulk is and the field on the defect is zero. -/
theorem ambientTest_away (i : ι ⊕ κ) (j : J) :
    Away h t r s ((ambientTest G A φ (.zero A.odd)).fn i j) := by
  rcases i with i | i
  · exact hφ i j
  · have h1 : (ambientTest G A φ (.zero A.odd)).fn (.inr i) j = 0 := by
      funext x
      simp [ambientTest, TestField.zero, Normal.extend, Normal.term]
    intro x _ _
    simp [h1]

end Intrinsic
end Defect
end Pairing
end HTProof
end
