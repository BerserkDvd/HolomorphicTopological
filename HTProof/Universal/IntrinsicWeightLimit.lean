module

public import HTProof.Universal.IntrinsicWeightSymbol
public import HTProof.Universal.IntrinsicLocalFace

/-!
# The explicit limit of the boundary terms at fixed ratios of the times

Layer U, for section 7 of `SPEC.md`. `IntrinsicLocalFace.lean` shows that the boundary terms of a
tight graph, at the times `L u` and with the Jacobian of a face, have a limit as `L → 0`, given by
some jets of the test form. Here the test form is a scalar function times the volume at the last
vertex, and the limit is computed: it is the action of the polynomial `jointPoly` of
`IntrinsicWeightSymbol.lean` (`density_limit`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory MvPolynomial Filter Topology
open scoped Classical

section Limits

variable {n m h t r s : ℕ} {D : Finset (Fin n)}

/-- After the integration over the positions, and with the Jacobian of a face, the function `P`
tends to `c` at the times `L u` as `L → 0`. -/
def FixedLimit (P : Points D h t r s (m+1) → ℂ) (u : Times (m+1)) (c : ℂ) : Prop :=
  (∀ τ ∈ posTimes (m+1), Integrable (fun z => P (z, τ)) volume) ∧
    Tendsto (fun L : ℝ => L ^ m • integratePos P (L • u)) (𝓝[>] 0) (𝓝 c)

namespace FixedLimit

variable {P Q : Points D h t r s (m+1) → ℂ} {u : Times (m+1)} {c : ℂ}

theorem zero : FixedLimit (D := D) (h := h) (t := t) (r := r) (s := s) (fun _ => 0) u 0 := by
  refine ⟨fun _ _ => integrable_zero _ _ _, ?_⟩
  simp only [integratePos, integral_zero, smul_zero]
  exact tendsto_const_nhds

theorem congr (hP : FixedLimit P u c) (hu : ∀ i, 0 < u i)
    (he : ∀ z τ, τ ∈ posTimes (m+1) → P (z, τ) = Q (z, τ)) : FixedLimit Q u c := by
  refine ⟨fun τ hτ => (hP.1 τ hτ).congr (.of_forall fun z => he z τ hτ),
    hP.2.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)⟩
  exact congrArg (fun w : ℂ => L ^ m • w) (integral_congr_ae (.of_forall fun z =>
    he z (L • u) fun i => mul_pos hL (hu i)))

theorem mul (hP : FixedLimit P u c) (a : ℂ) : FixedLimit (fun z => a * P z) u (a * c) := by
  refine ⟨fun τ hτ => (hP.1 τ hτ).const_mul a, ?_⟩
  simpa only [integratePos, integral_const_mul, mul_smul_comm] using hP.2.const_mul a

theorem sum {ι : Type} [Fintype ι] {P : ι → Points D h t r s (m+1) → ℂ} {c : ι → ℂ}
    (hP : ∀ i, FixedLimit (P i) u (c i)) (hu : ∀ i, 0 < u i) :
    FixedLimit (fun z => ∑ i, P i z) u (∑ i, c i) := by
  refine ⟨fun τ hτ => integrable_finsetSum _ fun i _ => (hP i).1 τ hτ, ?_⟩
  refine (tendsto_finsetSum Finset.univ fun i _ => (hP i).2).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [integratePos, integral_finsetSum _ fun i _ => (hP i).1 (L • u) fun j =>
    mul_pos hL (hu j), Finset.smul_sum]

end FixedLimit

/-- The scalar function of a probe has a Gaussian envelope in the position of one vertex. -/
theorem scalar_enveloped (a : Probe n h t r s) :
    ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (a.scalar ∘ merge D h t r s) := by
  obtain ⟨v, hv⟩ := a.test.exists_enveloped
  have he : a.scalar ∘ merge D h t r s = fun z => ∑ I, scalarTrace n h t r s (monomial I) *
      (Form.coeff I a.a ∘ merge D h t r s) z := by
    funext z
    rw [Function.comp_apply, Probe.scalar, Form.eq_sum_coeff a.a _]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm, Function.comp_apply]
  rw [he]
  exact ⟨v, Enveloped.sum _ _ fun I _ => (pulled_envelope (hv I)).const_mul _⟩

theorem pull_root (v : Fin n) (x : Grassmann (Fin h ⊕ₗ Fin t)) :
    pullForm D m h t r s (pushTip v h t r s x) =
      Grassmann.ext (leftDir D m h t r s) (posEmbed (Grassmann.ext (fullTip v h t) x)) := by
  have he : (pullForm D m h t r s).comp (pushTip v h t r s) =
      (Grassmann.ext (leftDir D m h t r s)).comp
        (posEmbed.comp (Grassmann.ext (fullTip v h t))) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    change pullForm D m h t r s (pushTip v h t r s (θ i)) =
      Grassmann.ext (leftDir D m h t r s) (posEmbed (Grassmann.ext (fullTip v h t) (θ i)))
    rw [pushTip, ext_θ tip_inj, ext_θ (fullTip_inj v), pullForm, AlgHom.comp_apply, posEmbed_θ,
      posEmbed_θ, Grassmann.ext, ← left_eq]
    simp only [θ, ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι ℂ)
      (embed_pos D id (Fin.castAdd r) (Fin.castAdd s) v i).symm
  exact DFunLike.congr_fun he x

end Limits

variable {n m k l h t r s : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}

theorem pull_last : pullForm D m h t r s (rootVolume (Fin.last n) h t r s) =
    leftTest D m r s (lastSet n h t) := by
  rw [rootVolume, pull_root, leftTest, lastSet, monomial_map _ (fullTip_mono _)]
  rfl

variable (hg : G.Connected) (hd : D.Nonempty) (hl : Laman D G (G.edgeSet D) h t r s)
  {K : Finset (Fin (m+1))} (hk : K.card = m) {u : Times (m+1)} (hu : ∀ i, 0 < u i)
  {A : Fin (m+1) → Fin n → ℂ} {E : Fin (G.edgeSet D)ᶜ.card → Fin Dᶜ.card → ℂ}
  (hA : G.IsResponse u A) (hE : (G.contract D).IsResponse (u ∘ clocks D G) E)
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)

include hg hd hl hk hu hA hE

theorem paired_limit {f : JointSpace (n+1) Dᶜ.card h t r s → ℂ} {v : Fin (n+1)}
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) (I : Finset (PosDir (n+1) h t))
    (J : Finset (PosDir Dᶜ.card r s)) :
    FixedLimit (paired D G (clocks D G) (G.contract D) I J q w f K) u
      (∑ M, ∑ N, factor (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D (clocks D G) h t r s) M N * jointSymbol G (G.contract D) (clocks D G) I J
          (Defect.clocks M) (Defect.clocks N) q w f u A E) := by
  rw [show paired D G (clocks D G) (G.contract D) I J q w f K = _ from
    funext (paired_eq D G (clocks D G) (G.contract D) I J q w f K)]
  refine FixedLimit.sum (fun M => FixedLimit.sum (fun N => ?_) hu) hu
  by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
      (normalDir D (clocks D G) h t r s) M N = 0
  · simp only [factor, hz, zero_mul]
    exact FixedLimit.zero
  have hcard := (time_card D (clocks D G) K M N hz).2
  rw [hk] at hcard
  have hb := G.connected_contract D hg hd
  refine FixedLimit.mul ⟨fun τ hτ => ?_, ?_⟩ _
  · exact joint_fibre (clocks D G) I J _ _ q w (pin v) (hg.lift_append_pin v) hb
      (fun _ => one_pos) hf hτ
  · exact joint_limit (clocks D G) I J _ _ q w hg hb hu hf (balanced hd hl) hcard hA hE

/-- **The limit at fixed ratios of the times**, for a scalar probe with the volume at the last
vertex. It is the action of a polynomial in the momenta. The derivatives `x` in the shifts split
into the word `q` in the tangential and the word `w` in the normal directions. -/
theorem density_limit {c : ℕ} (x : Fin c → Fin (m+1) × Fin (h+r))
    (hx : ∀ z : Points D h t r s (m+1), G.lift.zFactor x (ambient D z) =
      G.lift.zFactor q (z.1.1, z.2) * (G.contract D).zFactor w (z.1.2, z.2 ∘ clocks D G))
    (a : Probe (n+1) h t r s) :
    FixedLimit (density D G (G.edgeSet D) h t r s x (a.scalarize (Fin.last n)).a K) u
      (phase D G h t r s (List.finRange (m+1)) * rootFactor n h t *
        action a (normalization D h r • rename (modeIndex D h r)
          (jointPoly D G (G.contract D) (clocks D G) u A E h t r s q w K))) := by
  obtain ⟨v, hv⟩ := scalar_enveloped (D := D) a
  have h1 : monomial (∅ : Finset (PosDir Dᶜ.card r s)) = 1 := by simp [monomial_sorted]
  have hp := (paired_limit hg hd hl hk hu hA hE q w hv (lastSet n h t) ∅).mul
    (normalization D h r * phase D G h t r s (List.finRange (m+1)))
  have he : phase D G h t r s (List.finRange (m+1)) * rootFactor n h t *
        action a (normalization D h r • rename (modeIndex D h r)
          (jointPoly D G (G.contract D) (clocks D G) u A E h t r s q w K)) =
      normalization D h r * phase D G h t r s (List.finRange (m+1)) *
        ∑ M, ∑ N, factor (output D h t r s K) (leftDir D (m+1) h t r s)
          (normalDir D (clocks D G) h t r s) M N * jointSymbol G (G.contract D) (clocks D G)
            (lastSet n h t) ∅ (Defect.clocks M) (Defect.clocks N) q w (a.scalar ∘ merge D h t r s)
            u A E := by
    simp only [jointSymbol_action D G (G.contract D) (clocks D G) q w u A E a.bounded, jointPoly,
      map_smul, map_sum, map_mul, ← smul_eq_C_mul, action_eq, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => by ring
  rw [he]
  refine hp.congr hu fun z τ hτ => ?_
  rw [density, paired, hx, restrict_zero D G _ hτ, h1, map_one, one_mul]
  change _ = normalization D h r * _ * coeff _ (pullForm D (m+1) h t r s
    (a.scalar _ • rootVolume (Fin.last n) h t r s) * _)
  rw [map_smul, pull_last, leftTest, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, map_mul (Grassmann.ext (leftDir D (m+1) h t r s)),
    mul_assoc (Grassmann.ext (leftDir D (m+1) h t r s) _)]
  simp only [Function.comp_apply, ambient]
  ring

end HTProof.Graph.Defect.Intrinsic
end
