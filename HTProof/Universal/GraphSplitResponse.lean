module

public import HTProof.Universal.GraphSplitTestMoment
public import HTProof.Universal.GraphSplitKirchhoff

/-!
# All holomorphic moments at a proper collision

Layer U, statement U8(d). The limiting Kirchhoff current on an outer
edge only sees the outer sources. On an inner edge, subtract the net
outgoing exterior current before applying the inner response. Combined
with integration by parts this evaluates the limit for any shift word.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n M s r a b H T : ℕ} {G : Graph (n + 1) M} (S : G.Split s r a b)
  {u : Fin a → ℝ} {τ : Fin b → ℝ}
  {B : Fin a → Fin s → ℂ} {D : Fin b → Fin r → ℂ}

/-- The limiting current with sources on all non-root vertices. -/
noncomputable def limitCurrent (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (ℓ : Fin n → ℂ) (e : Fin M) : ℂ :=
  let out := fun j => ∑ w, D j w * ℓ (S.vout w)
  Sum.elim (fun i => ∑ v, B i v * (ℓ (S.vin v) -
    ∑ j, (G.incidence (S.eout j) (S.vin v) : ℂ) * out j)) out (S.edge e)

noncomputable def limitResponse (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (e : Fin M) (v : Fin n) : ℂ := S.limitCurrent B D (Pi.single v 1) e

theorem mergeT_pos (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    {ε : ℝ} (he : 0 < ε) : ∀ e, 0 < S.mergeT (fun i => ε ^ 2 * u i) τ e := by
  intro e
  unfold mergeT
  rcases S.edge e with i | j
  · exact mul_pos (pow_pos he 2) (hu i)
  · exact hτ j

theorem tendsto_response (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hg : G.Connected) (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    {A : ℝ → Fin M → Fin n → ℂ}
    (hA : ∀ ε : ℝ, 0 < ε → G.IsResponse (S.mergeT (fun i => ε ^ 2 * u i) τ) (A ε))
    (e : Fin M) (v : Fin n) :
    Tendsto (fun ε => A ε e v) (𝓝[>] 0) (𝓝 (S.limitResponse B D e v)) := by
  let ℓ : Fin n → ℂ := Pi.single v 1
  let t := fun ε : ℝ => S.mergeT (fun i => ε ^ 2 * u i) τ
  have hsurj (ε : ℝ) (he : 0 < ε) : Function.Surjective (G.kirchhoff (t ε)) :=
    LinearMap.surjective_of_injective (G.kirchhoff_injective hg (S.mergeT_pos hu hτ he))
  choose! p hp using fun ε he => hsurj ε he ℓ
  obtain ⟨φ, hφ⟩ := LinearMap.surjective_of_injective (S.outer.kirchhoff_injective hout hτ)
    (fun j => ℓ (S.vout j))
  obtain ⟨ψ, hψ⟩ := LinearMap.surjective_of_injective (S.inner.kirchhoff_injective hin hu)
    (fun i => ℓ (S.vin i) -
      ∑ j, (G.incidence (S.eout j) (S.vin i) : ℂ) * S.outer.current τ φ j)
  have h := S.tendsto_current hin hout hu hτ ℓ p hp φ hφ ψ hψ
  have hh : Tendsto (fun ε => G.current (t ε) (p ε) e) (𝓝[>] 0)
      (𝓝 (S.limitCurrent B D ℓ e)) := by
    obtain ⟨i | j, rfl⟩ := S.edge.symm.surjective e
    · have hi := h.2 i
      rw [hB, hψ] at hi
      simpa only [limitCurrent, Equiv.apply_symm_apply, Sum.elim_inl, hD φ, hφ, ein, t] using hi
    · have hj := h.1 j
      rw [hD, hφ] at hj
      simpa only [limitCurrent, Equiv.apply_symm_apply, Sum.elim_inr, eout, t] using hj
  refine hh.congr' (eventually_nhdsWithin_of_forall fun ε he => ?_)
  change G.current (t ε) (p ε) e = A ε e v
  have hresp : G.IsResponse (t ε) (A ε) := hA ε he
  rw [hresp, hp ε he]
  simp [ℓ, Pi.single_apply]

/-- The holomorphic jet with the quotient Gaussian left in the integral. -/
noncomputable def quotientJet (R : Finset (Fin M × Fin T)) (τ : Fin b → ℝ)
    (A : Fin M → Fin n → ℂ) : (k : ℕ) → (Fin k → Fin M × Fin H) →
      ((Fin (n + 1) → Space H T) → ℂ) → ℂ
  | 0, _, f => S.outer.testMoment (S.restrictTest f) Fin.elim0 (S.outR R) τ
  | k + 1, q, f => ∑ v : Fin n, A (q 0).1 v *
      quotientJet R τ A k (Fin.tail q) (wirt v.castSucc (q 0).2 f)

/-- Scalar factorization for arbitrary words at fixed inner ratios and
exterior times. Neither the pin nor any of the letters must be inner. -/
theorem tendsto_testMoment (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hg : G.Connected) (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    {v : Fin (n + 1)} {f : (Fin (n + 1) → Space H T) → ℂ}
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    {k : ℕ} (q : Fin k → Fin M × Fin H) (R : Finset (Fin M × Fin T)) :
    Tendsto (fun ε : ℝ => ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ *
      G.testMoment f q R (S.mergeT (fun i => ε ^ 2 * u i) τ)) (𝓝[>] 0)
      (𝓝 (S.inner.sMoment H (S.inR R) u *
        S.quotientJet R τ (S.limitResponse B D) k q f)) := by
  induction k generalizing f with
  | zero =>
    rw [quotientJet]
    exact S.tendsto_testMoment_nil hin hout hg hu hτ hf q R
  | succ k ih =>
    choose! A hA using fun ε (he : 0 < ε) => G.exists_response hg (S.mergeT_pos hu hτ he)
    have h := tendsto_finsetSum Finset.univ fun i _ =>
      (S.tendsto_response hin hout hg hu hτ hB hD hA (q 0).1 i).mul
        (ih (hf.wirt i.castSucc (q 0).2) (Fin.tail q))
    rw [quotientJet, Finset.mul_sum]
    simp only [mul_left_comm (S.inner.sMoment H (S.inR R) u)]
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε he => ?_)
    have hp := S.mergeT_pos hu hτ he
    simp only [G.testMoment_succ (hA ε he) hp (G.lift_tame hg hp hf) q R, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end HTProof.Graph.Split
