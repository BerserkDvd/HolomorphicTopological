module

public import HTProof.Fields.LinearPart
import HTProof.Fields.CoefficientFactors

/-!
# Changes of a coupling in the last order

Layer D, for statement D5 of `SPEC.md`, section 5. Let `𝔪` be the ideal of the parameters, and let
`J` be an ideal whose products with `𝔪` from both sides are zero. A change of the coupling with
coefficients in `J` does not change the vector field eta (`eta_perturb_small`), because every term
of eta has at least two inputs. So if `𝔪^(k+1) = 0`, eta depends on the coupling only up to the
order `k-1` (`eta_eq_of_last_order`), and a term of eta of the order `k` cannot be cancelled by a
change of the coupling in the order `k`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord OddExtension
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (g : G.SpaceAt P (H + T))

/-- **A perturbation in the last order does not change eta**: the coefficients of the perturbation
are in an ideal `J` whose products with the ideal of the parameters are zero. -/
theorem eta_perturb_small (J : Infinitesimals P)
    (hl : ∀ a ∈ J.ideal, ∀ b ∈ P.ideal, a * b = 0)
    (hr : ∀ a ∈ J.ideal, ∀ b ∈ P.ideal, b * a = 0)
    (x : G.Direction J (H + T)) :
    G.eta hd hG P (G.perturb g J x) = G.eta hd hG P g := by
  obtain ⟨A, _, U, u, a, hu, ha, eu, gu⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨B, _, V, v, b, hv, hb, ev, gv⟩ :=
    G.coupling_presentation P.parity J.ideal _ P.invol J.stable x.prop
  let X := Sum.elim U V
  let t := Sum.elim u v
  let c := Sum.elim a b
  let d := Sum.elim a (fun _ : B => (0 : R))
  have mem : ∀ i, c i ∈ P.ideal := Sum.rec ha fun j => J.le (hb j)
  have hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + t i) = (-1 : ℂ)^(H + T) := Sum.rec hu hv
  have ec := G.eta_eq hd hG P (G.perturb g J x) X t c P.nil hp mem (Sum.rec eu ev)
    (by simp only [X, c, present, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      perturb, ← gu, ← gv]; rfl)
  have ed := G.eta_eq hd hG P g X t d P.nil hp
    (Sum.rec ha fun _ => zero_mem _) (Sum.rec eu fun _ => by simp [d])
    (by simp [X, d, present, ← gu]; rfl)
  apply Subtype.ext
  rw [ec, ed, ← G.present_eta, ← G.present_eta]
  congr 1
  funext s
  let f := s.2.1
  by_cases h : ∀ i, c (f i) = d (f i)
  · have eq : c ∘ f = d ∘ f := funext h
    unfold etaCoeff
    rw [show c ∘ s.2.1 = d ∘ s.2.1 from eq]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hc : c (f i) ∈ J.ideal := by
    cases he : f i with
    | inl j => exact (hi (by rw [he]; rfl)).elim
    | inr j => exact hb j
  have hz : d (f i) = 0 := by
    cases he : f i with
    | inl j => exact (hi (by rw [he]; rfl)).elim
    | inr j => rfl
  obtain ⟨j, hj⟩ := exists_ne i
  unfold etaCoeff matchCoeff matchWeight
  rw [collect_eq_zero hl hr _ _ (r := c ∘ s.2.1) hj.symm hc (mem (f j)),
    collect_of_zero _ _ (c := d ∘ s.2.1) (Finset.mem_univ i) hz]

/-- **Eta in the order `k` depends only on the orders below `k`**, for `k ≥ 1`. Let the power `k+1`
of the ideal be zero. If two couplings differ by terms with coefficients in the power `k`, they have
the same eta. -/
theorem eta_eq_of_last_order {k : ℕ} (hk : 0 < k) (hn : P.ideal ^ (k + 1) = ⊥)
    (g' : G.SpaceAt P (H + T))
    (h : g'.val - g.val ∈ couplings P.parity G.odd H (P.ideal ^ k) (H + T)) :
    G.eta hd hG P g' = G.eta hd hG P g := by
  have le : P.ideal ^ k ≤ P.ideal := Ideal.pow_le_self hk.ne'
  have hl : ∀ a ∈ P.ideal ^ k, ∀ b ∈ P.ideal, a * b = 0 := by
    intro a ha b hb
    rw [← Ideal.mem_bot, ← hn, Submodule.pow_succ]
    exact Ideal.mul_mem_mul ha hb
  have hr : ∀ a ∈ P.ideal ^ k, ∀ b ∈ P.ideal, b * a = 0 := by
    intro a ha b hb
    rw [← Ideal.mem_bot, ← hn, Nat.add_comm, Submodule.pow_add _ hk.ne', Submodule.pow_one]
    exact Ideal.mul_mem_mul hb ha
  let J : Infinitesimals P :=
    ⟨P.ideal ^ k, le, map_ideal_power P.parity P.stable k, fun a ha b hb => hl a ha b (le hb)⟩
  let x : G.Direction J (H + T) := ⟨_, h⟩
  have hx : G.perturb g J x = g' := Subtype.ext (add_sub_cancel _ _)
  exact hx ▸ G.eta_perturb_small hd hG g J hl hr x

end HTProof.Pairing.Operator.PairingData
end
