module

public import HTProof.Fields.WickAction
public import HTProof.Fields.PresentedCoupling

/-!
# The existence theorem for the heat kernel

Layer D, statements D2–D4 of `SPEC.md`, for a coupling `g` of a free HT theory which solves
the Maurer–Cartan equation `η(g) = 0`. All sums have the signs of Wick's theorem, `χ` and
`χ'` in section 4.3 of `SPEC.md`. In the brackets the sign `χ` amounts to the loop parameter
`loopSign (H+T) • ħ` (`wordBracket_sign`), which is `ħ` for `H+T` odd and `(-1)^((H+T)/2) ħ` for
`H+T` even. In Lean eta is written without `χ` and is taken at this loop parameter. The sign has
square one, so a zero of the eta function of Lean at the loop parameter `ħ` gives a theory with the
loop parameter `loopSign (H+T) • ħ`. With a topological direction the sign does not matter
(`eta_loopSign`).

For the heat kernel (`existence`): on every test field there is an effective action `W L` for each
scale `L > 0`. It is the limit of the regulated sums over connected graphs, for every presentation
of `g`, without counterterms. It tends to the integral of `g` as `L → 0`. The left side of the
regulated master equation is the sum over graphs of the terms with the heat kernel `K_L` on one edge
and of the terms with the differentiated fields. It tends to zero at every scale.

Conversely the master equation at a single scale implies `η(g) = 0`
(`wick_consistency`).

Earlier results, in Costello's formalism: Costello, arXiv:0706.1533, Theorem 15.2.1, who follows
Kontsevich, for Chern–Simons theories with `H = 0` and `T ≥ 2`, and arXiv:1303.2632, Theorem 5.2.1,
for four-dimensional Chern–Simons theory of a semisimple Lie algebra, and by section 0.16 there of
every Lie algebra with an invariant pairing; Wang–Williams, arXiv:2407.08667v3, Theorem 3.27, for
`T ≥ 2`; Li, arXiv:1612.01292, Theorem 3.15, for `(H,T) = (1,0)`; Grady–Li–Li, arXiv:1507.01812,
Theorem 3.10, for `(0,1)`, there on the circle. In Costello's formalism the failure of the master
equation is in general, up to a sign, the derivative of the effective action along a local
functional, the obstruction (arXiv:0706.1533, Proposition 12.0.3, for compact manifolds). It comes
from Laman graphs. Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, sections 2.5 and 6.3, found this
condition for their integrals. For the obstruction it is proved by Wang, arXiv:2401.08113, Theorem
6, Proposition 11 and Remark 12, for `T = 0`, by Wang–Williams, Propositions 3.20 to 3.22, and, with
the sum over all graphs, by Li–Wang, arXiv:2612.36741, Proposition 3.20, for BCOV theory on `ℂ^H`.
That the consistent deformations are in general the zeros of eta is stated by
Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, appendix "Maurer–Cartan Equations and Quantum
Field Theories", and by Gaiotto–Kulp–Wu, arXiv:2403.13049, section "Brackets and QFTs".
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open IntegralSum TestIntegral Filter Topology TensorProduct JetWord Koszul
open scoped Classical

section Loops

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} (G : PairingData ι H T)

/-- **The brackets of `SPEC.md`**, section 4.3. The bracket at the loop parameter `loopSign (H+T) • h`
is `(-1)^(H+T)` times the sum over the matchings which have a Laman graph and leave a letter. The
summand has the sign `wickOrder (H+T) m` for `m` pairs, the pairings with the sign which packs the
pairs (`wickFactor`), the contraction with the weight `I` (`wickJet`) and `h` to the number of
loops. -/
theorem wordBracket_sign (hd : 0 < H + T) (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ)
    (r : Fin (n + 1) → R) (h : R) :
    G.wordBracket hd x t r (loopSign (H + T) • h) = (-1 : ℂ) ^ (H + T) •
      ∑ p : Matching (JetWord.owner x),
        if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
          ((wickOrder (H + T) p.val.card *
              wickFactor (oddPlaces G.odd (labels x)) (G.fields.coeff (labels x)) p) •
            G.realizeClass (labels x ∘ freeLabel p)
              (jetClass _ _ (wickJet p T (tensorJets (jets x))))) ⊗ₜ[ℂ]
            (h ^ loops (n + 1) p.val.card * collect (degree G.odd ∘ x) t r Finset.univ)
        else 0 := by
  rw [wordBracket_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold output
  split
  · rename_i hp
    obtain ⟨hc, hL, -⟩ := hp
    have hb := edge_bound _ (hL.connected hd (Finset.card_pos.mpr hc))
    have hm := laman_degree _ hd hL
    have he : wickOrder (H + T) p.val.card = loopSign (H + T) ^ loops (n + 1) p.val.card := by
      rw [← wickOrder_laman]
      congr 1
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hb)
      obtain ⟨d, hd⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
      rw [hd, hb, Nat.add_sub_cancel] at hm
      rw [hd, hb, loops, show n + b + 1 - (n + 1) = b by omega]
      linarith
    rw [one_pow, one_smul, diagonal_laman _ hd hL, he, smul_pow, smul_mul_assoc, tmul_smul,
      map_smul, smul_tmul', smul_tmul', smul_smul, smul_smul]
    congr 2
    ring
  · rw [map_zero, zero_tmul, smul_zero]

/-- With a topological direction the brackets do not depend on the sign of the loop parameter. -/
theorem wordBracket_neg (hT : 1 ≤ T) (hd : 0 < H + T) (x : Fin (n + 1) → JetWord ι H)
    (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (h : R) :
    G.wordBracket hd x t r ((-1 : ℂ) • h) = G.wordBracket hd x t r h := by
  rw [wordBracket_sum, wordBracket_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Nat.even_or_odd (loops (n + 1) p.val.card) with hp | hp
  · rw [smul_pow, hp.neg_one_pow, one_smul]
  · have h0 : G.output (labels x) 1 p (tensorJets (jets x)) = 0 :=
      G.output_eq_zero _ _ p _ fun j K hj _ lam k q =>
        K.I_odd_loops hT (by rw [hj]; exact hp) lam 0 q
    rw [h0, map_zero, zero_tmul, zero_tmul]

/-- With a topological direction eta at the loop parameter `loopSign (H+T) • ħ` is eta at `ħ`,
because the weights of the graphs with an odd number of loops vanish. -/
theorem eta_loopSign (hT : 1 ≤ T) (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R)
    (g : G.SpaceAt P (H + T)) :
    (G.eta hd hG (P.withLoop (loopSign (H + T))) g).val = (G.eta hd hG P g).val := by
  obtain ⟨γ, _, Y, u, c, hq, hc, ht, he⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  rw [G.eta_eq hd hG (P.withLoop (loopSign (H + T))) g Y u c P.nil hq hc ht he,
    G.eta_eq hd hG P g Y u c P.nil hq hc ht he]
  change G.finiteEta hd (loopSign (H + T) • P.hbar) Y u c P.bound = _
  have hs : loopSign (H + T) = 1 ∨ loopSign (H + T) = -1 := by
    unfold loopSign
    split_ifs
    · exact neg_one_pow_eq_or ℂ _
    · exact Or.inl rfl
  rcases hs with h | h
  · rw [h, one_smul]
  · rw [h]
    simp only [finiteEta, etaOrder, wordBracket_neg G hT]

end Loops

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T) (P : Parameters R)
  (hG : G.fields.Compatible) (hd : 0 < H + T) (g : G.SpaceAt P (H + T))

/-- **The existence theorem** (D2, D4) for the heat kernel: a zero of eta defines a perturbative
theory at every scale. -/
theorem existence (h : G.eta hd hG (P.withLoop (loopSign (H + T))) g = 0)
    {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J) :
    ∃ W : ℝ → Response σ R, ∀ {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
      [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N),
      Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) ∧
      ∀ (X : G.Presentation P (H + T) g) (b : ℕ), P.ideal ^ b = ⊥ → ∀ L : ℝ, 0 < L →
        Tendsto (fun ε => p (value (regulated ε L)
          (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (wickOrder (H + T)) b)))
          (𝓝[>] 0) (𝓝 (p (W L))) ∧
        Tendsto (fun ε => p (value (defect ε L)
          (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (masterOrder (H + T)) b)))
          (𝓝[>] 0) (𝓝 0) := by
  refine ⟨G.wickAction φ P g hG hd, fun p => ⟨G.wickAction_small φ P g hG hd p, ?_⟩⟩
  intro X b hb L hL
  refine ⟨G.tendsto_wickAction φ P g hG hd X.word X.parity X.coeff hb X.degree_eq X.mem
    X.homogeneous X.presents hL p, ?_⟩
  have h1 := G.tendsto_wickDefect φ P g hG hd X.word X.parity X.coeff hb X.degree_eq X.mem
    X.homogeneous X.presents hL p
  rwa [(G.wick_consistency P g hG hd L hL).mp h φ, map_zero] at h1

end HTProof.Pairing.Operator.PairingData
end
