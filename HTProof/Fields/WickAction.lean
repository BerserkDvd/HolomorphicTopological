module

public import HTProof.Universal.WickOrderSigns
public import HTProof.Fields.ScaledPairing
public import HTProof.Fields.Faithfulness

/-!
# The effective action with the signs of Wick's theorem

Layer D, statements D2, D3 and D4 of `SPEC.md`. The sum `effectiveAction` of `EffectiveAction.lean`
runs over the connected matchings. The term of a matching contains the sign which moves the pairs in
front of the remaining letters, the product of the pairings, and the integral `W_Γ`. In Wick's
theorem the propagators stand in front of the remaining fields as well. By `Wick.regulated_edges` in
`WickMaster.lean` this gives the factor `wickOrder (H+T) m` for a graph with `m` edges, the sign
`χ(m)` of `SPEC.md`. For `H+T` odd it is `1`. For `H+T` even it is `(-1)^(m(m-1)/2)`, which is not
multiplicative in `m`, so it cannot be absorbed in the coupling, in `ħ` or in the pairing.

This file defines the sum with the signs of Wick's theorem (`wickAction`) and proves D2, D3 and D4
for it: it is the limit of the regulated sums without counterterms (`tendsto_wickAction`), it tends
to the integral of the coupling at small scales (`wickAction_small`), its defect is minus the
`θ`-coefficient on the right of its value at `g + θ η(g)` (`wickDefect_variation`; this is the
coefficient on the left, as in D3, because the action is even, which is not a theorem here), and the
defect vanishes at one scale, or at every scale, if and only if eta vanishes (`wick_consistency`).
The defect of a graph is taken with the sign `masterOrder (H+T) m`, which is `χ'(m)` of `SPEC.md`.
With this sign it is a signed sum of the integrals with the heat kernel `K_L` on one edge and of the
integral with the differentiated fields, in Wick's order (`Wick.defect_edges`). `FeynmanSums.lean`
writes the regulated sums as sums over the connected matchings of these Feynman integrals. That the
sums are the operators `Q`, `ħΔ_L` and `½{ , }_L` applied to the functional `wickAction` is not
proved here.

For `H+T` even the sign is a sum of two characters,

  `(-1)^(m(m-1)/2) = (1-i)/2 · i^m + (1+i)/2 · (-i)^m`,

so `wickAction` is a linear combination of the effective actions with the pairing multiplied by
`i` and by `-i`. By `eta_scale` the vector fields of these two theories are `±i` times one vector
field, in which `ħ` is multiplied by `loopSign (H+T) = (-1)^((H+T)/2)`. This is the sign `χ` on
Laman graphs (`wickOrder_laman`), so the zeros of the eta function of `SPEC.md` are the consistent
couplings of the corrected action. For `H+T` odd the action is the one without the signs, and the
defect is minus the one without the signs.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord IntegralSum TestIntegral OddExtension TensorProduct Filter Topology
open Complex (I)
open scoped Classical

/-- The sign of the amplitude as a sum of two characters. -/
theorem wick_characters (m : ℕ) :
    (1 - I) / 2 * I ^ m + (1 + I) / 2 * (-I) ^ m = (-1) ^ (m * (m - 1) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero => ring
  | one =>
    rw [pow_one, pow_one]
    linear_combination -Complex.I_sq
  | more m h _ =>
    have h1 : (m + 2) * (m + 2 - 1) / 2 = m * (m - 1) / 2 + (2 * m + 1) := by
      have h2 : (m + 2) * (m + 2 - 1) = m * (m - 1) + 2 * (2 * m + 1) := by
        cases m with
        | zero => rfl
        | succ m => simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one]; ring
      omega
    rw [h1, pow_add (-1 : ℂ), ← h, (odd_two_mul_add_one m).neg_one_pow, pow_add I, pow_add (-I),
      neg_sq, Complex.I_sq]
    ring

/-- The sign of the defect as a sum of two characters. -/
theorem master_characters (m : ℕ) :
    (1 + I) / 2 * I ^ m + (1 - I) / 2 * (-I) ^ m = (-1) ^ (m * (m + 1) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero => ring
  | one =>
    rw [pow_one, pow_one]
    linear_combination Complex.I_sq
  | more m h _ =>
    have h1 : (m + 2) * (m + 2 + 1) / 2 = m * (m + 1) / 2 + (2 * m + 3) := by
      have h2 : (m + 2) * (m + 2 + 1) = m * (m + 1) + 2 * (2 * m + 3) := by ring
      omega
    rw [h1, pow_add (-1 : ℂ), ← h, (show Odd (2 * m + 3) from ⟨m + 1, by ring⟩).neg_one_pow,
      pow_add I, pow_add (-I), neg_sq, Complex.I_sq]
    ring

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)

section Expansion

variable [Fintype β] (h : R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)

/-- The connected expansion with a weight for each number of edges. -/
def weightedExpansion (s : ℕ → ℂ) (b : ℕ) : Expansion H T σ R :=
  s 0 • ∑ i, φ.vertexTerm (c i) (X i) + ∑ k ∈ Finset.range (b - 2),
    (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → β, ∑ p,
      s p.val.card • G.connectedTerm φ h (X ∘ e) (v ∘ e) (c ∘ e) p

theorem weightedExpansion_one (b : ℕ) :
    G.weightedExpansion φ h X v c (fun _ => 1) b = G.expansion φ h X v c b := by
  simp only [weightedExpansion, one_smul]
  rfl

theorem weightedExpansion_combine (s t : ℕ → ℂ) (y z : ℂ) (b : ℕ) :
    y • G.weightedExpansion φ h X v c s b + z • G.weightedExpansion φ h X v c t b =
      G.weightedExpansion φ h X v c (fun m => y * s m + z * t m) b := by
  simp only [weightedExpansion, smul_add, add_smul, mul_smul, Finset.smul_sum,
    Finset.sum_add_distrib, smul_comm y (_⁻¹ : ℂ), smul_comm z (_⁻¹ : ℂ)]
  abel

/-- Rescaling the pairing gives the character `κ^m` as weight. -/
theorem expansion_scale (κ : ℂ) (b : ℕ) :
    (G.scale κ).expansion φ h X v c b = G.weightedExpansion φ h X v c (fun m => κ ^ m) b := by
  rw [← weightedExpansion_one]
  simp only [weightedExpansion, one_smul, pow_zero, G.connectedTerm_scale κ]

end Expansion

/-- The factor of the loop parameter in the vector field of the corrected action. -/
def loopSign (d : ℕ) : ℂ := if Even d then (-1) ^ (d / 2) else 1

theorem loopSign_character {d : ℕ} (hd : Even d) {κ : ℂ} (hκ : κ ^ 2 = -1) :
    κ ^ d = loopSign d := by
  rw [loopSign, ite_eq_left hd, ← hκ, ← pow_mul, Nat.two_mul_div_two_of_even hd]

/-- A Laman graph with `b` loops has `1 + d b` edges. On these graphs the sign `wickOrder` is a power
of `loopSign`, so it only changes the loop parameter. -/
theorem wickOrder_laman (d b : ℕ) : wickOrder d (1 + d * b) = loopSign d ^ b := by
  rcases Nat.even_or_odd d with h | h
  · obtain ⟨k, rfl⟩ := h
    have h1 : (1 + (k + k) * b) * (1 + (k + k) * b - 1) / 2 = (1 + 2 * (k * b)) * (k * b) := by
      rw [Nat.add_sub_cancel_left, show (1 + (k + k) * b) * ((k + k) * b) =
        2 * ((1 + 2 * (k * b)) * (k * b)) by ring, Nat.mul_div_cancel_left _ two_pos]
    rw [wickOrder_even ⟨k, rfl⟩, h1, loopSign, ite_eq_left ⟨k, rfl⟩, pow_mul,
      show (k + k) / 2 = k by omega, (show Odd (1 + 2 * (k * b)) from ⟨k * b, by ring⟩).neg_one_pow,
      pow_mul]
  · rw [wickOrder_odd h, loopSign, ite_eq_right (Nat.not_even_iff_odd.mpr h), one_pow]

/-- If a Laman graph with `b` loops is contracted to a vertex and `m` edges are left, the sign of the
defect is the product of the signs of the two parts, up to `(-1)^d`. -/
theorem masterOrder_laman (d b m : ℕ) : masterOrder d (1 + d * b + m) =
    (-1) ^ d * (wickOrder d (1 + d * b) * wickOrder d m) := by
  rcases Nat.even_or_odd d with h | h
  · obtain ⟨k, rfl⟩ := h
    have h0 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have h1 : (1 + (k + k) * b + m) * (1 + (k + k) * b + m + 1) / 2 =
        m * (m - 1) / 2 + (2 * (m + k * b * (1 + m) + k * b * (k * b)) + (1 + k * b)) := by
      refine Nat.div_eq_of_eq_mul_right two_pos ?_
      rw [mul_add 2 (m * (m - 1) / 2), h0]
      cases m with
      | zero => simp only [Nat.zero_sub]; ring
      | succ m => rw [Nat.add_sub_cancel]; ring
    rw [wickOrder_laman, loopSign, ite_eq_left ⟨k, rfl⟩, masterOrder,
      show (k + k) / 2 = k by omega, wickOrder_even ⟨k, rfl⟩, pow_mul (-1 : ℂ) (k + k + 1),
      (show Odd (k + k + 1) from ⟨k, by ring⟩).neg_one_pow, h1, pow_add (-1 : ℂ) (m * (m - 1) / 2),
      pow_add (-1 : ℂ) (2 * _), pow_mul (-1 : ℂ) 2, pow_add (-1 : ℂ) 1, ← pow_mul,
      (show Even (k + k) from ⟨k, rfl⟩).neg_one_pow]
    norm_num
    ring
  · have h1 : Even ((d + 1) * ((1 + d * b + m) * (1 + d * b + m + 1) / 2)) := (h.add_one).mul_right _
    rw [wickOrder_odd h, wickOrder_odd h, masterOrder, h1.neg_one_pow, h.neg_one_pow]
    norm_num

variable (P : Parameters R) (g : G.SpaceAt P (H + T)) (hG : G.fields.Compatible) (hd : 0 < H + T)

/-- **The effective action with the signs of Wick's theorem.** -/
def wickAction (L : ℝ) : Response σ R :=
  if Even (H + T) then
    ((1 - I) / 2) • (G.scale I).effectiveAction φ P g (G.scale_compatible I hG) hd L +
      ((1 + I) / 2) • (G.scale (-I)).effectiveAction φ P g (G.scale_compatible (-I) hG) hd L
  else G.effectiveAction φ P g hG hd L

/-- The defect of the action with the signs of Wick's theorem. -/
def wickDefect (L : ℝ) : Response σ R :=
  if Even (H + T) then
    -(((1 + I) / 2) • (G.scale I).quantumDefect φ P g (G.scale_compatible I hG) hd L +
      ((1 - I) / 2) • (G.scale (-I)).quantumDefect φ P g (G.scale_compatible (-I) hG) hd L)
  else -G.quantumDefect φ P g hG hd L

section Presentation

variable [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ} (hm : P.ideal ^ m = ⊥)
  (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (X i) + v i) = (-1 : ℂ) ^ (H + T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i)
  (hx : G.present X c = g.val) {L : ℝ} (hL : 0 < L)

theorem wick_combine (h : R) (hT : Even (H + T)) (b : ℕ) :
    ((1 - I) / 2) • (G.scale I).expansion φ h X v c b +
      ((1 + I) / 2) • (G.scale (-I)).expansion φ h X v c b =
        G.weightedExpansion φ h X v c (wickOrder (H + T)) b := by
  rw [G.expansion_scale φ h X v c, G.expansion_scale φ h X v c, weightedExpansion_combine]
  congr 1
  funext k
  rw [wick_characters, wickOrder_even hT]

theorem master_combine (h : R) (hT : Even (H + T)) (b : ℕ) :
    -(((1 + I) / 2) • (G.scale I).expansion φ h X v c b +
      ((1 - I) / 2) • (G.scale (-I)).expansion φ h X v c b) =
        G.weightedExpansion φ h X v c (masterOrder (H + T)) b := by
  rw [G.expansion_scale φ h X v c, G.expansion_scale φ h X v c, weightedExpansion_combine,
    ← neg_one_smul ℂ, ← add_zero ((-1 : ℂ) • _),
    ← zero_smul ℂ (G.weightedExpansion φ h X v c (fun _ => 0) b), weightedExpansion_combine]
  congr 1
  funext k
  rw [master_characters, masterOrder, zero_mul, add_zero, pow_mul, hT.add_one.neg_one_pow,
    neg_one_mul]

theorem wick_odd (h : R) (hT : ¬Even (H + T)) (b : ℕ) : G.expansion φ h X v c b =
    G.weightedExpansion φ h X v c (wickOrder (H + T)) b := by
  rw [← weightedExpansion_one]
  congr 1
  funext k
  rw [wickOrder_odd (Nat.not_even_iff_odd.mp hT)]

theorem master_odd (h : R) (hT : ¬Even (H + T)) (b : ℕ) : -G.expansion φ h X v c b =
    G.weightedExpansion φ h X v c (masterOrder (H + T)) b := by
  rw [← weightedExpansion_one, ← neg_one_smul ℂ, ← add_zero ((-1 : ℂ) • _),
    ← zero_smul ℂ (G.weightedExpansion φ h X v c (fun _ => 0) b), weightedExpansion_combine]
  congr 1
  funext k
  rw [masterOrder, ((Nat.not_even_iff_odd.mp hT).add_one.mul_right _).neg_one_pow]
  ring

include hm hp hc ht hx hL

/-- D2: the corrected action is the sum over connected matchings with the weights `wickOrder`. -/
theorem wickAction_eq : G.wickAction φ P g hG hd L =
    value (effective L) (G.weightedExpansion φ P.hbar X v c (wickOrder (H + T)) m) := by
  unfold wickAction
  split_ifs with hT
  · rw [(G.scale I).effectiveAction_eq φ P g _ hd X v c hm hp hc ht hx hL,
      (G.scale (-I)).effectiveAction_eq φ P g _ hd X v c hm hp hc ht hx hL,
      ← G.wick_combine φ X v c P.hbar hT, map_add, map_smul, map_smul]
    rfl
  · rw [G.effectiveAction_eq φ P g _ hd X v c hm hp hc ht hx hL,
      ← G.wick_odd φ X v c P.hbar hT]
    rfl

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

/-- D2: it is the limit of the regulated sums, without counterterms. -/
theorem tendsto_wickAction :
    Tendsto (fun ε => p (value (regulated ε L)
      (G.weightedExpansion φ P.hbar X v c (wickOrder (H + T)) m))) (𝓝[>] 0)
      (𝓝 (p (G.wickAction φ P g hG hd L))) := by
  rw [G.wickAction_eq φ P g hG hd X v c hm hp hc ht hx hL]
  exact IntegralSum.cutoff _ p hd hL

/-- D3: the regulated defects, with the sign `masterOrder` of each graph, converge. -/
theorem tendsto_wickDefect :
    Tendsto (fun ε => p (value (defect ε L)
      (G.weightedExpansion φ P.hbar X v c (masterOrder (H + T)) m))) (𝓝[>] 0)
      (𝓝 (p (G.wickDefect φ P g hG hd L))) := by
  have h : G.wickDefect φ P g hG hd L = value (insertion L)
      (G.weightedExpansion φ P.hbar X v c (masterOrder (H + T)) m) := by
    unfold wickDefect
    split_ifs with hT
    · rw [(G.scale I).quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
        (G.scale (-I)).quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
        ← G.master_combine φ X v c P.hbar hT, map_neg, map_add, map_smul, map_smul]
      rfl
    · rw [G.quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
        ← G.master_odd φ X v c P.hbar hT, map_neg]
      rfl
  rw [h]
  exact IntegralSum.ward _ p hd hL

end Presentation

/-- D2: the small-scale limit is the integral of the coupling. -/
theorem wickAction_small {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N) :
    Tendsto (fun L => p (G.wickAction φ P g hG hd L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) := by
  unfold wickAction
  split_ifs with hT
  · have hk (κ : ℂ) : Tendsto (fun L => p ((G.scale κ).effectiveAction φ P g
        (G.scale_compatible κ hG) hd L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) :=
      (G.scale κ).action_small φ P g (G.scale_compatible κ hG) hd p
    have h1 := hk I
    have h2 := hk (-I)
    have h := (h1.const_smul ((1 - I) / 2)).add (h2.const_smul ((1 + I) / 2))
    have he : ((1 - I) / 2) • p ((G.integratedClass φ).rTensor R g.val) +
        ((1 + I) / 2) • p ((G.integratedClass φ).rTensor R g.val) =
          p ((G.integratedClass φ).rTensor R g.val) := by
      rw [← add_smul, show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, one_smul]
    rw [← he]
    simpa only [map_add, map_smul] using h
  · exact G.action_small φ P g hG hd p

section Variation

variable (z z' : G.SpaceAt P (H + T + 1)) {L : ℝ} (hL : 0 < L)

include hL

theorem actionVariation_smul (κ : ℂ) (h : z'.val = κ • z.val) :
    G.actionVariation φ P g hG hd z' L = κ • G.actionVariation φ P g hG hd z L := by
  obtain ⟨β, _, X, v, c, hp, hc, ht, hx⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨γ, _, Y, u, r, hq, _, hs, hy⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable z.prop
  have hs' (j : γ) : P.parity (κ • r j) = (-1 : ℂ) ^ u j • κ • r j := by
    rw [map_smul, hs, smul_comm]
  have hy' : G.present Y (fun j => κ • r j) = z'.val := by
    rw [h, ← hy]
    simp only [present, tmul_smul, Finset.smul_sum]
  have hl (k : ℕ) (e : Fin (k + 1) → β) (j : γ) :
      G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y j) (κ • r j) =
        κ • G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y j) (r j) := by
    rw [lastCoeff, lastCoeff, mul_smul_comm, smul_comm]
  rw [G.actionVariation_sum φ P g hG hd z L hL X v c Y u r hp hc ht hx hq hs hy,
    G.actionVariation_sum φ P g hG hd z' L hL X v c Y u (fun j => κ • r j) hp hc ht hx hq hs' hy',
    h, map_smul, smul_add, Finset.smul_sum]
  simp only [hl, map_smul, Finset.smul_sum, smul_comm κ]

/-- The defect in terms of the variations of the two rescaled theories, for `H+T` even. -/
theorem wickDefect_even (hT : Even (H + T)) :
    let z := G.eta hd hG (P.withLoop (loopSign (H + T))) g
    G.wickDefect φ P g hG hd L =
      ((1 - I) / 2) • (G.scale I).actionVariation φ P g (G.scale_compatible I hG) hd z L +
        ((1 + I) / 2) • (G.scale (-I)).actionVariation φ P g (G.scale_compatible (-I) hG) hd z L := by
  intro z
  have h (κ : ℂ) (hκ : κ ^ 2 = -1) :
      (G.scale κ).quantumDefect φ P g (G.scale_compatible κ hG) hd L =
        κ • (G.scale κ).actionVariation φ P g (G.scale_compatible κ hG) hd z L := by
    rw [(G.scale κ).ward_class φ P g _ hd L hL]
    refine (G.scale κ).actionVariation_smul φ P g _ hd z _ hL κ ?_
    rw [G.eta_scale κ hd hG P g, loopSign_character hT hκ]
  rw [wickDefect, ite_eq_left hT, h I Complex.I_sq, h (-I) (by rw [neg_sq, Complex.I_sq]),
    smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
  congr 2
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq

omit [LinearOrder σ] [Fintype σ] hL in
theorem eta_withLoop_odd (hT : ¬Even (H + T)) :
    (G.eta hd hG (P.withLoop (loopSign (H + T))) g).val = (G.eta hd hG P g).val := by
  obtain ⟨γ, _, Y, u, c, hq, hc, ht, he⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  rw [G.eta_eq hd hG (P.withLoop (loopSign (H + T))) g Y u c P.nil hq hc ht he,
    G.eta_eq hd hG P g Y u c P.nil hq hc ht he]
  change G.finiteEta hd (loopSign (H + T) • P.hbar) Y u c P.bound = _
  rw [loopSign, ite_eq_right hT, one_smul]

theorem wickDefect_odd (hT : ¬Even (H + T)) :
    G.wickDefect φ P g hG hd L = -G.actionVariation φ P g hG hd
      (G.eta hd hG (P.withLoop (loopSign (H + T))) g) L := by
  rw [wickDefect, ite_eq_right hT, G.ward_class φ P g hG hd L hL]
  congr 2
  exact Subtype.ext (G.eta_withLoop_odd P g hG hd hT).symm

/-- **D3 with the signs of Wick's theorem.** The defect of the corrected action is minus its
variation along eta, on the right, with the loop parameter multiplied by `loopSign (H+T)`. -/
theorem wickDefect_variation :
    G.wickDefect φ P g hG hd L = -(coeff P.parity).lTensor _ (G.wickAction φ P.extend
      (G.shiftCoupling P g (G.eta hd hG (P.withLoop (loopSign (H + T))) g)) hG hd L) := by
  by_cases hT : Even (H + T)
  · let z := G.eta hd hG (P.withLoop (loopSign (H + T))) g
    have h (κ : ℂ) : (G.scale κ).actionVariation φ P g (G.scale_compatible κ hG) hd z L =
        -(coeff P.parity).lTensor _ ((G.scale κ).effectiveAction φ P.extend
          (G.shiftCoupling P g z) (G.scale_compatible κ hG) hd L) := by
      rw [actionVariation, hT.add_one.neg_one_pow, neg_one_smul]
      rfl
    rw [G.wickDefect_even φ P g hG hd hL hT, h, h, wickAction, ite_eq_left hT, map_add, map_smul,
      map_smul, smul_neg, smul_neg, ← neg_add]
  · rw [G.wickDefect_odd φ P g hG hd hL hT, wickAction, ite_eq_right hT]
    simp only [actionVariation, (Nat.not_even_iff_odd.mp hT).add_one.neg_one_pow, one_smul]

end Variation

section Consistency

/-- A direction is zero if its leading part integrates to zero on all test fields. -/
theorem zero_of_leading (z : G.SpaceAt P (H + T + 1))
    (h : ∀ m : ℕ, 0 < m → z.val ∈ couplings P.parity G.odd H (P.ideal ^ m) (H + T + 1) →
      ∀ p : R →ₗ[ℂ] ℂ, (∀ y ∈ P.ideal ^ (m + 1), p y = 0) →
        ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
          p.lTensor _ ((G.integratedClass φ).rTensor R z.val) = 0) : z = 0 := by
  have hs {m : ℕ} (hm : 0 < m)
      (hmz : z.val ∈ couplings P.parity G.odd H (P.ideal ^ m) (H + T + 1)) :
      z.val ∈ couplings P.parity G.odd H (P.ideal ^ (m + 1)) (H + T + 1) := by
    have h' := hmz
    rw [couplings, Submodule.mem_inf] at hmz ⊢
    refine ⟨parameterCoeff_range _ (fun p hp => G.faithfulTests _ ?_), hmz.2⟩
    intro σ J _ _ _ φ
    have h0 := h m hm h' p hp φ
    rw [parameterCoeff_map, parameterCoeff, LinearMap.comp_apply, h0, map_zero]
  have hm (k : ℕ) : z.val ∈ couplings P.parity G.odd H (P.ideal ^ (k + 1)) (H + T + 1) := by
    induction k with
    | zero =>
      rw [Nat.zero_add, Submodule.pow_one]
      exact z.prop
    | succ k ih => exact hs (Nat.succ_pos k) ih
  have hb := P.nil_of_le P.bound.le_succ
  obtain ⟨β, _, X, v, c, _, hc, _, he⟩ :=
    G.coupling_presentation P.parity _ _ P.invol (OddExtension.map_ideal_power _ P.stable _)
      (hm P.bound)
  have hc' (i) : c i = 0 := Ideal.mem_bot.mp (hb ▸ hc i)
  apply Subtype.ext
  rw [← he]
  simp [present, hc']

/-- **D4 with the signs of Wick's theorem.** The corrected effective action satisfies the master
equation on all test fields at one positive scale if and only if `η(g) = 0`, where the loop
parameter is multiplied by `loopSign (H+T)`. -/
theorem wick_consistency (L : ℝ) (hL : 0 < L) :
    G.eta hd hG (P.withLoop (loopSign (H + T))) g = 0 ↔
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
        G.wickDefect φ P g hG hd L = 0 := by
  constructor
  · intro h σ J _ _ _ φ
    by_cases hT : Even (H + T)
    · rw [G.wickDefect_even φ P g hG hd hL hT, h,
        (G.scale I).actionVariation_zero φ P g _ hd L hL,
        (G.scale (-I)).actionVariation_zero φ P g _ hd L hL, smul_zero, smul_zero, add_zero]
    · rw [G.wickDefect_odd φ P g hG hd hL hT, h, G.actionVariation_zero φ P g hG hd L hL, neg_zero]
  · intro h
    refine G.zero_of_leading P _ fun m hm hz p hp σ J _ _ _ φ => ?_
    by_cases hT : Even (H + T)
    · have h0 := congrArg (p.lTensor _) (h φ)
      rw [G.wickDefect_even φ P g hG hd hL hT, map_add, map_smul, map_smul, map_zero,
        (G.scale I).actionVariation_mod φ P g _ hd _ L hL hm hz p hp,
        (G.scale (-I)).actionVariation_mod φ P g _ hd _ L hL hm hz p hp] at h0
      refine Eq.trans ?_ h0
      change _ = ((1 - I) / 2) • p.lTensor _ ((G.integratedClass φ).rTensor R _) +
        ((1 + I) / 2) • p.lTensor _ ((G.integratedClass φ).rTensor R _)
      rw [← add_smul, show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, one_smul]
    · have h0 := congrArg (p.lTensor _) (h φ)
      rw [G.wickDefect_odd φ P g hG hd hL hT, map_neg, map_zero, neg_eq_zero,
        G.actionVariation_mod φ P g hG hd _ L hL hm hz p hp] at h0
      exact h0

end Consistency

end HTProof.Pairing.Operator.PairingData
end
