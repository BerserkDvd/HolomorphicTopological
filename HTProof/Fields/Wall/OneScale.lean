module

public import HTProof.Fields.FiniteCouplingConsistency
public import HTProof.Fields.Wall.LeadingOrder
public import HTProof.Fields.Wall.Theorem

/-!
# One scale is enough

Layer D, D4 for a wall, for statement D13 of `SPEC.md`. If the anomaly of the effective action for a
wall vanishes on all test fields at one scale `L > 0`, then the three couplings are a zero of the
vector field, and so the anomaly vanishes at all scales (`consistency_one_scale`).

The proof is the one for statement D12 in `FiniteCouplingConsistency.lean`. Let `I` be the ideal of
the parameters, and suppose that the three components of the vector field have coefficients in
`I^m`. Modulo `I^(m+1)` the anomaly is, up to signs, the sum of the integrals of the components over
the two half spaces and the wall, and of the coefficient of `θ` in the graphs with vertices of both
kinds (`anomaly_leading`). Take probes on one side of the wall with as many letters as the longest
words of the two components in the bulk. They give zero on the graphs with vertices of both kinds
(`LeadingOrder.lean`). So the sums of the longest words have coefficients in `I^(m+1)`. By induction
on the number of letters this holds for the two components (`order_bulk`). Then the graphs with
vertices of both kinds are of higher order for every test field, and the component on the wall has
coefficients in `I^(m+1)`, too (`order_wall`). The ideal is nilpotent, so the three components are
zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul OddExtension Graph Operator.PairingData
open Oriented (OrderAt orderAt_iff orderAt_zero shorter_presentation deep_presentation)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {P : Parameters R} {h t m : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  {g : Bool → G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P} {L : ℝ} (hL : 0 < L)

section Words

variable (B : ∀ r, Presentation G P (h+0+(t+1)) (g r))
  (Z : ∀ r, Presentation G P (h+0+(t+1)+1) (bulkEta hG (dim_pos one_pos) (g r)))

/-- Words for the bulk coupling `g r`, shifted by `θ` times the vector field. -/
def shiftedWords (r : Bool) : Family ι (h+0) (Ext P.parity) :=
  .ofPresentation (Oriented.shift (B r) (Z r))

/-- The shifted coupling is small. -/
theorem shiftedWords_small (r) : (shiftedWords hG B Z r).Small P.extend :=
  (Oriented.shift (B r) (Z r)).mem

variable {Z}

/-- If the vector field has coefficients in `I^m`, then the coefficients of `θ` in the shifted
coupling are in `I^m`. -/
theorem shiftedWords_order (hZ : ∀ r i, (Z r).coeff i ∈ P.ideal^m) (r i) :
    coeff P.parity ((shiftedWords hG B Z r).coeff i) ∈ P.ideal^m :=
  G.extendCoeff_order P (B r).coeff (Z r).word (Z r).coeff (hZ r) i

/-- If the words of the vector field have at most `n` letters, up to words with coefficients in
`I^(m+1)`, then this holds for the shifted coupling, up to words of higher order. -/
theorem shiftedWords_len {n : ℕ}
    (hn : ∀ r i, ((Z r).word i).len ≤ n ∨ (Z r).coeff i ∈ P.ideal^(m+1)) (r i) :
    ((shiftedWords hG B Z r).word i).len ≤ n ∨ Deep P m ((shiftedWords hG B Z r).coeff i) := by
  have h3 := G.extendCoeff_deep P (B r).coeff (Z r).word (Z r).coeff (m := m)
  exact Sum.rec (fun i => .inr (h3 (.inl i) ((B r).mem i)))
    (fun i => (hn r i).imp_right (h3 (.inr i))) i

end Words

include hA hL

/-- **The leading order of the anomaly.** The bulk coupling is `g false` below the wall and `g true`
above it. Let the vector field have coefficients in `I^m`. Modulo `I^(m+1)` the anomaly is, up to
signs, the sum of the integrals of its components over the two half spaces and the wall, and of the
coefficient of `θ` in the graphs with vertices of both kinds. -/
theorem anomaly_leading (B : ∀ r, Presentation G P (h+0+(t+1)) (g r))
    {y : Family (Label ι κ 0) h R} (hy : Presents G A P y δ.val)
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (hm : 0 < m)
    (Z : ∀ r, Presentation G P (h+0+(t+1)+1) (bulkEta hG (dim_pos one_pos) (g r)))
    (W : Presentation (theory G.odd A 0) P (h+t+1) (eta hd (g false) (g true) δ))
    (hZ : ∀ r i, (Z r).coeff i ∈ P.ideal^m) (hW : ∀ i, W.coeff i ∈ P.ideal^m)
    {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) :
    let b := shiftedWords hG B Z
    let y' := Family.shift (theory G.odd A 0) P y (.ofPresentation W)
    ∃ N, -parameterCoeff p (effectiveAnomaly (g false) (g true) δ φ ψ L) =
      (-1 : ℂ)^(h+0+(t+1)+1) • G.sideIntegral φ false
          (parameterCoeff p (bulkEta hG (dim_pos one_pos) (g false)).val) +
        (-1 : ℂ)^(h+0+(t+1)+1) • G.sideIntegral φ true
          (parameterCoeff p (bulkEta hG (dim_pos one_pos) (g true)).val) +
        (-1 : ℂ)^(h+t+1) • integral G.odd A φ ψ
          (parameterCoeff p (eta hd (g false) (g true) δ).val) +
        parameterCoeff (p ∘ₗ coeff P.parity) (mixedSum φ ψ P.extend.hbar
          ((b false).add (b true)) y' (fun _ e d => d.valueWith (stepMap (mixedSteps _
            (sides (b false) (b true)) y' e)) L) (wickOrientation h t 0 1) N) := by
  intro b y'
  let N := Finite.vertexBound P.extend ((b false).add (b true))
  have h1 := graphSum_leading hm hp (shiftedWords_small hG B Z) (shiftedWords_order hG B hZ) N L φ
    (h+0+(t+1))
  have h2 := ((theory G.odd A 0).weightedExpansion_leading hm hp (test G.odd A φ ψ) (f := y')
    ((theory G.odd A 0).extendCoeff_order P _ _ _ hW)
      (Finite.unpaired_of_small (hy.shift W).small) _ (wickOrder_zero (h+t)) N L).trans
        ((congrArg (fun x => parameterCoeff _ ((integral G.odd A φ ψ).rTensor _ x))
          (hy.shift W).value_eq).trans
            (FiniteCoupling.parameterCoeff_shift p (theory G.odd A 0) _ δ.val _))
  have h3 (r) : parameterCoeff (p ∘ₗ coeff P.parity)
      ((G.sideIntegral φ r).rTensor _ ((b r).value G)) = _ :=
    (congrArg (fun x => parameterCoeff _ ((G.sideIntegral φ r).rTensor _ x))
      (Oriented.shift (B r) (Z r)).presents).trans
        (FiniteCoupling.parameterCoeff_shift p G _ (g r).val _)
  refine ⟨N, ?_⟩
  rw [anomaly_variation hG hA hd φ ψ (g false) (g true) δ hL, map_neg, neg_neg, shiftedAction,
    action_eq hG hA hd φ ψ (Oriented.shift (B false) (Z false)) (Oriented.shift (B true) (Z true))
      (hy.shift W) le_rfl hL, ← h3, ← h3, ← h2, ← h1, ← graphSum_const, ← map_add, ← map_add,
    parameterCoeff, parameterCoeff, LinearMap.lTensor_comp]
  rfl

omit [LinearOrder σ] [Fintype σ] [Fintype J] hA hL in
/-- **The order of two interactions from their longest words**, as in `Oriented.order_of_longest`.
The two have to be treated together, because the graphs contain vertices of both. -/
theorem order_of_longest {ν : Type} {H T d : ℕ} {F : PairingData ν H T} {z : Bool → F.SpaceAt P d}
    (Z : ∀ r, Presentation F P d (z r)) (hZ : ∀ r i, (Z r).coeff i ∈ P.ideal^m)
    (h0 : ∀ (n : ℕ) (Z : ∀ r, Presentation F P d (z r)), (∀ r i, (Z r).coeff i ∈ P.ideal^m) →
      (∀ r i, ((Z r).word i).len ≤ n+1 ∨ (Z r).coeff i ∈ P.ideal^(m+1)) →
      ∀ p : Module.Dual ℂ R, (∀ x ∈ P.ideal^(m+1), p x = 0) → ∀ (a : Fin (n+1) → ν)
        (q : Fin (n+1) × Fin H → ℂ) r,
          Probe.sample F ⟨n, a⟩ q (parameterCoeff p (z r).val) = 0) :
    ∃ Z : ∀ r, Presentation F P d (z r), ∀ r i, (Z r).coeff i ∈ P.ideal^(m+1) := by
  have h1 (n : ℕ) : ∀ Z : ∀ r, Presentation F P d (z r), (∀ r i, (Z r).coeff i ∈ P.ideal^m) →
      (∀ r i, ((Z r).word i).len ≤ n ∨ (Z r).coeff i ∈ P.ideal^(m+1)) →
      ∃ Z : ∀ r, Presentation F P d (z r), ∀ r i, (Z r).coeff i ∈ P.ideal^(m+1) := by
    induction n with
    | zero =>
      exact fun Z _ hn => ⟨Z, fun r i =>
        (hn r i).resolve_left (Nat.not_le.mpr ((Z r).word i).pos)⟩
    | succ n ih =>
      intro Z hZ hn
      choose Z' h2 h3 using fun r => shorter_presentation (Z r) (hZ r) (hn r)
        fun p hp a q => h0 n Z hZ hn p hp a q r
      exact ih Z' h2 h3
  exact h1 (Finset.univ.sup fun r => Finset.univ.sup fun i => ((Z r).word i).len) Z hZ fun r i =>
    .inl ((Finset.le_sup (f := fun i => ((Z r).word i).len) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun r => Finset.univ.sup fun i => ((Z r).word i).len)
        (Finset.mem_univ r)))

omit [LinearOrder σ] [Fintype σ] [Fintype J]

variable (h0 : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J),
    effectiveAnomaly (g false) (g true) δ φ ψ L = 0)
  (hw : OrderAt P (m+1) (eta hd (g false) (g true) δ).val)

include h0 hw

/-- **The components in the bulk.** If the anomaly is zero on all test fields and the vector field
has coefficients in `I^(m+1)`, then the coefficients of its components in the bulk are in `I^(m+2)`.
The test fields are probes on one side of the wall. -/
theorem order_bulk (hz : ∀ r, OrderAt P (m+1) (bulkEta hG (dim_pos one_pos) (g r)).val) :
    ∃ Z : ∀ r, Presentation G P (h+0+(t+1)+1) (bulkEta hG (dim_pos one_pos) (g r)),
      ∀ r i, (Z r).coeff i ∈ P.ideal^(m+2) := by
  obtain ⟨y, hy⟩ := δ.prop
  let B r := Classical.choice (presentation_exists G P _ (g r))
  choose Z hZ using fun r =>
    deep_presentation _ ⟨hz r, (bulkEta hG (dim_pos one_pos) (g r)).prop.2⟩
  obtain ⟨W, hW⟩ := deep_presentation _ ⟨hw, (eta hd (g false) (g true) δ).prop.2⟩
  refine order_of_longest Z hZ fun n Z hZ hn p hp a q above => ?_
  obtain ⟨N, h1⟩ := anomaly_leading hG hA hd hL B hy (sideProbe G.odd a q above) (.zero A.odd)
    m.succ_pos Z W hZ hW hp
  have h2 := congrArg (Grassmann.coeff (Probe.detector G.odd a (h+0) (t+1)).K) h1
  rw [h0 (sideProbe G.odd a q above) (.zero A.odd), integral_sideProbe, map_add, map_add,
    mixed_probe m.succ_pos hp (shiftedWords_small hG B Z) (shiftedWords_order hG B hZ)
      ((theory G.odd A 0).extendCoeff_order P y.coeff W.word W.coeff hW) _ _ _ _
        (shiftedWords_len hG B hn),
    LinearMap.zero_apply, smul_zero, map_zero, neg_zero, map_zero, add_zero (M := ℂ),
    add_zero (M := ℂ), sideIntegral_probe, sideIntegral_probe] at h2
  have h3 : (-1 : ℂ)^(h+0+(t+1)+1) • Grassmann.coeff (Probe.detector G.odd a (h+0) (t+1)).K
      (G.integratedClass (Probe.field G.odd a (t+1) q) (parameterCoeff p
        (bulkEta hG (dim_pos one_pos) (g above)).val)) = 0 := by
    rw [← map_smul, h2]
    cases above <;> simp
  unfold Probe.sample
  dsimp only
  rw [LinearMap.smul_apply, LinearMap.comp_apply,
    (smul_eq_zero.mp h3).resolve_left (pow_ne_zero _ (by norm_num)), smul_zero]

/-- **The component on the wall.** If the coefficients of the components in the bulk are in
`I^(m+2)`, then so are those of the component on the wall. -/
theorem order_wall
    (Z : ∀ r, Presentation G P (h+0+(t+1)+1) (bulkEta hG (dim_pos one_pos) (g r)))
    (hZ : ∀ r i, (Z r).coeff i ∈ P.ideal^(m+2)) :
    OrderAt P (m+2) (eta hd (g false) (g true) δ).val := by
  obtain ⟨y, hy⟩ := δ.prop
  let B r := Classical.choice (presentation_exists G P _ (g r))
  obtain ⟨W, hW⟩ := deep_presentation _ ⟨hw, (eta hd (g false) (g true) δ).prop.2⟩
  have hZ' (r i) : (Z r).coeff i ∈ P.ideal^(m+1) := Ideal.pow_le_pow_right (m+1).le_succ (hZ r i)
  refine (orderAt_iff _ _ _).mpr fun p hp => faithful G.odd A 1 _ fun φ ψ => ?_
  have hz (r) := (orderAt_iff _ _ _).mp (G.presented_mem _ _ _ ⟨_, _, _, _, _, (Z r).degree_eq,
    hZ r, (Z r).homogeneous, (Z r).presents⟩).1 p hp
  obtain ⟨N, h1⟩ := anomaly_leading hG hA hd hL B hy φ ψ m.succ_pos Z W hZ' hW hp
  rw [h0 φ ψ, mixed_deep m.succ_pos hp (shiftedWords_small hG B Z) (shiftedWords_order hG B hZ')
      ((theory G.odd A 0).extendCoeff_order P y.coeff W.word W.coeff hW) _ _ _ _ (fun r i =>
        (shiftedWords_len hG B (n := 0) (fun r i => .inr (hZ r i)) r i).resolve_left
          (Nat.not_le.mpr (JetWord.pos _))),
    hz, hz, map_zero, map_zero, map_zero, smul_zero, zero_add, zero_add, add_zero, neg_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by norm_num))

omit h0 hw

/-- **D4 for a wall.** Let `L > 0`. The anomaly at the scale `L` vanishes on all test fields if and
only if the three couplings are a zero of the vector field. So it is enough to know it at one
scale. -/
theorem consistency_one_scale (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J),
      effectiveAnomaly g₀ g₁ δ φ ψ L = 0) ↔
    bulkEta hG (dim_pos one_pos) g₀ = 0 ∧ bulkEta hG (dim_pos one_pos) g₁ = 0 ∧
      eta hd g₀ g₁ δ = 0 := by
  refine ⟨fun h0 => ?_, fun h0 _ _ _ _ _ φ ψ => (consistency hG hA hd).mpr h0 φ ψ L hL⟩
  let g : Bool → G.SpaceAt P (h+0+(t+1)) := fun r => match r with
    | false => g₀
    | true => g₁
  have ho (k : ℕ) : (∀ r, OrderAt P (k+1) (bulkEta hG (dim_pos one_pos) (g r)).val) ∧
      OrderAt P (k+1) (eta hd (g false) (g true) δ).val := by
    induction k with
    | zero =>
      unfold OrderAt
      rw [Nat.zero_add, Submodule.pow_one]
      exact ⟨fun r => (bulkEta hG (dim_pos one_pos) (g r)).prop.1, (eta hd g₀ g₁ δ).prop.1⟩
    | succ k ih =>
      obtain ⟨Z, hZ⟩ := order_bulk hG hA hd (g := g) hL h0 ih.2 ih.1
      exact ⟨fun r => (G.presented_mem _ _ _ ⟨_, _, _, _, _, (Z r).degree_eq, hZ r,
        (Z r).homogeneous, (Z r).presents⟩).1, order_wall hG hA hd (g := g) hL h0 ih.2 Z hZ⟩
  exact ⟨Subtype.ext (orderAt_zero fun k => (ho k).1 false),
    Subtype.ext (orderAt_zero fun k => (ho k).1 true),
    Subtype.ext (orderAt_zero fun k => (ho k).2)⟩

end HTProof.Pairing.Defect.Intrinsic.Wall
end
