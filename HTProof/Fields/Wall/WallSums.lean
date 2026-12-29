module

public import HTProof.Fields.FiniteCouplingVariation
public import HTProof.Fields.Wall.Copies
public import HTProof.Universal.Wall.Quantities

/-!
# The action and the anomaly of a wall

Layer D, for statement D13 of `SPEC.md`. The regulated sums over graphs for a wall converge without
counterterms, and so do their anomalies (`tendsto_regulated`, `tendsto_regulatedAnomaly`).

The limits, the action and the anomaly, have the same properties with the same proofs. They are
treated together: for `q : Quantity` the sum `q.wall` over the graphs for a wall is `Wall.action` or
`Wall.anomaly`. In the same way `q.family` and `q.coupling` are the action or the anomaly of
statement D12, for families of words and for couplings. The results of statement D12 which are used
for the wall are repeated in this form (`Quantity.coupling_eq`, `Quantity.coupling_natural`,
`Quantity.coupling_variation`). The sums for a wall have the following properties.

* The sums do not depend on the bound `N` for the number of vertices, if it is large enough
  (`Quantity.wall_stable`).
* They are linear in the step functions: a word of the bulk can be replaced by several copies whose
  step functions add up to the one of the word (`Quantity.wall_copy`).
* If all step functions are equal to one, they are the sums of statement D12 (`Quantity.wall_one`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul Filter Topology
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ}

/-! ### The limits of the regulated sums -/

section Regulated

variable {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
  (b : Family ι (h+0) R) (j : b.Index → Bool → ℂ) (y : Family (Label ι κ 0) h R) (hd : 0 < h+t)
  (N : ℕ) {L : ℝ} (hL : 0 < L) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W)

include hd hL

/-- **The regulated sums for a wall converge without counterterms.** -/
theorem Pairing.Defect.Intrinsic.Wall.tendsto_regulated :
    Tendsto (fun ε => p (regulated φ ψ ℏ b j y N ε L)) (𝓝[>] 0)
      (𝓝 (p (action φ ψ ℏ b j y N L))) := by
  simp only [regulated, action, map_add]
  exact ((graphSum_limit G φ ℏ b _ N (fun n e d => (d.step_cutoff hL _).1) p).add
    (graphSum_limit _ _ ℏ y _ N (fun n e d => d.cutoff hd hL) p)).add
      (mixedSum_limit φ ψ ℏ b y _ N (fun n e d _ => (d.step_cutoff hL _).1) p)

/-- The anomalies of the regulated sums for a wall converge. -/
theorem Pairing.Defect.Intrinsic.Wall.tendsto_regulatedAnomaly :
    Tendsto (fun ε => p (regulatedAnomaly φ ψ ℏ b j y N ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ ψ ℏ b j y N L))) := by
  simp only [regulatedAnomaly, anomaly, map_add]
  exact ((graphSum_limit G φ ℏ b _ N (fun n e d => (d.step_cutoff hL _).2) p).add
    (graphSum_limit _ _ ℏ y _ N (fun n e d => d.ward hd hL) p)).add
      (mixedSum_limit φ ψ ℏ b y _ N (fun n e d _ => (d.step_cutoff hL _).2) p)

end Regulated

namespace Quantity

variable (q : Quantity)

/-- The sign of a graph with vertices of both kinds, for the order of the propagators in Wick's
theorem. -/
def orientation (h t r s : ℕ) : Orientation := fun D B F => match q with
  | value => wickOrientation h t r s D B F
  | anomaly => masterOrientation h t r s D B F

/-! ### The sums of statement D12 -/

section Coupling

variable {r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- The action or the anomaly of statement D12 for families of words. -/
def family (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (N : ℕ) (L : ℝ) :
    Response σ R := match q with
  | value => Finite.action φ ψ ℏ b y N L
  | anomaly => Finite.anomaly φ ψ ℏ b y N L

/-- The action or the anomaly of statement D12 for couplings. -/
def coupling (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) (L : ℝ) : Response σ R :=
  match q with
  | value => FiniteCoupling.action φ ψ g δ L
  | anomaly => FiniteCoupling.anomaly φ ψ g δ L

/-- The action and the anomaly can be computed from all families of words which present the
couplings. -/
theorem coupling_eq (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P} {b : Family ι (h+r) R}
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : b.Small P) (h3 : b.value G = g.val)
    {y : Family (Label ι κ r) h R} (hy : Presents G A P y δ.val) {N : ℕ}
    (hN : Finite.vertexBound P b ≤ N) {L : ℝ} (hL : 0 < L) :
    q.coupling φ ψ g δ L = q.family φ ψ P.hbar b y N L := by
  cases q
  · exact FiniteCoupling.action_eq hG hA hd hc φ ψ (Family.presentation h1 h2 h3) hy hN hL
  · exact FiniteCoupling.anomaly_eq hG hA hd hc φ ψ (Family.presentation h1 h2 h3) hy hN hL

/-- The action and the anomaly commute with morphisms of parameter algebras. -/
theorem coupling_natural {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (f : Quantum.Change P Q) (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) {L : ℝ}
    (hL : 0 < L) : f.alg.toLinearMap.lTensor _ (q.coupling φ ψ g δ L) =
      q.coupling (P := Q) φ ψ (Quantum.transport G f g) (δ.transport f) L := by
  cases q
  · exact FiniteCoupling.action_natural hG hA hd hc φ ψ f g δ hL
  · exact FiniteCoupling.anomaly_natural hG hA hd hc φ ψ f g δ hL

/-- **D3 of statement D12**: the anomaly is minus the coefficient of a new odd parameter `θ` in the
action for the couplings shifted by `θ` times the vector field. -/
theorem coupling_variation (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) {L : ℝ} (hL : 0 < L) :
    anomaly.coupling φ ψ g δ L = -(OddExtension.coeff P.parity).lTensor _
      (value.coupling (P := P.extend) φ ψ (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
        (δ.shift (FiniteCoupling.eta hd hc g δ)) L) := by
  let B := Classical.choice (presentation_exists G P _ g)
  refine (FiniteCoupling.anomaly_eq hG hA hd hc φ ψ B δ.prop.choose_spec le_rfl hL).trans ?_
  exact FiniteCoupling.anomaly_variation hG hA hd hc φ ψ B δ.prop.choose_spec le_rfl hL

end Coupling

/-! ### The sums for a wall -/

section Wall

variable {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)

/-- **The action or the anomaly of a wall** for families of words. -/
def wall (b : Family ι (h+0) R) (j : b.Index → Bool → ℂ) (y : Family (Label ι κ 0) h R) (N : ℕ)
    (L : ℝ) : Response σ R := match q with
  | value => Wall.action φ ψ ℏ b j y N L
  | anomaly => Wall.anomaly φ ψ ℏ b j y N L

theorem wall_eq (b : Family ι (h+0) R) (j : b.Index → Bool → ℂ) (y : Family (Label ι κ 0) h R)
    (N : ℕ) (L : ℝ) : q.wall φ ψ ℏ b j y N L =
      graphSum G φ ℏ b (fun _ e => q.stepGraph (tupleSteps j e) L) (q.order (h+0+(t+1))) N +
        graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => q.smooth L)
          (q.order (h+t)) N +
        mixedSum φ ψ ℏ b y (fun _ e => q.stepDiagram (tupleSteps (Sum.elim j fun _ _ => 1) e) L)
          (q.orientation h t 0 1) N := by
  cases q <;> rfl

/-- The sums of statement D12 for a wall in the same form. -/
theorem family_eq (b : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) (N : ℕ) (L : ℝ) :
    q.family φ ψ ℏ b y N L =
      graphSum G φ ℏ b (fun _ _ => q.smooth L) (q.order (h+0+(t+1))) N +
        graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => q.smooth L)
          (q.order (h+t)) N +
        mixedSum φ ψ ℏ b y (fun _ _ => q.diagram .id .d L) (q.orientation h t 0 1) N := by
  rw [graphSum_const, graphSum_const, mixedSum_const]
  cases q <;> rfl

variable {L : ℝ} (hL : 0 < L)

include hL

/-- **The sums do not depend on the bound `N`** for the number of vertices, if it is large
enough. -/
theorem wall_stable {P : Parameters R} {b : Family ι (h+0) R} (j : b.Index → Bool → ℂ)
    {y : Family (Label ι κ 0) h R} (hb : b.Small P) (hy : SmallOnDefect P y) {N N' : ℕ}
    (hN : Finite.vertexBound P b ≤ N) (hN' : N ≤ N') :
    q.wall φ ψ ℏ b j y N' L = q.wall φ ψ ℏ b j y N L := by
  rw [wall_eq, wall_eq]
  exact sums_stable φ ψ ℏ _ hb hy hN hN' _ _
    (fun _ _ d hd => q.diagram_zero (mt (d.species one_pos) hd) _ _ hL) _ _

/-- **Copies of the bulk words** whose step functions add up to the given ones do not change the
sums. -/
theorem wall_copy {b' b : Family ι (h+0) R} {π : b'.Index → b.Index} {z : b'.Index → ℂ}
    (hb : b'.IsCopy b π z) {j' : b'.Index → Bool → ℂ} {j : b.Index → Bool → ℂ}
    (hj : IsSplitting π z j' j) (y : Family (Label ι κ 0) h R) (N : ℕ) :
    q.wall φ ψ ℏ b' j' y N L = q.wall φ ψ ℏ b j y N L := by
  have h1 : IsSplitting (Sum.map π (id : y.Index → y.Index)) (Sum.elim z fun _ => 1)
      (Sum.elim j' fun _ _ => 1) (Sum.elim j fun _ _ => 1) :=
    hj.sum (Q := fun _ _ => 1) fun a r => by simp
  rw [wall_eq, wall_eq]
  refine congrArg₂ (· + ·) (congrArg (· + _) (graphSum_copy G φ ℏ _ hb (fun n e d hs => ?_) N))
    (mixedSum_copy φ ψ ℏ _ hb (.refl y) (fun n e d hs => ?_) N)
  · exact q.stepGraph_sum hL d (by rw [hs]; exact hj.combination e)
  · exact q.stepDiagram_sum hL d (by rw [hs]; exact h1.combination e)

/-- **If all step functions are equal to one**, the sums are those of statement D12. -/
theorem wall_one (b : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) (N : ℕ) :
    q.wall φ ψ ℏ b (fun _ _ => 1) y N L = q.family φ ψ ℏ b y N L := by
  have h1 {K : Type} {n : ℕ} (e : Fin n → K) :
      stepMap (h := h) (t := t) (tupleSteps (fun _ _ => 1) e) = .id := by
    funext n a x
    have h2 (v r) : tupleSteps (fun _ _ => 1) e v r = 1 := by unfold tupleSteps; split <;> rfl
    simp [stepMap, weightMap, Steps.weight, h2, FormMap.id]
  have h3 {K : Type} {n : ℕ} (e : Fin n → K) :
      stepDifferential (h := h) (t := t) (tupleSteps (fun _ _ => 1) e) = .d := by
    funext n a
    rw [stepDifferential_eq, h1]
    rfl
  have h4 : (Sum.elim (fun _ _ => 1) fun _ _ => 1 : b.Index ⊕ y.Index → Bool → ℂ) = fun _ _ => 1 :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have h5 : q.graph (H := h+0) (T := t+1) .id .d L = q.smooth L :=
    funext fun d => q.graph_id (by omega) hL d
  rw [wall_eq, family_eq, h4]
  simp only [stepGraph, stepDiagram, h1, h3, h5]

end Wall

end Quantity
end HTProof
end
