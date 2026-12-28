module

public import HTProof.Fields.FiniteCouplingExistence
public import HTProof.Universal.Wall.FormValues

/-!
# The sums over graphs for a wall with different couplings on the two sides

Layer F, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate is zero. A family of words `b` for the bulk comes with a step function `j i` for
every word: the word `i` has the coefficient `j i false * c i` below the wall and `j i true * c i`
above it. The sums over graphs are those of statement D12, where the position of every bulk vertex
is integrated with the step function of its word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData Filter Topology
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t : ℕ}
  [Ring R] [Algebra ℂ R] {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : Family ι (h+0) R) (j : b.Index → Bool → ℂ) (y : Family (Label ι κ 0) h R)

/-- **The sum over connected graphs of a theory** with fewer than `N` vertices, for a family of
words with coefficients. The value `I n e` of a graph may depend on the tuple `e` of the words at
its `n` vertices, and `w m` is the sign of a graph with `m` edges. -/
def graphSum {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J) (ℏ : R)
    (b : Family ν H R) (I : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ) (w : ℕ → ℂ)
    (N : ℕ) : Response σ R :=
  w 0 • ∑ i, IntegralSum.value (I 1 fun _ => i) (φ.vertexTerm (b.coeff i) (b.word i)) +
    ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → b.Index,
      IntegralSum.value (I (k+2) e) (∑ p, w p.val.card •
        F.connectedTerm φ ℏ (b.word ∘ e) (b.parity ∘ e) (b.coeff ∘ e) p)

/-- The sum over the connected matchings for a tuple of words of a theory: for one word the vertex
without edges. The number `w m` is the sign of a graph with `m` edges. -/
def tupleSum {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J) (ℏ : R)
    (b : Family ν H R) (w : ℕ → ℂ) : {n : ℕ} → (Fin (n+1) → b.Index) → Expansion H T σ R
  | 0, e => w 0 • φ.vertexTerm (b.coeff (e 0)) (b.word (e 0))
  | _+1, e => ∑ p, w p.val.card •
      F.connectedTerm φ ℏ (b.word ∘ e) (b.parity ∘ e) (b.coeff ∘ e) p

/-- The sum over the graphs with vertices of both kinds. The value `I n e` of a graph may depend on
the tuple `e` of the words at its `n` vertices. -/
def mixedSum (φ : TestField G.odd (h+0) (t+1) σ J)
    (ψ : TestField A.odd h t σ J) (ℏ : R) (b : Family ι (h+0) R) (y : Family (Label ι κ 0) h R)
    (I : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ) (χ : Orientation) (N : ℕ) :
    Response σ R :=
  ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → b.Index ⊕ y.Index,
    Series.eval (I (k+2) e) (Finite.mixedTuple φ ψ ℏ b y χ e)

/-- The step functions of the vertices for a tuple of words of the bulk. -/
def bulkSteps {n : ℕ} (e : Fin n → b.Index) : Steps :=
  fun v => if hv : v < n then j (e ⟨v, hv⟩) else fun _ => 1

/-- The step functions of the vertices for a tuple of words of both kinds. -/
def mixedSteps {n : ℕ} (e : Fin n → b.Index ⊕ y.Index) : Steps :=
  fun v => if hv : v < n then Sum.elim j (fun _ _ => 1) (e ⟨v, hv⟩) else fun _ => 1

/-- **The regulated sum over connected graphs** with fewer than `N` vertices, with the signs of
Wick's theorem, for a wall. -/
def regulated (N : ℕ) (ε L : ℝ) : Response σ R :=
  graphSum G φ ℏ b (fun _ e => TestIntegral.regulatedWith (stepMap (bulkSteps b j e)) ε L)
      (wickOrder (h+0+(t+1))) N +
    graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => TestIntegral.regulated ε L)
      (wickOrder (h+t)) N +
    mixedSum φ ψ ℏ b y (fun _ e d => d.regulatedWith (stepMap (mixedSteps b j y e)) ε L)
      (wickOrientation h t 0 1) N

/-- The anomaly of the regulated sum. -/
def regulatedAnomaly (N : ℕ) (ε L : ℝ) : Response σ R :=
  graphSum G φ ℏ b (fun _ e => TestIntegral.regulatedAnomalyWith (stepMap (bulkSteps b j e))
      (stepDifferential (bulkSteps b j e)) ε L)
      (masterOrder (h+0+(t+1))) N +
    graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => TestIntegral.defect ε L)
      (masterOrder (h+t)) N +
    mixedSum φ ψ ℏ b y (fun _ e d => d.regulatedAnomalyWith (stepMap (mixedSteps b j y e))
      (stepDifferential (mixedSteps b j y e)) ε L)
      (masterOrientation h t 0 1) N

/-- **The sum over connected graphs** without the cut-off `ε`. -/
def action (N : ℕ) (L : ℝ) : Response σ R :=
  graphSum G φ ℏ b (fun _ e => TestIntegral.valueWith (stepMap (bulkSteps b j e)) L)
      (wickOrder (h+0+(t+1))) N +
    graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => TestIntegral.effective L)
      (wickOrder (h+t)) N +
    mixedSum φ ψ ℏ b y (fun _ e d => d.valueWith (stepMap (mixedSteps b j y e)) L)
      (wickOrientation h t 0 1) N

/-- The anomaly without the cut-off `ε`. -/
def anomaly (N : ℕ) (L : ℝ) : Response σ R :=
  graphSum G φ ℏ b (fun _ e => TestIntegral.anomalyWith (stepMap (bulkSteps b j e))
      (stepDifferential (bulkSteps b j e)) L)
      (masterOrder (h+0+(t+1))) N +
    graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (fun _ _ => TestIntegral.insertion L)
      (masterOrder (h+t)) N +
    mixedSum φ ψ ℏ b y (fun _ e d => d.anomalyWith (stepMap (mixedSteps b j y e))
      (stepDifferential (mixedSteps b j y e)) L)
      (masterOrientation h t 0 1) N

end HTProof.Pairing.Defect.Intrinsic.Wall
end
