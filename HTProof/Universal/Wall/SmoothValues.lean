module

public import HTProof.Universal.Wall.LinearValues
public import HTProof.Universal.Wall.Quantities
public import HTProof.Universal.Wall.SlopedFunctions

/-!
# The values of graphs with a smooth function in the test form

Layer U, for statement D13 of `SPEC.md`. Let the test form of a graph without vertices on the wall
be multiplied by a smooth function `S` of the positions. If `S` acts on the test forms by `M` and on
their differentials by `M'`, the value and the anomaly of the graph with the new test form are the
numbers `q.graph M M' L` for `q : Quantity` (`Quantity.graph_smooth`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open scoped Classical

variable {n m H T : ℕ}

/-- The function of graphs in which the test form is multiplied by a function of the positions. -/
def GraphFunction.weighted (V : GraphFunction n H T) (S : SlopedFunction n H T) :
    GraphFunction n H T := fun m s r E q b => V m s r E q fun x => (S x).fst • b x

theorem GraphFunction.Linear.weighted {V : GraphFunction n H T} {S : SlopedFunction n H T}
    (hV : V.Linear) (hS : IsSmooth S) : (V.weighted S).Linear := by
  intro m s r E q I J c a ha hb
  have h1 : (fun x => (S x).fst • (∑ i ∈ J, c i • a i) x) =
      ∑ i ∈ J, c i • fun x => (S x).fst • a i x := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [GraphFunction.weighted, h1]
  exact hV m s r E q J c _ (fun i => (hS.onForms (ha i)).1) (h1 ▸ (hS.onForms hb).1)

namespace TestIntegral

variable {w : ℕ → ℂ} {M M' : FormMap H T} {S : SlopedFunction (n+1) H T} (hS : IsSmooth S)
  (hM : ∀ b, onForms S (withDifferential b) = (M (n+1) b, M' (n+1) b)) {L : ℝ}
include hS hM

/-- **The value** with a smooth function in the test form. -/
theorem value_smooth :
    (graphFunction w (valueWith M L)).Agree ((graphFunction w (effective L)).weighted S) := by
  intro m s r E q b hb
  obtain ⟨h1, h2⟩ := hS.onForms hb
  have h3 : (fun x => (S x).fst • b x) = M (n+1) b := congrArg Prod.fst (h2.symm.trans (hM b))
  rw [GraphFunction.weighted, h3]
  rw [h3] at h1
  cases m with
  | zero =>
    cases n with
    | zero => simp only [graphFunction, hb, h1, dite_true]; rfl
    | succ n => rfl
  | succ m => simp only [graphFunction, hb, h1]; rfl

/-- **The anomaly** with a smooth function in the test form. -/
theorem anomaly_smooth (hd : 0 < H+T) (hL : 0 < L) :
    (graphFunction w (anomalyWith M M' L)).Agree ((graphFunction w (insertion L)).weighted S) := by
  intro m s r E q b hb
  obtain ⟨h1, h2⟩ := hS.onForms hb
  have h3 : (fun x => (S x).fst • b x) = M (n+1) b := congrArg Prod.fst (h2.symm.trans (hM b))
  have h4 : M' (n+1) b = Form.d (posFrame (n+1) H T) (M (n+1) b) := by
    rw [← h3]
    exact congrArg Prod.snd ((hM b).symm.trans h2)
  rw [GraphFunction.weighted, h3]
  rw [h3] at h1
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp only [graphFunction, hb, h1, dite_true, anomalyWith, h4]
      rw [vertexIntegral_d h1, mul_zero, neg_zero]
      rfl
    | succ n => rfl
  | succ m =>
    simp only [graphFunction, hb, h1]
    split_ifs with h
    · rw [insertion_edges hd hL _ _ h1, anomalyWith, h4]
      rfl
    · rfl

end TestIntegral

namespace Quantity

variable (q : Quantity) (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
include hd hL

/-- The value and the anomaly are linear in the test form. -/
theorem smooth_linear : TestIntegral.IsLinear (q.smooth L : TestIntegral H T → ℂ) := by
  cases q
  exacts [TestIntegral.effective_linear hd hL, TestIntegral.insertion_linear hd hL]

/-- **The value and the anomaly with a smooth function in the test form.** -/
theorem graph_smooth {w : ℕ → ℂ} {M M' : FormMap H T} {S : SlopedFunction (n+1) H T}
    (hS : IsSmooth S) (hM : ∀ b, onForms S (withDifferential b) = (M (n+1) b, M' (n+1) b)) :
    (TestIntegral.graphFunction w (q.graph M M' L)).Agree
      ((TestIntegral.graphFunction w (q.smooth L)).weighted S) := by
  cases q
  exacts [TestIntegral.value_smooth hS hM, TestIntegral.anomaly_smooth hS hM hd hL]

end Quantity

end HTProof
end
