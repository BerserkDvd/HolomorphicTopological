module

public import HTProof.Universal.Wall.LeafAnomaly
public import HTProof.Universal.Wall.FormRules
public import HTProof.Universal.Wall.LeafAlgebra

/-!
# The value and the anomaly as linear functionals

Layer U, for statement D13 of `SPEC.md`. For a graph with any number of vertices on the wall, also
none, the value and the anomaly, with the signs of Wick's theorem, are functions of a pair of forms:
the test form `b`, and a form `b'` which stands for its differential. A `LeafFunctional` is such a
function `J` which is linear on the pairs with absolutely convergent integrals and does not depend
on the order of the derivatives on the edges. The integrals converge if a smooth test form is
multiplied by powers of the function `jump L` of the heights, and `J` satisfies the rule for a leaf:
an additional vertex on the wall, joined to the vertex `v`, gives the factor `(-1)^(h+t)` and one
more function `jump L` of the height of `v`. If there are derivatives on the edge of the leaf, the
result is zero. The value (`valueFunctional`) and the anomaly (`anomalyFunctional`) are two such
functionals.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Graph.Defect Graph.Defect.Intrinsic Graph.Defect.Intrinsic.WallLeaf
open scoped Classical

variable {h t : ℕ}

/-- **A functional of graphs with leaves.** The number `J D G E u (b, b')` belongs to the graph `G`
with the vertices `D` on the wall, the edges `E` of the fields on the wall, the derivatives `u` on
the edges, the test form `b` and the form `b'` for its differential. -/
structure LeafFunctional (h t : ℕ) (L : ℝ) where
  J : ∀ {n m k : ℕ}, Finset (Fin n) → Graph n m → Finset (Fin m) → (Fin k → Fin m × Fin (h+0)) →
    TestForm n (h+0) (t+1) × TestForm n (h+0) (t+1) → ℂ
  Converges : ∀ {n m k : ℕ}, Finset (Fin n) → Graph n m → Finset (Fin m) →
    (Fin k → Fin m × Fin (h+0)) → TestForm n (h+0) (t+1) × TestForm n (h+0) (t+1) → Prop
  perm : ∀ {n m k k' : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) (u' : Fin k' → Fin m × Fin (h+0)) (p),
      (List.ofFn u).Perm (List.ofFn u') → J D G E u p = J D G E u' p
  sum : ∀ {n m k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) {I : Type} (S : Finset I) (c : I → ℂ)
    (p : I → TestForm n (h+0) (t+1) × TestForm n (h+0) (t+1)),
      (∀ i ∈ S, Converges D G E u (p i)) → Converges D G E u (∑ i ∈ S, c i • p i) ∧
        J D G E u (∑ i ∈ S, c i • p i) = ∑ i ∈ S, c i * J D G E u (p i)
  jump : ∀ {n m k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)), G.Connected → E ⊆ G.edgeSet D → Dᶜ.Nonempty →
      ∀ {a : TestForm n (h+0) (t+1)}, IsTestData a → ∀ k : ℕ → ℕ,
        Converges D G E u (jumpMap L k n a, jumpDifferential L k n a)
  leaf : ∀ {n m k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)), G.Connected → E ⊆ G.edgeSet D → Dᶜ.Nonempty →
      ∀ (v : Fin n) (l : List (Fin (h+0))) {a : TestForm n (h+0) (t+1)}, IsTestData a →
        ∀ k : ℕ → ℕ, J (leafMarks D) (G.withLeaf v) (E.map (Fin.succEmb m)) (leafWords l u)
          (jumpMap L (shiftLeaves k) (n+1) (leafForm a),
            jumpDifferential L (shiftLeaves k) (n+1) (leafForm a)) =
              if l = [] then leafSign h t * J D G E u (jumpMap L (moreLeaves k v) n a,
                jumpDifferential L (moreLeaves k v) n a) else 0

namespace Graph.Defect.Intrinsic

variable {n m k k' : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
  {u : Fin k → Fin m × Fin (h+0)} {u' : Fin k' → Fin m × Fin (h+0)} {L : ℝ}

/-- The order of the derivatives on the edges does not matter. -/
theorem wickDensity_perm (hu : (List.ofFn u).Perm (List.ofFn u')) (b : TestForm n (h+0) (t+1))
    (f : Fin m → Form (X n m h t 0 1) (Dir D m h t 0 1)) (z : Points D h t 0 1 m) :
    wickDensity D G u b f z = wickDensity D G u' b f z := by
  rw [wickDensity, wickDensity, G.lift.zFactor_perm hu]

theorem wickFaces_perm (hu : (List.ofFn u).Perm (List.ofFn u')) (b : TestForm n (h+0) (t+1)) :
    wickFaces D G E u b L = wickFaces D G E u' b L := by
  cases m with
  | zero => rfl
  | succ m => simp only [wickFaces, fixedFace, wickDensity_perm hu]

end Graph.Defect.Intrinsic

/-- Absolute convergence of all upper faces. -/
def FacesConverge {n k : ℕ} (D : Finset (Fin n)) : ∀ {m : ℕ}, Graph n m → Finset (Fin m) →
    (Fin k → Fin m × Fin (h+0)) → TestForm n (h+0) (t+1) → ℝ → Prop
  | 0, _, _, _, _, _ => True
  | _+1, G, E, u, b, L => ∀ e, FaceConverges D G E u b L e

/-- **The value** of a graph, with the sign of Wick's theorem. -/
def valueFunctional (h t : ℕ) {L : ℝ} (hL : 0 < L) : LeafFunctional h t L where
  J {n m k} D G E u p := ∫ x in cube m L, fixedValue D G E u p.1 x
  Converges D G E u p := ValueConverges D G E u p.1 L
  perm D G E u u' p hu := by simp only [fixedValue, wickDensity_perm hu]
  sum D G E u I S c p hp := by
    simp only [Prod.fst_sum, Prod.smul_fst]
    exact ⟨(fixedValue_sum c hp).1, (fixedValue_sum c hp).2.2⟩
  jump D G E u hg hE hu a ha κ := (value_jumpRegular hL u hg hE hu).jump κ ha
  leaf D G E u hg hE hu v l a ha κ := by
    refine (leaf_value_core hL hg hE hu v l ha κ).trans ?_
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]

/-- **The anomaly** of a graph, with the sign of Wick's theorem. -/
def anomalyFunctional (h t : ℕ) {L : ℝ} (hL : 0 < L) : LeafFunctional h t L where
  J {n m k} D G E u p := (-1)^totalWidth D h t 0 1 * wickAnomaly D G E u p.1 p.2 L
  Converges D G E u p := FacesConverge D G E u p.1 L ∧ ValueConverges D G E u p.2 L
  perm D G E u u' p hu := by
    simp only [wickAnomaly, wickFaces_perm hu, fixedValue, wickDensity_perm hu]
  sum {n m k} D G E u I S c p hp := by
    simp only [Prod.fst_sum, Prod.smul_fst, Prod.snd_sum, Prod.smul_snd]
    have h1 := fixedValue_sum c fun i hi => (hp i hi).2
    have h2 : FacesConverge D G E u (∑ i ∈ S, c i • (p i).1) L ∧
        wickFaces D G E u (∑ i ∈ S, c i • (p i).1) L =
          ∑ i ∈ S, c i * wickFaces D G E u (p i).1 L := by
      cases m with
      | zero => exact ⟨trivial, (Finset.sum_eq_zero fun i _ => mul_zero (c i)).symm⟩
      | succ m =>
        exact ⟨fun e => (fixedFace_sum c fun i hi => (hp i hi).1 e).1,
          wickFaces_sum c fun i hi => (hp i hi).1⟩
    refine ⟨⟨h2.1, h1.1⟩, ?_⟩
    simp only [wickAnomaly, h2.2, h1.2.2, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      mul_left_comm (c _)]
  jump {n m k} D G E u hg hE hu a ha κ := by
    refine ⟨?_, ((value_jumpRegular hL u hg hE hu).jump_d hL κ ha).1⟩
    cases m with
    | zero => trivial
    | succ m => exact fun e => (face_jumpRegular hL u hg hE hu e).jump κ ha
  leaf {n m k} D G E u hg hE hu v l a ha κ := by
    have h1 := leaf_anomaly_core (u := u) hL hg hE hu v l ha κ
    have h2 : totalWidth (leafMarks D) h t 0 1 = (h+t) + totalWidth D h t 0 1 := by
      rw [totalWidth, totalWidth, card_leafMarks]
      ring
    rw [h2, pow_add]
    refine (congrArg (_ * ·) h1).trans ?_
    split_ifs
    · rw [one_mul, leafSign, mul_assoc]
    · rw [zero_mul, mul_zero]

end HTProof
end
