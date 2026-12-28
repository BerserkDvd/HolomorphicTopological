module

public import HTProof.Fields.IntrinsicScaled
public import HTProof.Fields.IntrinsicEquations

/-!
# The orientation as a weight of the diagrams

Section 7 of `SPEC.md`. The orientation of a mixed sum multiplies the coefficient of each diagram
(`expansion_orient`). At small scales only the tight diagrams contribute. So the mixed part of the
equation of the defect depends only on the values of the orientation on tight diagrams
(`mixedEta_congr`), and it is linear in the orientation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Graph
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]

/-- Multiply the coefficient of each diagram by the value of the orientation. -/
def orient (χ : Orientation) : Mixed h t r s σ R →ₗ[ℂ] Mixed h t r s σ R :=
  Finsupp.lsum ℂ fun d => χ d.D d.G d.E • Finsupp.lsingle d

omit [LinearOrder σ] [Fintype σ] in
theorem orient_single (χ : Orientation) (d : Diagram h t r s) (z : Response σ R) :
    orient χ (Finsupp.single d z) = χ d.D d.G d.E • Finsupp.single d z := by
  simp [orient]

omit [LinearOrder σ] [Fintype σ] in
theorem eval_orient (χ : Orientation) (f : Diagram h t r s → ℂ) (x : Mixed h t r s σ R) :
    Series.eval f (orient χ x) = Series.eval (fun d => χ d.D d.G d.E * f d) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d z =>
    rw [orient_single, map_smul]
    simp [Series.eval, smul_smul]

theorem orient_edgeWord {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (χ : Orientation)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (q : List (Fin m × Fin (h+r)))
    (l : List (Fin k × Fin (h+r))) :
    orient χ (edgeWord φ D hd hu a w b B hg hk E he q l) =
      χ D B E • edgeWord φ D hd hu a w b B hg hk E he q l := by
  cases m with
  | zero => exact (map_zero (orient χ)).trans (smul_zero _).symm
  | succ m => simp only [edgeWord, map_sum, orient_single, Finset.smul_sum]

theorem orient_polynomial {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (χ : Orientation)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (P : EdgeJets m (Fin k) (h+r)) :
    orient χ (polynomial φ D hd hu a w b B hg hk E he P) =
      χ D B E • polynomial φ D hd hu a w b B hg hk E he P := by
  simp only [polynomial, map_sum, map_smul, orient_edgeWord, Finset.smul_sum, smul_comm (χ D B E)]

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}

theorem orient_term (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (v : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    orient χ (term D hd hu G A F (fun _ _ _ => 1) ℏ x v c p) = term D hd hu G A F χ ℏ x v c p := by
  unfold term
  split
  · dsimp only
    rw [one_mul, map_smul, orient_polynomial, smul_smul, mul_comm]
  · exact map_zero _

variable (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ χ' : Orientation)

/-- The orientation multiplies the coefficient of each diagram. -/
theorem expansion_orient (b : ℕ) : orient χ (expansion φ ψ B Y (fun _ _ _ => 1) b) =
    expansion φ ψ B Y χ b := by
  have hq {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
      orient χ (tuple φ ψ B Y (fun _ _ _ => 1) e) = tuple φ ψ B Y χ e := by
    unfold tuple
    split
    · simp only [map_sum, orient_term]
    · exact map_zero _
  simp only [expansion, order, map_sum, map_smul, hq]

/-- The expansion is linear in the orientation. -/
theorem expansion_combine (b : ℕ) (y z : ℂ) :
    y • expansion φ ψ B Y χ b + z • expansion φ ψ B Y χ' b =
      expansion φ ψ B Y (fun D F E => y * χ D F E + z * χ' D F E) b := by
  have h (x : Mixed h t r s σ R) : orient (fun D F E => y * χ D F E + z * χ' D F E) x =
      y • orient χ x + z • orient χ' x := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add x x' hx hx' => simp only [map_add, hx, hx', smul_add]; abel
    | single d x => simp only [orient_single, add_smul, mul_smul]
  rw [← expansion_orient φ ψ B Y χ, ← expansion_orient φ ψ B Y χ', ← h, expansion_orient]

variable {χ χ'}

/-- Only the values of the orientation on graphs with both kinds of vertices enter. -/
theorem expansion_congr (hχ : ∀ d : Diagram h t r s, χ d.D d.G d.E = χ' d.D d.G d.E) (b : ℕ) :
    expansion φ ψ B Y χ b = expansion φ ψ B Y χ' b := by
  have h : orient χ = (orient χ' : Mixed h t r s σ R →ₗ[ℂ] Mixed h t r s σ R) := by
    unfold orient
    congr 1
    funext d
    exact congrArg (· • Finsupp.lsingle d) (hχ d)
  rw [← expansion_orient, ← expansion_orient φ ψ B Y χ', h]

variable (hc : 0 < r+s)

include hc in
/-- The collisions of a mixed sum depend only on the orientation of the tight diagrams. -/
theorem collision_congr (hχ : ∀ d : Diagram h t r s, d.Tight → χ d.D d.G d.E = χ' d.D d.G d.E)
    (b : ℕ) : (expansion φ ψ B Y χ b).collision = (expansion φ ψ B Y χ' b).collision := by
  rw [← expansion_orient, ← expansion_orient φ ψ B Y χ', Series.collision, Series.collision,
    eval_orient, eval_orient]
  refine congrArg (fun f => Series.eval f _) (funext fun d => ?_)
  by_cases hd : d.Tight
  · rw [hχ d hd]
  · rw [d.collision_zero hc hd, mul_zero, mul_zero]

/-- **The mixed part of the equation of the defect depends only on the orientation of the tight
diagrams.** -/
theorem mixedEta_congr (hχ : ∀ d : Diagram h t r s, d.Tight → χ d.D d.G d.E = χ' d.D d.G d.E) :
    mixedEta B Y χ hc = mixedEta B Y χ' hc := by
  rw [← sub_eq_zero]
  refine ((sum_eq_zero_iff G A hc (0 : In G.odd (h+r) ⊗[ℂ] R) _).mp fun φ ψ => ?_).2
  rw [map_zero, zero_add, map_sub, ← obstruction_eta, ← obstruction_eta, sub_eq_zero]
  exact collision_congr φ ψ B Y hc hχ P.bound

theorem mixedEta_smul (c : ℂ) :
    mixedEta B Y (fun D F E => c * χ D F E) hc = c • mixedEta B Y χ hc := by
  rw [← sub_eq_zero]
  refine ((sum_eq_zero_iff G A hc (0 : In G.odd (h+r) ⊗[ℂ] R) _).mp fun φ ψ => ?_).2
  have he : expansion φ ψ B Y (fun D F E => c * χ D F E) P.bound =
      c • expansion φ ψ B Y χ P.bound := by
    rw [← add_zero (c • _), ← zero_smul ℂ (expansion φ ψ B Y χ P.bound), expansion_combine]
    refine expansion_congr φ ψ B Y (fun d => ?_) _
    ring
  rw [map_zero, zero_add, map_sub, map_smul, ← obstruction_eta, ← obstruction_eta, sub_eq_zero]
  unfold obstruction
  rw [he]
  exact map_smul _ _ _

/-- **Rescaling** the coupling and the pairings gives the character `u^b α^x β^y` as weight in the
mixed part of the equation of the defect. -/
theorem mixedEta_scale (u α β : ℂ) {g' : (G.scale α).SpaceAt P (h+r+(t+s))}
    {δ' : Coupling G.odd (A.scale β) P r}
    (hg : (G.scale α).present B.word (fun i => u • B.coeff i) = g'.val)
    (hδ : (theory G.odd (A.scale β) r).present Y.word (fun i => (1 : ℂ) • Y.coeff i) = δ'.val) :
    mixedEta (G := G.scale α) (A := A.scale β) (scaled (F := G) (F' := G.scale α) u rfl B hg)
        (scaled (F := theory G.odd A r) (F' := theory G.odd (A.scale β) r) 1 rfl Y hδ) χ hc =
      mixedEta B Y (weighted u α β χ) hc := by
  let x : Local G.odd A r ⊗[ℂ] R := mixedEta (G := G.scale α) (A := A.scale β)
    (scaled (F := G) (F' := G.scale α) u rfl B hg)
    (scaled (F := theory G.odd A r) (F' := theory G.odd (A.scale β) r) 1 rfl Y hδ) χ hc
  have h0 : x - mixedEta B Y (weighted u α β χ) hc = 0 := by
    refine ((sum_eq_zero_iff G A hc (0 : In G.odd (h+r) ⊗[ℂ] R) _).mp fun φ ψ => ?_).2
    have h1 : obstruction (G := G.scale α) (A := A.scale β) φ ψ
        (scaled (F := G) (F' := G.scale α) u rfl B hg)
        (scaled (F := theory G.odd A r) (F' := theory G.odd (A.scale β) r) 1 rfl Y hδ) χ =
          (integral G.odd A φ ψ).rTensor R x :=
      obstruction_eta (G := G.scale α) (A := A.scale β) φ ψ _ _ χ hc
    rw [map_zero, zero_add, map_sub, ← h1, ← obstruction_eta, sub_eq_zero]
    exact congrArg Series.collision (expansion_scale u α β φ ψ B Y χ P.bound hg hδ)
  exact sub_eq_zero.mp h0

end HTProof.Pairing.Defect.Intrinsic
end
