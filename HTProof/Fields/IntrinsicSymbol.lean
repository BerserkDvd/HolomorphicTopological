module

public import HTProof.Fields.IntrinsicRealize
public import HTProof.Fields.IntrinsicWick
public import HTProof.Universal.IntrinsicPolynomial

/-!
# The limit of a graph at small scales as an interaction on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. Let a connected graph have vertices in the bulk
and on the defect. The limit of its anomaly at small scales is given by a polynomial `mixedPoly` in
the momenta of the vertices, which acts on the test form. Here the test form belongs to the letters
which are not paired. The momentum of a vertex acts as the sum of the derivatives of the letters at
this vertex. This gives a polynomial in the derivatives of the remaining letters (`edgeSymbol`,
`outputSymbol`), and `realize` turns it into an interaction on the defect.

`output_symbol_eq`: the limit of the anomaly is the integral of this interaction over the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator JetWord Koszul Graph TensorProduct
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (w : Fin k → Fin (n+1))
  (B : Graph (n+1) m) (hg : B.Connected) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
  (hc : 0 < r+s)

/-- The polynomial of the graph `B` in the derivatives of the letters: in `mixedPoly`, for the
derivatives `q` in the shifts of the edges, the momentum of a vertex `v` is replaced by the sum of
the derivatives of the letters `i` with `w i = v`. The result is multiplied by the derivatives `l`
of the letters. -/
def edgeSymbol (t : ℕ) (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Graph.Defect.Momenta k h r :=
  variablesOf l * substitute w _ (Graph.Defect.Intrinsic.mixedPoly D B E q.get t hg hd hu he hc)

/-- The linear extension of `edgeSymbol` to polynomials `Q` in the shifts of the edges and in the
derivatives of the letters. -/
def outputSymbol (t : ℕ) (Q : EdgeJets m (Fin k) (h+r)) : Graph.Defect.Momenta k h r :=
  ∑ p ∈ Q.support, Q.coeff p • edgeSymbol D hd hu w B hg E he hc t (shiftWord p) (freeWord p)

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (a : Fin k → ι ⊕ κ) (hk : 0 < k) (b : R)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- The limit of the anomaly at small scales for given derivatives of the edges and of the letters:
it is the integral over the defect of the interaction with the polynomial `edgeSymbol`. -/
theorem edge_symbol_eq (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    (edgeWord (ambientTest G A φ ψ) D hd hu a w b B hg hk E he q l).collision =
      integral G.odd A φ ψ
        (realize A a hk G.odd (edgeSymbol D hd hu w B hg E he hc t q l)) ⊗ₜ[ℂ] b := by
  cases m with
  | zero =>
    have hn := Finset.card_le_univ B.tree
    rw [B.card_tree hg,Fintype.card_fin] at hn
    have hp := Finset.card_pos.mpr hd
    have hq := Finset.card_pos.mpr hu
    have hh : D.card + Dᶜ.card = n+1 := by simp
    omega
  | succ m =>
    rw [integral_realize,TensorProduct.sum_tmul]
    simp only [edgeWord,Graph.Defect.Intrinsic.Series.collision,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Graph.Defect.Intrinsic.Series.eval,Finsupp.lsum_single,LinearMap.smul_apply,
      LinearMap.id_apply,TensorProduct.smul_tmul']
    rw [Graph.Defect.Intrinsic.Diagram.collision_polynomial _ hc]
    exact congrArg (fun c : ℂ => c • ((ambientTest G A φ ψ).coefficient a j ⊗ₜ[ℂ] b))
      (action_substitute (letters (ambientTest G A φ ψ) a hk j) w l _)

/-- **The limit of the anomaly of a graph at small scales** is the integral over the defect of the
interaction with the polynomial `outputSymbol`. -/
theorem output_symbol_eq (Q : EdgeJets m (Fin k) (h+r)) :
    (polynomial (ambientTest G A φ ψ) D hd hu a w b B hg hk E he Q).collision =
      integral G.odd A φ ψ
        (realize A a hk G.odd (outputSymbol D hd hu w B hg E he hc t Q)) ⊗ₜ[ℂ] b := by
  simp only [polynomial,outputSymbol,Graph.Defect.Intrinsic.Series.collision,map_sum,map_smul,
    TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun p _ => congrArg (fun z : Response σ R => Q.coeff p • z)
    (edge_symbol_eq D hd hu w B hg E he hc G A a hk b φ ψ _ _)

end HTProof.Pairing.Defect.Intrinsic
end
