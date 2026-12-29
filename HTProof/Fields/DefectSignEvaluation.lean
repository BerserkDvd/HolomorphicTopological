module

public import HTProof.Fields.DefectSurvivors

/-!
# The coefficient of a pair of matchings, with signs and loops

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). A matching is joined from a
matching `x` of letters at the vertices in a set `B` and a matching `y` of the letters which are
left over. Its coefficient in the term in which the vertices in `B` come together contains the sign
of the graph, the pairings, the power of the loop parameter `ℏ` and the product of the coefficients
of the vertices.

* `joined_factor`: if `τ = 0` for the induced graph on `B`, this is the product of the coefficients
  for `x` and for `y`, up to the sign `exteriorCrossing`.
* `first_zero`: otherwise the term is zero, because the induced graph acts by zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

open Koszul Pairing.Defect

/-- The contraction of the edges of a graph is zero if `τ ≠ 0` for the graph. -/
theorem insert_zero {ι : Type} [Fintype ι] {N : ℕ} (D : Finset (Fin n)) (A : Graph n m)
    (u : Fin n ↪ Fin N) (v : ι → Fin N) (hc : 0 < r+s)
    (ht : Graph.Defect.tau D A Finset.univ h t r s ≠ 0)
    (P : Jets (Letter m ι) (h+r)) : insert D A u v t hc P = 0 := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,hP,hQ,add_zero]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,← variablesOf_list,reduce_list,symbol_zero D A hc _ ht,map_zero,mul_zero,smul_zero]

variable {R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} {w : Fin l → Fin (n+1)}
  (D B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R)

/-- The number `τ(Γ[B])` for the joined matching is the number `τ` of the graph of `x` on `B`. -/
theorem joined_tau :
    Graph.Defect.tau D (graph (joined B x y)) B h t r s =
      Graph.Defect.tau (innerMarks D B) (insideGraph B x) Finset.univ h t r s := by
  trans Graph.Defect.tau (innerMarks D B) ((graph (joined B x y)).induced B) Finset.univ h t r s
  · rw [tau_inner,liftSet_top]
  exact (graph_inner B (joined B x y)
    (fun _ F => Graph.Defect.tau (innerMarks D B) F Finset.univ h t r s)).trans
      (by rw [joined_cut])

/-- The contraction for the matching `x` is zero if `τ ≠ 0` for its graph on `B`. -/
theorem first_zero (hc : 0 < r+s) (P : Jets (Fin l) (h+r))
    (ht : Graph.Defect.tau D (graph (joined B x y)) B h t r s ≠ 0) :
    first D B x t hc P = 0 := by
  rw [joined_tau] at ht
  exact insert_zero _ _ _ _ _ ht _

/-- **The coefficient of the joined matching** with the sign of the graph, the power of the loop
parameter and the coefficients `c v` of the vertices: it is the product of the coefficients for the
two matchings, up to the sign `exteriorCrossing`. -/
theorem joined_factor (hw : Monotone w) (hp : Profile (count σ w) u (width D h t r s))
    (hr : SuperCommutes u c) (he : PairParity σ η (h+r+(t+s))) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D (graph (joined B x y)) B h t r s = 0)
    (hh : ∀ z, Commute ℏ z) (hx : firstActive B x) (hy : (graph y).Connected) :
    (faceSign D h t r s * insertionOrientation D (graph (joined B x y)) B h t r s *
      wickFactor σ η (joined B x y)) •
        (ℏ ^ loops (n+1) (joined B x y).val.card * collect (count σ w) u c Finset.univ) =
    (faceSign (innerMarks D B) h t r s * volumeSign (outerMarks D B) h t r s *
      (insideFactor B x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        exteriorCrossing B u (rootDegree D B h t r s))) •
      (ℏ ^ loops (Bᶜ.card+1) y.val.card *
        (collect (count σ w) u c Bᶜ * (ℏ ^ loops B.card x.val.val.card * collect (count σ w) u c B))) := by
  rw [← mul_smul_comm,oriented_factor D B x y σ η u c hw hp hr he hd ht,
    active_loops B x y hx hy,pow_add]
  have hc := (hh (ℏ ^ loops (Bᶜ.card+1) y.val.card)).pow_left (loops B.card x.val.val.card)
  have hu := (hh (collect (count σ w) u c Bᶜ)).pow_left (loops B.card x.val.val.card)
  rw [mul_smul_comm,hc.eq]
  congr 1
  rw [mul_assoc,← mul_assoc (ℏ ^ loops B.card x.val.val.card),hu.eq,mul_assoc]

end HTProof.Pairing.Marked
end
