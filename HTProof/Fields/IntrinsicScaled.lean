module

public import HTProof.Fields.IntrinsicAnomaly
public import HTProof.Fields.ReindexWick
public import HTProof.Fields.ScaledCoupling

/-!
# Rescaling a bulk theory with a defect

Layer F, for statement D8 of `SPEC.md`, section 7. Let the bulk coupling be multiplied by `u`, the
bulk pairing by `α` and the pairing of the defect fields by `β`. Then the term of a graph with
vertices of both kinds, with `b` bulk vertices, `x` bulk edges and `y` defect edges, is multiplied
by `u^b α^x β^y` (`expansion_scale`). This number can also be regarded as a part of the orientation
of the graph (`weighted`). The same words, with the coefficients multiplied by `u`, present the
rescaled coupling (`scaled`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

namespace Defect.Intrinsic

open Operator TensorProduct Graph Koszul
open scoped Classical

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (u α β : ℂ)

section Pairings

variable (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) (a : Fin k → ι ⊕ κ)

/-- The pairing of two letters in the rescaled theory: a defect edge has the factor `β` and a bulk
edge the factor `α`. -/
theorem pair_scale (e : Edge k) : pair (G.scale α) (A.scale β) D w a e =
    (if intrinsicEdge D w a e then β else α) * pair G A D w a e := by
  unfold pair intrinsicEdge
  split
  · rw [mul_zero]
  · cases a (ofLex e).1 <;> cases a (ofLex e).2 <;> simp
    split <;> simp_all

/-- The Wick factor in the rescaled theory has the factor `α` for each bulk edge and `β` for each
defect edge. -/
theorem wickFactor_scale (o : Finset (Fin k)) (p : Matching w) :
    wickFactor o (pair (G.scale α) (A.scale β) D w a) p =
      α ^ (colors D w a p)ᶜ.card * β ^ (colors D w a p).card *
        wickFactor o (pair G A D w a) p := by
  have h : ∏ e ∈ p.val, (if intrinsicEdge D w a e then β else α) =
      α ^ (colors D w a p)ᶜ.card * β ^ (colors D w a p).card := by
    rw [← prod_labels p, Finset.prod_ite, Finset.prod_const, Finset.prod_const, colors,
      Finset.compl_filter, mul_comm]
  rw [wickFactor, wickFactor, Finset.prod_congr rfl fun e _ => pair_scale G A α β D w a e,
    Finset.prod_mul_distrib, h]
  ring

end Pairings

section Terms

variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]

/-- If the coefficient of the term of a graph is multiplied by a number, so is the term. -/
theorem edgeWord_smul {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (z : ℂ) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (q : List (Fin m × Fin (h+r)))
    (l : List (Fin k × Fin (h+r))) :
    edgeWord φ D hd hu a w (z • b) B hg hk E he q l =
      z • edgeWord φ D hd hu a w b B hg hk E he q l := by
  cases m with
  | zero => exact (smul_zero _).symm
  | succ m => simp only [edgeWord, tmul_smul, Finset.smul_sum, Finsupp.smul_single]

/-- The same for the term of a graph with a polynomial in the derivatives. -/
theorem polynomial_smul {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (z : ℂ) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (P : EdgeJets m (Fin k) (h+r)) :
    polynomial φ D hd hu a w (z • b) B hg hk E he P =
      z • polynomial φ D hd hu a w b B hg hk E he P := by
  simp only [polynomial, edgeWord_smul, Finset.smul_sum, smul_comm z]

/-- The orientation `χ` times the number `u^b α^x β^y` for `b` bulk vertices, `x` bulk edges and `y`
defect edges. -/
def weighted (χ : Orientation) : Orientation := fun D B F =>
  χ D B F * (u ^ Dᶜ.card * (α ^ Fᶜ.card * β ^ F.card))

variable (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
  (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (v : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The term of a matching in the rescaled theory.** The coefficients of the bulk words are
multiplied by `u`. -/
theorem term_scale (p : Matching (JetWord.owner x)) :
    term D hd hu (G.scale α) (A.scale β) F χ ℏ x v (fun i => (if i ∈ D then 1 else u) • c i) p =
      term D hd hu G A F (weighted u α β χ) ℏ x v c p := by
  have hc : ∏ i, (if i ∈ D then (1 : ℂ) else u) = u ^ Dᶜ.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← Finset.compl_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold term
  split
  · dsimp only
    rw [wickFactor_scale G A α β, collect_smul, hc, mul_smul_comm, polynomial_smul, smul_smul,
      weighted]
    congr 1
    ring
  · rfl

end Terms

section Presentations

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- The same words, with the coefficients multiplied by `u`, present the coupling multiplied by `u`,
also for another pairing of the same fields. -/
def scaled {ν : Type} {H T d : ℕ} {F F' : PairingData ν H T} (ho : F'.odd = F.odd)
    {g : F.SpaceAt P d} {g' : F'.SpaceAt P d} (B : Presentation F P d g)
    (hg : F'.present B.word (fun i => u • B.coeff i) = g'.val) : Presentation F' P d g' where
  Index := B.Index
  finite := B.finite
  word := B.word
  parity := B.parity
  coeff i := u • B.coeff i
  degree_eq i := by rw [ho]; exact B.degree_eq i
  mem i := by
    rw [← algebraMap_smul R u, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (B.mem i)
  homogeneous i := by rw [map_smul, B.homogeneous, smul_comm]
  presents := hg

variable [Fintype σ] [Fintype J] {G A}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (b : ℕ)

/-- **The sum over the graphs of the rescaled theory** is that of the original theory with the
orientation `weighted u α β χ`, that is, the term of each graph is multiplied by `u^b α^x β^y`. -/
theorem expansion_scale {g' : (G.scale α).SpaceAt P (h+r+(t+s))}
    {δ' : Coupling G.odd (A.scale β) P r}
    (hg : (G.scale α).present B.word (fun i => u • B.coeff i) = g'.val)
    (hδ : (theory G.odd (A.scale β) r).present Y.word (fun i => (1 : ℂ) • Y.coeff i) = δ'.val) :
    expansion (G := G.scale α) (A := A.scale β) φ ψ (scaled (F := G) (F' := G.scale α) u rfl B hg)
        (scaled (F := theory G.odd A r) (F' := theory G.odd (A.scale β) r) 1 rfl Y hδ) χ b =
      expansion φ ψ B Y (weighted u α β χ) b := by
  have hq {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
      tuple (G := G.scale α) (A := A.scale β) φ ψ (scaled (F := G) (F' := G.scale α) u rfl B hg)
          (scaled (F := theory G.odd A r) (F' := theory G.odd (A.scale β) r) 1 rfl Y hδ) χ e =
        tuple φ ψ B Y (weighted u α β χ) e := by
    have hc : (Sum.elim (fun i => u • B.coeff i) (fun i => (1 : ℂ) • Y.coeff i) ∘ e) =
        fun i => (if i ∈ marked e then (1 : ℂ) else u) • (Sum.elim B.coeff Y.coeff ∘ e) i := by
      funext i
      simp only [Function.comp_apply, marked, Finset.mem_filter, Finset.mem_univ, true_and]
      cases e i <;> simp
    unfold tuple
    by_cases hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty
    · refine (dite_eq_left hd).trans (Eq.trans ?_ (dite_eq_left hd).symm)
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Eq.trans ?_ (term_scale G A u α β (marked e) hd.1 hd.2 _ χ _ _ _ _ p)
      rw [← hc]
      rfl
    · refine (dite_eq_right hd).trans (Eq.trans ?_ (dite_eq_right hd).symm)
      rfl
  unfold expansion
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold order
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  exact hq e

end Presentations

end Defect.Intrinsic

end HTProof.Pairing
end
