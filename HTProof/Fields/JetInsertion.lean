module

public import HTProof.Fields.JetQuotient
public import HTProof.Universal.GraphQuadraticInsertion

/-!
# The momentum substitution from composing two contractions

Layer F, statement F1. Keep the unpaired letters and the two ends of
each outer edge until the second contraction. Differentiating this
list at an inner vertex gives the derivative on the free letters plus
the signed derivatives on the outer edges, exactly the insertion
polynomial of U7 and U8(d).
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial Graph

variable {n m H T k : ℕ} {ι : Type} [Fintype ι]
variable (r : ι → Fin (n + 1))

noncomputable def sources (x : ι × Fin H → ℂ) (v : Fin n) := remainder r x v.castSucc

theorem sources_ext {x : ι × Fin H → ℂ} (hx : Conserved x) :
    extLam (sources r x) = remainder r x := by
  funext v
  refine Fin.lastCases ?_ (fun i => extLam_castSucc _ i) v
  rw [extLam_last]
  funext a
  have h := (sum_remainder r x a).trans (hx a)
  rw [Fin.sum_univ_castSucc] at h
  rw [Pi.neg_apply, Finset.sum_apply]
  exact (eq_neg_of_add_eq_zero_right h).symm

theorem quotient_sources (C : Finset (Fin (n+1))) {x : ι × Fin H → ℂ} (hx : Conserved x) :
    sources (collapse C ∘ r) x = quotientLam C (sources r x) := by
  funext v a
  rw [quotientLam, sources_ext r hx]
  unfold sources remainder
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (collapse C ∘ r) i = v.castSucc ↔ r i = (outerVertex C v).val := by
    rw [Function.comp_apply, ← collapse_outer C v, collapse_eq]
    simp [Finset.mem_compl.mp (outerVertex C v).prop]
  simp only [h]

noncomputable def jetAt {N : ℕ} (w : ι → Fin N) (v : Fin N) (a : Fin H) : Jets ι H :=
  ∑ i, if w i = v then X (i,a) else 0

theorem eval_jetAt (x : ι × Fin H → ℂ) (v : Fin (n+1)) (a : Fin H) :
    eval x (jetAt r v a) = remainder r x v a := by
  simp only [jetAt, remainder, map_sum, apply_ite (eval x), eval_X, map_zero]

variable (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

/-- The original vertex of each letter left after the first contraction. -/
noncomputable def remainingOwner : Letter (G.edgeSet C)ᶜ.card ι → Fin (n+1) :=
  Sum.elim (fun e => G.src (G.outerEdge C e))
    (Sum.elim (fun e => G.tgt (G.outerEdge C e)) r)

noncomputable def innerVariable (i : Fin C.card × Fin H) :
    Jets (Letter (G.edgeSet C)ᶜ.card ι) H :=
  jetAt (remainingOwner r G C) (innerVertex C i.1) i.2

theorem substitute_innerVariable {x : ι × Fin H → ℂ} (hx : Conserved x)
    (i : Fin C.card × Fin H) :
    substitute _ x (innerVariable r G C i) =
      G.atMomentum C (sources r x) (G.momentumOperator C i) := by
  unfold innerVariable jetAt momentumOperator atMomentum
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, map_add, map_add, map_add, aeval_X,
    Sum.elim_inl, sources_ext r hx, Finset.sum_sub_distrib, map_sub, add_comm (MvPolynomial.C _) _,
    ← add_assoc, sub_eq_add_neg, map_sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.src (G.outerEdge C e) = (innerVertex C i.1).val <;>
        simp [substitute, remainingOwner, h]
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.tgt (G.outerEdge C e) = (innerVertex C i.1).val <;>
        simp [substitute, remainingOwner, h]
  · unfold remainder
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : r j = (innerVertex C i.1).val <;> simp [substitute, remainingOwner, h]

theorem map_substituteI {α β : Type} {N M : ℕ} (F : Graph N M)
    (q : List (Fin M × Fin H)) (u : Fin N × Fin H → MvPolynomial α ℂ)
    (v : Fin N × Fin H → MvPolynomial β ℂ)
    (φ : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial β ℂ) (h : ∀ i, φ (u i) = v i) (T : ℕ) :
    φ (F.substituteI T q u) = F.substituteI T q v := by
  cases N with
  | zero => simp [substituteI]
  | succ s =>
    cases M with
    | zero => simp [substituteI]
    | succ b =>
      have he : φ.comp (aeval (fun i : Fin s × Fin H => u (i.1.castSucc,i.2))) =
          aeval (fun i : Fin s × Fin H => v (i.1.castSucc,i.2)) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, aeval_X, aeval_X, h]
      exact DFunLike.congr_fun he (F.momentumPoly T q.get)

noncomputable def innerJet (T : ℕ) (q : Fin k → Fin (m+1) × Fin H) :=
  (G.induced C).substituteI T (G.innerWord C q) (innerVariable r G C)

theorem substitute_innerJet {x : ι × Fin H → ℂ} (hx : Conserved x)
    (T : ℕ) (q : Fin k → Fin (m+1) × Fin H) :
    substitute _ x (innerJet r G C T q) =
      G.atMomentum C (sources r x) (G.insertionPoly C T q) := by
  rw [innerJet, insertionPoly]
  exact (map_substituteI _ _ _ _ _ (substitute_innerVariable r G C hx) T).trans
    (map_substituteI _ _ _ _ _ (fun _ => rfl) T).symm

end HTProof.Pairing
