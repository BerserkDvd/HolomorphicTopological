module

public import HTProof.Fields.JetInsertion

/-!
# Two successive contractions

Layers F and D, statements F1 and D1. A paired derivative word is split
by the edges. The first contraction leaves a polynomial on the letters
of the quotient. The second contraction consumes the outer pairs.
The coefficient at conserved free momenta is the summand in U7.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial
open scoped Classical

variable {n m H T k : ℕ} {ι : Type} [Fintype ι]

/-- Contract with I, using zero off the domain of the weight. -/
noncomputable def applyI {N M : ℕ} (F : Graph N M) (T : ℕ) (r : ι → Fin N)
    (P : Jets (Letter M ι) H) : Jets ι H :=
  match N, M, F, r, P with
  | _ + 1, _ + 1, F, r, P =>
    if h : F.Connected ∧ F.Laman H T then contract F r h.1 h.2 P else 0
  | _, _, _, _, _ => 0

theorem applyI_eq (F : Graph (n+1) (m+1)) (hg : F.Connected) (hl : F.Laman H T)
    (r : ι → Fin (n+1)) (P : Jets (Letter (m+1) ι) H) :
    applyI F T r P = contract F r hg hl P := by
  rw [applyI, dite_eq_left (And.intro hg hl)]

theorem eval_applyI (F : Graph (n+1) m) (hg : F.Connected) (hl : F.Laman H T)
    (r : ι → Fin (n+1)) (P : Jets (Letter m ι) H) (x : ι × Fin H → ℂ) :
    eval x (applyI F T r P) = F.projectiveWeight T (sources r x) (substitute _ x P) := by
  cases m with
  | zero => simp [applyI, Graph.projectiveWeight]
  | succ m =>
    rw [applyI_eq F hg hl, eval_contract]
    rfl

/-- Normal form for a monomial after taking the shift differences.
The signs of derivatives at target letters go into the coefficient. -/
noncomputable def withEdges (q : List (Fin m × Fin H)) (P : Jets ι H) :
    Jets (Letter m ι) H :=
  rename (fun i => (Sum.inr (Sum.inr i.1), i.2)) P *
    ∏ i, X (Sum.inl (q.get i).1, (q.get i).2)

omit [Fintype ι] in
theorem substitute_free (m : ℕ) (x : ι × Fin H → ℂ) (P : Jets ι H) :
    substitute m x (rename (fun i => (Sum.inr (Sum.inr i.1), i.2)) P) =
      MvPolynomial.C (eval x P) := by
  let f : ι × Fin H → Letter m ι × Fin H := fun i => (Sum.inr (Sum.inr i.1),i.2)
  have he : (substitute m x).comp (rename f) =
      (Algebra.ofId ℂ (Jets (Fin m) H)).comp (aeval x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [substitute, AlgHom.comp_apply, rename_X, aeval_X, f, Sum.elim_inr]
    rfl
  exact DFunLike.congr_fun he P

omit [Fintype ι] in
theorem substitute_withEdges (q : List (Fin m × Fin H)) (P : Jets ι H)
    (x : ι × Fin H → ℂ) :
    substitute _ x (withEdges q P) = MvPolynomial.C (eval x P) * ∏ i, X (q.get i) := by
  rw [withEdges, map_mul, substitute_free, map_prod]
  simp [substitute]

/-- For a word of paired derivatives, the contraction is multiplication
by the inner momentum polynomial evaluated on the remaining letters. -/
theorem applyI_withEdges (F : Graph (n+1) (m+1)) (hg : F.Connected) (hl : F.Laman H T)
    (r : ι → Fin (n+1)) (q : List (Fin (m+1) × Fin H)) (P : Jets ι H) :
    applyI F T r (withEdges q P) =
      P * F.substituteI T q (fun p => jetAt r p.1 p.2) := by
  apply MvPolynomial.funext
  intro x
  rw [applyI_eq F hg hl, eval_contract, map_mul, F.eval_substituteI hg hl]
  simp only [eval_jetAt]
  change F.Iz hg hl _ 0 (substitute _ x (withEdges q P)) = _
  rw [substitute_withEdges, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, F.Iz_prod_X]

open Graph

variable (r : ι → Fin (n+1)) (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

noncomputable def nestedJet (T : ℕ) (q : Fin k → Fin (m+1) × Fin H) : Jets ι H :=
  applyI (G.contract C) T (collapse C ∘ r)
    (innerJet r G C T q * ∏ i, X (Sum.inl ((G.outerWord C q).get i).1,
      ((G.outerWord C q).get i).2))

theorem eval_nestedJet (hg : G.Connected) (hc : C.Nonempty) (hl : (G.contract C).Laman H T)
    (q : Fin k → Fin (m+1) × Fin H) {x : ι × Fin H → ℂ} (hx : Conserved x) :
    eval x (nestedJet r G C T q) = G.quadraticInsertion C T (sources r x) q := by
  rw [nestedJet, eval_applyI _ (G.connected_contract C hg hc) hl, quotient_sources r C hx,
    map_mul, substitute_innerJet r G C hx, map_prod, quadraticInsertion]
  simp [substitute]

end HTProof.Pairing
