module

public import HTProof.Universal.GraphShiftWeight

/-!
# Differentiation of a pairing

Layer F, statement F2. For a fixed pairing, name the paired letters
by the two ends of each edge, and the unpaired letters by ι. A jet
monomial is a product of derivative variables indexed by the letters.
Field labels and the order of the letters are fixed. All derivatives
are even.

At given momenta of the unpaired letters the contraction reduces to I
applied to a polynomial in shift derivatives. At every non-root vertex
the derivatives on the paired letters cancel those on the remainder.
At the root their sum is the total derivative on the output.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {n m H T : ℕ} {ι : Type}

abbrev Letter (m : ℕ) (ι : Type) := Fin m ⊕ Fin m ⊕ ι
abbrev Jets (ι : Type) (H : ℕ) := MvPolynomial (ι × Fin H) ℂ

/-- The Leibniz rule on letters in a fixed order. -/
noncomputable def total [Fintype ι] (a : Fin H) : Jets ι H := ∑ i, X (i,a)

variable (G : Graph (n + 1) (m + 1)) (r : ι → Fin (n + 1))

def owner : Letter (m + 1) ι → Fin (n + 1) := Sum.elim G.src (Sum.elim G.tgt r)

variable [Fintype ι]

noncomputable def inputTotal (v : Fin (n + 1)) (a : Fin H) : Jets (Letter (m + 1) ι) H :=
  ∑ i, if owner G r i = v then X (i,a) else 0

noncomputable def remainder (x : ι × Fin H → ℂ) (v : Fin (n + 1)) (a : Fin H) :=
  ∑ i, if r i = v then x (i,a) else 0

theorem sum_remainder (x : ι × Fin H → ℂ) (a : Fin H) :
    ∑ v, remainder r x v a = eval x (total a) := by
  unfold remainder total
  rw [Finset.sum_comm]
  simp

/-- Substitute the edge differences and evaluate the remaining jets at x. -/
noncomputable def substitute (m : ℕ) (x : ι × Fin H → ℂ) :
    Jets (Letter m ι) H →ₐ[ℂ] Jets (Fin m) H :=
  aeval fun p => Sum.elim (fun e => X (e,p.2))
    (Sum.elim (fun e => -X (e,p.2)) (fun i => C (x (i,p.2)))) p.1

theorem substitute_inputTotal (x : ι × Fin H → ℂ) (v : Fin (n + 1)) (a : Fin H) :
    substitute _ x (inputTotal G r v a) =
      G.vertexShift v a + C (remainder r x v a) := by
  unfold inputTotal Graph.vertexShift remainder
  rw [Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type, map_add, map_add,
    ← add_assoc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [substitute, map_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.src e = v <;> simp [owner, h]
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.tgt e = v <;> simp [owner, h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : r i = v <;> simp [owner, h]

variable (hg : G.Connected) (hl : G.Laman H T)

/-- Evaluation of the output at the momenta of the remaining letters. -/
noncomputable def amplitude (hg : G.Connected) (hl : G.Laman H T) (x : ι × Fin H → ℂ) :
    Jets (Letter (m + 1) ι) H →ₗ[ℂ] ℂ :=
  (G.Iz hg hl (fun v => remainder r x v.castSucc) 0).comp (substitute _ x).toLinearMap

theorem amplitude_total (x : ι × Fin H → ℂ) (v : Fin (n + 1)) (a : Fin H)
    (P : Jets (Letter (m + 1) ι) H) :
    amplitude G r hg hl x (inputTotal G r v a * P) =
      (if v = Fin.last n then eval x (total a) else 0) * amplitude G r hg hl x P := by
  let lam := fun i : Fin n => remainder r x i.castSucc
  have hs : -extLam lam v a + remainder r x v a =
      if v = Fin.last n then eval x (total a) else 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · rw [ite_eq_left rfl, extLam_last, Pi.neg_apply, neg_neg, Finset.sum_apply,
        ← sum_remainder r x a, Fin.sum_univ_castSucc]
    · rw [extLam_castSucc, ite_eq_right (Fin.castSucc_lt_last i).ne]
      exact neg_add_cancel _
  change G.Iz hg hl lam 0 (substitute _ x _) = _ * G.Iz hg hl lam 0 (substitute _ x P)
  rw [map_mul, substitute_inputTotal, add_mul, map_add, G.Iz_vertexShift hg hl lam,
    ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, ← add_mul, hs]

end HTProof.Pairing
