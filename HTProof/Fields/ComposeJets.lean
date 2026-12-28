module

public import HTProof.Fields.NestedJets

/-!
# Composition on a fixed pair of graphs

Layer F, statement F1 for I inserted into I. Use the same operation
on jet polynomials for both contractions. Letters outside the inner
block are spectators in the first contraction. Assigning them to its
root implements this convention, since the root has no independent
momentum. Their original positions are used in the second contraction.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {n m H T k : ℕ} {ι : Type} [Fintype ι]

noncomputable def restrictOwner {s : ℕ} (u : Fin (s+1) ↪ Fin n) (r : ι → Fin n) (i : ι) :=
  if h : ∃ j, u j = r i then Classical.choose h else Fin.last s

omit [Fintype ι] in
theorem restrictOwner_eq {s : ℕ} (u : Fin (s+1) ↪ Fin n) (r : ι → Fin n) (i : ι)
    (j : Fin s) : restrictOwner u r i = j.castSucc ↔ r i = u j.castSucc := by
  unfold restrictOwner
  split
  · next h =>
      rw [← u.injective.eq_iff, Classical.choose_spec h]
  · next h =>
      exact iff_of_false (Fin.castSucc_lt_last j).ne.symm (fun e => h ⟨_,e.symm⟩)

noncomputable def onBlock {N M : ℕ} (F : Graph N M) (T : ℕ)
    (u : Fin N ↪ Fin n) (r : ι → Fin n) (P : Jets (Letter M ι) H) : Jets ι H :=
  match N, F, u with
  | 0, _, _ => 0
  | _ + 1, F, u => applyI F T (restrictOwner u r) P

theorem onBlock_withEdges {N M : ℕ} (F : Graph N M) (hl : F.Laman H T) (hd : 0 < H + T)
    (u : Fin N ↪ Fin n) (r : ι → Fin n) (q : List (Fin M × Fin H)) (P : Jets ι H) :
    onBlock F T u r (withEdges q P) =
      P * F.substituteI T q (fun i => jetAt r (u i.1) i.2) := by
  cases N with
  | zero => simp [onBlock, substituteI]
  | succ s =>
    cases M with
    | zero => simp [onBlock, applyI, substituteI]
    | succ b =>
      have h (j : Fin s) (a : Fin H) :
          jetAt (restrictOwner u r) j.castSucc a = jetAt r (u j.castSucc) a := by
        simp only [jetAt, restrictOwner_eq]
      rw [onBlock, applyI_withEdges F (hl.connected hd (Nat.succ_pos _)) hl]
      simp only [substituteI, h]

theorem applyI_free (F : Graph (n+1) m) (r : ι → Fin (n+1)) (T : ℕ)
    (P : Jets ι H) (Q : Jets (Letter m ι) H) :
    applyI F T r (rename (fun i => (Sum.inr (Sum.inr i.1), i.2)) P * Q) =
      P * applyI F T r Q := by
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : F.Connected ∧ F.Laman H T
    · apply MvPolynomial.funext
      intro x
      rw [applyI_eq F h.1 h.2, applyI_eq F h.1 h.2, eval_contract,
        map_mul (eval x), eval_contract]
      simp only [amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        map_mul (substitute _ x), substitute_free, ← MvPolynomial.smul_eq_C_mul,
        map_smul, smul_eq_mul]
    · simp [applyI, h]

variable (r : ι → Fin (n+1)) (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

/-- Contract the inner pairs, then the outer pairs. P records arbitrary
derivatives on the final letters. -/
noncomputable def twice (T : ℕ) (q : Fin k → Fin (m+1) × Fin H) (P : Jets ι H) : Jets ι H :=
  applyI (G.contract C) T (collapse C ∘ r)
    (onBlock (G.induced C) T (C.orderEmbOfFin rfl).toEmbedding (remainingOwner r G C)
      (withEdges (G.innerWord C q) (withEdges (G.outerWord C q) P)))

theorem twice_eq (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (q : Fin k → Fin (m+1) × Fin H) (P : Jets ι H) :
    twice r G C T q P = P * nestedJet r G C T q := by
  rw [twice, onBlock_withEdges _ hl hd, withEdges, mul_assoc, applyI_free, mul_comm _ (substituteI _ _ _ _)]
  rfl

theorem eval_twice (hg : G.Connected) (hd : 0 < H + T)
    (hi : C ∈ G.properLamanSets H T) (ho : (G.contract C).Laman H T)
    (q : Fin k → Fin (m+1) × Fin H) (P : Jets ι H) {x : ι × Fin H → ℂ} (hx : Conserved x) :
    eval x (twice r G C T q P) =
      eval x P * G.quadraticInsertion C T (sources r x) q := by
  obtain ⟨_,he,hl⟩ := G.mem_properLamanSets.mp hi
  have hc : C.Nonempty := Finset.card_pos.mp (by have := G.card_ge_two he; omega)
  rw [twice_eq r G C hl hd, map_mul, eval_nestedJet r G C hg hc ho q hx]

end HTProof.Pairing
