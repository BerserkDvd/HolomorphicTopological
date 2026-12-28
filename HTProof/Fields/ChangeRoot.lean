module

public import HTProof.Fields.JetQuotient
public import HTProof.Fields.NestedJets

/-!
# Changing the root of a contraction

Layer F, statements F1 and F2. Renaming the input vertices can change
the vertex at which the momentum is dependent. At conserved free
momenta the two choices agree up to the sign of the ordered graph.
Their difference on jets is therefore a sum of total derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n m H T : ℕ}

theorem tau_rename (G : Graph n m) (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    (G.permVertices π).tau H T B = G.tau H T (B.map π.symm.toEmbedding) := by
  have he : (G.permVertices π).edgeSet B = G.edgeSet (B.map π.symm.toEmbedding) := by
    ext e
    simp only [mem_edgeSet, permVertices, Function.comp_apply]
    simp
  rw [tau, tau, ← edgeSet_card, ← edgeSet_card, he, Finset.card_map]

theorem laman_rename (G : Graph n m) (π : Equiv.Perm (Fin n)) (hl : G.Laman H T) :
    (G.permVertices π).Laman H T := by
  constructor
  · rw [tau_rename, Finset.map_univ_equiv, hl.1]
  · intro B hB
    rw [tau_rename]
    exact hl.2 _ (by rwa [Finset.card_map])

noncomputable def permSign (π : Equiv.Perm (Fin n)) (d : ℕ) : ℂ :=
  (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ d

theorem permSign_sq (π : Equiv.Perm (Fin n)) (d : ℕ) :
    permSign π d * permSign π d = 1 := by
  unfold permSign
  rw [← mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]

variable (G : Graph (n+1) (m+1)) (π : Equiv.Perm (Fin (n+1)))

theorem Iz_rename (hg : G.Connected) (hl : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) (P : Jets (Fin (m+1)) H) :
    (G.permVertices π).Iz (hg.permVertices π) (laman_rename G π hl) (permLam π lam) 0 P =
      permSign π (H+T) * G.Iz hg hl lam 0 P := by
  let I₁ := (G.permVertices π).Iz (hg.permVertices π) (laman_rename G π hl) (permLam π lam) 0
  let I₂ := G.Iz hg hl lam 0
  suffices ∀ k (q : Fin k → Fin (m+1) × Fin H),
      I₁ (P * ∏ j, X (q j)) = permSign π (H+T) * I₂ (P * ∏ j, X (q j)) by
    simpa using this 0 Fin.elim0
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro k q
    unfold I₁ I₂
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Iz_prod_X, Iz_prod_X, I_permVertices, permSign]
    ring
  | add P Q h h' =>
    intro k q
    rw [add_mul, map_add, map_add, h, h', mul_add]
  | mul_X P i h =>
    intro k q
    have he := h (k+1) (Fin.cons i q)
    rw [Fin.prod_univ_succ] at he
    simpa only [Fin.cons_zero, Fin.cons_succ, mul_assoc] using he

variable {ι : Type} [Fintype ι] (r : ι → Fin (n+1))

theorem sources_rename {x : ι × Fin H → ℂ} (hx : Conserved x) :
    sources (π ∘ r) x = permLam π (sources r x) := by
  funext v a
  rw [permLam, sources_ext r hx]
  simp only [sources, remainder, Function.comp_apply, Equiv.eq_symm_apply]

theorem eval_applyI_rename (F : Graph (n+1) m) (T : ℕ) (P : Jets (Letter m ι) H)
    (r' : ι → Fin (n+1)) {x : ι × Fin H → ℂ}
    (hs : sources r' x = permLam π (sources r x)) :
    eval x (applyI (F.permVertices π) T r' P) =
      permSign π (H+T) * eval x (applyI F T r P) := by
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : F.Connected ∧ F.Laman H T
    · rw [applyI_eq _ (h.1.permVertices π) (laman_rename F π h.2),
        applyI_eq F h.1 h.2, eval_contract,
        eval_contract]
      change (F.permVertices π).Iz (h.1.permVertices π) (laman_rename F π h.2) (sources r' x) 0 (substitute _ x P) =
        _ * F.Iz h.1 h.2 (sources r x) 0 (substitute _ x P)
      rw [hs, Iz_rename]
    · have hn : ¬((F.permVertices π).Connected ∧ (F.permVertices π).Laman H T) := by
        intro hn
        have hg := hn.1.permVertices π⁻¹
        have hl := laman_rename _ π⁻¹ hn.2
        rw [← permVertices_mul, inv_mul_cancel, permVertices_one] at hg hl
        exact h ⟨hg,hl⟩
      simp [applyI,h,hn]

theorem applyI_rename (F : Graph (n+1) m) (T : ℕ) (P : Jets (Letter m ι) H) :
    applyI (F.permVertices π) T (π ∘ r) P -
      permSign π (H+T) • applyI F T r P ∈ totals ι H := by
  rw [mem_totals_iff]
  intro x hx
  rw [map_sub, sub_eq_zero, MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
  exact eval_applyI_rename π r F T P _ (sources_rename π r hx)

end HTProof.Pairing
