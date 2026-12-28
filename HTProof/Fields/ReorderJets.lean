module

public import HTProof.Fields.InputPermutation
public import HTProof.Universal.GraphIEdges

/-!
# Renumbering edges and unpaired letters

Layer F, statements F1 and F2. Moving letters inside one operator
can change the enumerations of the edges and of the free letters.
The sign on the contracted polynomial comes only from the former.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {n m m' H T k k' : ℕ}

noncomputable def edgeOrder (σ : Fin m ≃ Fin m') (d : ℕ) :=
  ∏ i, ∏ j, inversion σ i j ^ (d-1)

theorem edgeOrder_self (σ : Equiv.Perm (Fin m)) {d : ℕ} (hd : 0 < d) :
    edgeOrder σ d = permSign σ.symm (d+1) := by
  rw [edgeOrder, ← sign_inversions, permSign, permSign,
    show σ.symm = σ⁻¹ from rfl, Equiv.Perm.sign_inv, show d + 1 = d - 1 + 2 by omega,
    pow_add]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem edgeOrder_sq (σ : Fin m ≃ Fin m') (d : ℕ) :
    edgeOrder σ d * edgeOrder σ d = 1 := by
  have h : m = m' := by simpa using Fintype.card_congr σ
  subst m'
  rw [edgeOrder, ← sign_inversions, permSign_sq]

theorem laman_edges (G : Graph n m) (π : Equiv.Perm (Fin m)) (hl : G.Laman H T) :
    (G.permEdges π).Laman H T := by
  exact ⟨by rw [tau_permEdges, hl.1], fun B h => by rw [tau_permEdges]; exact hl.2 B h⟩

theorem Iz_edges (G : Graph (n+1) (m+1)) (π : Equiv.Perm (Fin (m+1)))
    (hg : G.Connected) (hl : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) (P : Jets (Fin (m+1)) H) :
    (G.permEdges π).Iz (hg.permEdges π) (laman_edges G π hl) lam 0 P =
      permSign π (H+T+1) * G.Iz hg hl lam 0 (rename (Prod.map π id) P) := by
  let I₁ := (G.permEdges π).Iz (hg.permEdges π) (laman_edges G π hl) lam 0
  let I₂ := G.Iz hg hl lam 0
  suffices ∀ k (q : Fin k → Fin (m+1) × Fin H),
      I₁ (P * ∏ j, X (q j)) = permSign π (H+T+1) *
        I₂ (rename (Prod.map π id) (P * ∏ j, X (q j))) by
    simpa using this 0 Fin.elim0
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro k q
    unfold I₁ I₂
    rw [map_mul (rename _), rename_C, map_prod (rename (R := ℂ) (Prod.map π (id : Fin H → Fin H)))]
    simp only [rename_X, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      Iz_prod_X, permSign]
    rw [show (0 : Fin (m+1) → Fin H → ℂ) = (0 : Fin (m+1) → Fin H → ℂ) ∘ π from rfl, I_permEdges G hg]
    change c * (_ * G.I T lam 0 (Prod.map π id ∘ q)) =
      _ * (c * G.I T lam 0 (Prod.map π id ∘ q))
    ring
  | add P Q h h' =>
    intro k q
    rw [add_mul, map_add, map_add, map_add, h, h', mul_add]
  | mul_X P i h =>
    intro k q
    have he := h (k+1) (Fin.cons i q)
    rw [Fin.prod_univ_succ] at he
    simpa only [Fin.cons_zero, Fin.cons_succ, mul_assoc] using he

def moveSlots (σ : Fin m ≃ Fin m') (τ : Fin k ≃ Fin k') :
    Letter m (Fin k) → Letter m' (Fin k') := Sum.map σ (Sum.map σ τ)

theorem substitute_move (σ : Equiv.Perm (Fin m)) (τ : Fin k ≃ Fin k')
    (P : Jets (Letter m (Fin k)) H) (x : Fin k' × Fin H → ℂ) :
    rename (Prod.map σ.symm id)
      (substitute _ x (rename (Prod.map (moveSlots σ τ) id) P)) =
    substitute _ (x ∘ Prod.map τ id) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [substitute]
  | add P Q h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | mul_X P i h =>
    rw [map_mul, map_mul, map_mul, map_mul, h]
    rcases i with ⟨i | i | i, a⟩ <;> simp [substitute, moveSlots]

theorem applyI_move (G : Graph (n+1) m) (G' : Graph (n+1) m')
    (r : Fin k → Fin (n+1)) (r' : Fin k' → Fin (n+1)) (σ : Fin m ≃ Fin m')
    (τ : Fin k ≃ Fin k') (hs : ∀ i, G'.src (σ i) = G.src i)
    (ht : ∀ i, G'.tgt (σ i) = G.tgt i) (hr : ∀ i, r' (τ i) = r i)
    (hd : 0 < H+T) (P : Jets (Letter m (Fin k)) H) :
    applyI G' T r' (rename (Prod.map (moveSlots σ τ) id) P) =
      edgeOrder σ (H+T) • rename (Prod.map τ id) (applyI G T r P) := by
  have h : m = m' := by simpa using Fintype.card_congr σ
  subst m'
  have he : G' = G.permEdges σ.symm := by
    have h₁ : G'.src = G.src ∘ σ.symm := funext fun i => by
      simpa using hs (σ.symm i)
    have h₂ : G'.tgt = G.tgt ∘ σ.symm := funext fun i => by
      simpa using ht (σ.symm i)
    cases G'
    simp only at h₁ h₂
    subst_vars
    rfl
  subst G'
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : G.Connected ∧ G.Laman H T
    · rw [applyI_eq _ (h.1.permEdges σ.symm) (laman_edges G σ.symm h.2),
        applyI_eq G h.1 h.2]
      apply MvPolynomial.funext
      intro x
      have hr' : sources r' x = sources r (x ∘ Prod.map τ id) := by
        funext v a
        unfold sources remainder
        rw [← τ.sum_comp]
        simp only [hr, Function.comp_apply, Prod.map_apply, id_eq]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_rename, eval_contract, eval_contract]
      change (G.permEdges σ.symm).Iz (h.1.permEdges σ.symm) (laman_edges _ _ h.2)
        (sources r' x) 0 (substitute _ x (rename (Prod.map (moveSlots σ τ) id) P)) =
        _ * G.Iz h.1 h.2 (sources r (x ∘ Prod.map τ id)) 0 (substitute _ (x ∘ Prod.map τ id) P)
      rw [hr', Iz_edges, substitute_move, edgeOrder_self σ hd]
    · have hn : ¬((G.permEdges σ.symm).Connected ∧ (G.permEdges σ.symm).Laman H T) := by
        intro hh
        have he : (G.permEdges σ.symm).permEdges σ = G := by
          simp [permEdges, Function.comp_assoc]
        have hg := hh.1.permEdges σ
        have hl := laman_edges _ σ hh.2
        rw [he] at hg hl
        exact h ⟨hg,hl⟩
      simp [applyI,h,hn]

end HTProof.Pairing
