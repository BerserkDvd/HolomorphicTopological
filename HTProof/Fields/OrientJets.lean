module

public import HTProof.Universal.GraphOrientation
public import HTProof.Fields.ReorderJets

/-!
# Interchanging the ends of contractions

Layer F, statement F1. Interchanging the two jet slots of a pair
reverses its shift. Thus the reversal sign of the formal weight
on arbitrary input jets is independent of their derivative orders.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {n m k H T : ℕ} {ι : Type}

def swapEnds (S : Finset (Fin m)) : Letter m ι → Letter m ι :=
  Sum.elim (fun i => if i ∈ S then .inr (.inl i) else .inl i)
    (Sum.elim (fun i => if i ∈ S then .inl i else .inr (.inl i))
      (fun j => .inr (.inr j)))

theorem substitute_swap (S : Finset (Fin m)) (x : ι × Fin H → ℂ)
    (P : Jets (Letter m ι) H) :
    substitute m x (rename (Prod.map (swapEnds S) id) P) =
      reflectJets S H (substitute m x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [substitute, reflectJets]
  | add P Q h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | mul_X P i h =>
    rw [map_mul, map_mul, map_mul, map_mul, h]
    rcases i with ⟨e|e|j,a⟩
    · by_cases he : e ∈ S <;> simp [substitute, swapEnds, reflectJets, reflect, he]
    · by_cases he : e ∈ S <;> simp [substitute, swapEnds, reflectJets, reflect, he]
    · simp [substitute, swapEnds, reflectJets]

theorem applyI_swap [Fintype ι] (G : Graph (n+1) m) (S : Finset (Fin m))
    (T : ℕ) (r : ι → Fin (n+1)) (P : Jets (Letter m ι) H) :
    applyI (G.orient S) T r (rename (Prod.map (swapEnds S) id) P) =
      orientation S (H+T) • applyI G T r P := by
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : G.Connected ∧ G.Laman H T
    · rw [applyI_eq _ (h.1.orient S) (h.2.orient S), applyI_eq _ h.1 h.2]
      apply MvPolynomial.funext
      intro x
      rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_contract, eval_contract]
      simp only [amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        substitute_swap]
      exact Iz_orient G S h.1 h.2 _ _
    · have hn : ¬((G.orient S).Connected ∧ (G.orient S).Laman H T) := by
        intro hh
        have hg := hh.1.orient S
        have hl := hh.2.orient S
        rw [orient_twice] at hg hl
        exact h ⟨hg,hl⟩
      simp [applyI,h,hn]

end HTProof.Pairing
