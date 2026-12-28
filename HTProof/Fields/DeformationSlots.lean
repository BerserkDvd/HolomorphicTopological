module

public import HTProof.Fields.DeformationWordSum

/-!
# Changing one input of an ordered expansion

The replacement test keeps a prefix and a suffix of the ordered product
fixed. In particular it never moves an odd coefficient past a neighbour.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.WordSum
open Function
open scoped Classical

variable {R X M α β : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [Fintype α] [Fintype β] {n : ℕ}

theorem congr_slots (w : α → X) (c : α → R) (v : β → X) (b : β → R)
    (F : (Fin n → X) → R →ₗ[ℂ] M)
    (he : ∀ (z : Fin n → X) (i : Fin n) (p q : R),
      ∑ j, F (update z i (w j)) (p * c j * q) =
      ∑ j, F (update z i (v j)) (p * b j * q)) :
    ordered w c F = ordered v b F := by
  induction n with
  | zero =>
    rw [ordered,ordered,Fintype.sum_unique,Fintype.sum_unique,List.ofFn_zero,List.ofFn_zero]
    rw [Subsingleton.elim (w ∘ default : Fin 0 → X) (v ∘ default)]
  | succ n ih =>
    rw [succ,succ]
    have hs (i : α) : ordered w c (fun e : Fin n → X =>
        (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) =
        ordered v b (fun e : Fin n → X =>
        (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) := by
      apply ih
      intro z j p q
      simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,Fin.cons_update,mul_assoc]
        using he (Fin.cons (w i) z) j.succ (c i * p) q
    simp_rw [hs,ordered,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset β))]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : Nonempty X
    · obtain ⟨x⟩ := hx
      simpa only [Fin.update_cons_zero,one_mul] using
        he (Fin.cons x (v ∘ e)) 0 1 (List.ofFn (b ∘ e)).prod
    · have : IsEmpty α := ⟨fun i => hx ⟨w i⟩⟩
      have : IsEmpty β := ⟨fun i => hx ⟨v i⟩⟩
      simp

end HTProof.Pairing.Defect.WordSum
end
