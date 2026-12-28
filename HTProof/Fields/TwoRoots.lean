module

public import HTProof.Fields.BlockPermutation

/-!
# Independent input orders in the two brackets

Layer F, statement F1. The ordered field signs compensate the graph
signs even when the origin of each bracket is moved independently.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph

variable {n m k H T : ℕ} (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))
  (r : Fin k → Fin (n+1))

theorem marked_letters (i : Letter (G.edgeSet C)ᶜ.card (Fin k)) :
    i ∈ blockLetters (C.orderEmbOfFin rfl).toEmbedding (remainingOwner r G C) ↔
      Sum.elim (G.contract C).src
        (Sum.elim (G.contract C).tgt (collapse C ∘ r)) i = Fin.last _ := by
  have hr (x : Fin (n+1)) : x ∈ Set.range (C.orderEmbOfFin rfl).toEmbedding ↔ x ∈ C := by
    constructor
    · rintro ⟨j,rfl⟩
      exact C.orderEmbOfFin_mem rfl j
    · intro hx
      obtain ⟨j,hj⟩ := (innerVertex C).surjective ⟨x,hx⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  rw [blockLetters, Finset.mem_filter, and_iff_right (Finset.mem_univ _), hr]
  rcases i with e|e|i <;>
    simp only [remainingOwner, Graph.contract, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      collapse_last]

variable (π : Equiv.Perm (Fin C.card)) (σ : Equiv.Perm (Fin (Cᶜ.card+1)))

noncomputable def reordered (T : ℕ) (P : Jets (Stages G C (Fin k)) H) : Jets (Fin k) H :=
  applyI ((G.contract C).permVertices σ) T (σ ∘ (collapse C ∘ r))
    (onBlock ((G.induced C).permVertices π) T
      (π.symm.toEmbedding.trans (C.orderEmbOfFin rfl).toEmbedding) (remainingOwner r G C) P)

theorem reordered_eq (T : ℕ) (P : Jets (Stages G C (Fin k)) H) :
    reordered G C r π σ T P -
        (permSign σ (H+T) * permSign π (H+T)) • successive G C r T P ∈ totals (Fin k) H := by
  let u := (C.orderEmbOfFin rfl).toEmbedding
  let X := onBlock ((G.induced C).permVertices π) T (π.symm.toEmbedding.trans u)
    (remainingOwner r G C) P
  let Y := onBlock (G.induced C) T u (remainingOwner r G C) P
  have h := applyI_block (G.contract C) (collapse C ∘ r) (Fin.last _) T (marked_letters G C r)
    (onBlock_permute (G.induced C) u (remainingOwner r G C) π P T)
  let F := linearI (G.contract C) T (collapse C ∘ r) (H := H)
  change F (X - permSign π (H+T) • Y) ∈ _ at h
  rw [map_sub, map_smul] at h
  have hm := (totals (Fin k) H).mul_mem_left (MvPolynomial.C (permSign σ (H+T))) h
  rw [← MvPolynomial.smul_eq_C_mul, smul_sub, smul_smul] at hm
  have he := applyI_rename σ (collapse C ∘ r) (G.contract C) T X
  change applyI _ _ _ X - permSign σ (H+T) • F X ∈ _ at he
  have hh := (totals _ _).add_mem he hm
  rw [sub_add_sub_cancel] at hh
  exact hh

/-- Transport the original labels, keeping both changes of input order. -/
noncomputable def orderedDirect {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M (Fin k)) H) : Jets (Fin k) H :=
  match M, F, P with
  | 0, _, _ => 0
  | _ + 1, F, P => reordered F C r π σ T (MvPolynomial.rename (stageEquiv F C (Fin k) H) P)

theorem orderedDirect_eq {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M (Fin k)) H) :
    orderedDirect C r π σ F T P -
      (permSign σ (H+T) * permSign π (H+T)) • direct C r F T P ∈ totals (Fin k) H := by
  cases M with
  | zero => simp [orderedDirect, direct]
  | succ M => exact reordered_eq F C r π σ T (MvPolynomial.rename (stageEquiv F C (Fin k) H) P)

end HTProof.Pairing
