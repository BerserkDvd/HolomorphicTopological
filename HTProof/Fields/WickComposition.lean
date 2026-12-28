module

public import HTProof.Fields.QuadraticComposition

/-!
# Contracting two lists without first identifying the edge variables

Layer F, statement F1. Reorder the original input letters into the
two lists of pairs and the final free letters. Give the result directly
to the first contraction, then give its output to the second. The
target sign of an outer edge is imposed by the second contraction.
The resulting map is exactly the composite used in the quadratic sum.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n m k H T : ℕ} {ι : Type} [Fintype ι]

/-- One target derivative can be moved to the source with a minus sign,
even in the presence of other derivatives on that edge. -/
theorem applyI_target (F : Graph (n+1) m) (T : ℕ) (r : ι → Fin (n+1))
    (e : Fin m) (a : Fin H) (P : Jets (Letter m ι) H) :
    applyI F T r (X (.inr (.inl e),a) * P) = applyI F T r (-X (.inl e,a) * P) := by
  cases m with
  | zero => exact Fin.elim0 e
  | succ m =>
    by_cases h : F.Connected ∧ F.Laman H T
    · apply MvPolynomial.funext
      intro x
      rw [applyI_eq F h.1 h.2, applyI_eq F h.1 h.2, eval_contract, eval_contract]
      simp only [amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply, substitute,
        map_mul (aeval _), map_neg, aeval_X, Sum.elim_inr, Sum.elim_inl]
    · simp [applyI,h]

theorem onBlock_target {N M : ℕ} (F : Graph N M) (T : ℕ)
    (u : Fin N ↪ Fin n) (r : ι → Fin n)
    (e : Fin M) (a : Fin H) (P : Jets (Letter M ι) H) :
    onBlock F T u r (X (.inr (.inl e),a) * P) =
      onBlock F T u r (-X (.inl e,a) * P) := by
  cases N with
  | zero => rfl
  | succ s => exact applyI_target F T _ e a P

theorem onBlock_free {N M : ℕ} (F : Graph N M) (T : ℕ)
    (u : Fin N ↪ Fin n) (r : ι → Fin n) (P : Jets ι H) (Q : Jets (Letter M ι) H) :
    onBlock F T u r (rename (fun i => (Sum.inr (Sum.inr i.1), i.2)) P * Q) =
      P * onBlock F T u r Q := by
  cases N with
  | zero => simp [onBlock]
  | succ s => exact applyI_free F _ T P Q

theorem compare_variables {α β B : Type} [Add B] (W : MvPolynomial β ℂ → B)
    (ha : ∀ P Q, W (P+Q) = W P + W Q) (f g : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial β ℂ)
    (h : ∀ i P, W (f (X i) * P) = W (g (X i) * P)) (R : MvPolynomial α ℂ) :
    W (f R) = W (g R) := by
  suffices ∀ P, W (f R * P) = W (g R * P) by simpa using this 1
  induction R using MvPolynomial.induction_on with
  | C c =>
    intro P
    rw [show f (MvPolynomial.C c) = MvPolynomial.C c from f.commutes c,
      show g (MvPolynomial.C c) = MvPolynomial.C c from g.commutes c]
  | add R S hr hs =>
    intro P
    rw [map_add, map_add, add_mul, add_mul, ha, ha, hr, hs]
  | mul_X R j hr =>
    intro P
    rw [map_mul, map_mul, mul_assoc, mul_assoc, hr, mul_left_comm, h, mul_left_comm]

variable (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

noncomputable def toTarget (j : Fin (m+1) × Fin H) : Stages G C ι × Fin H :=
  Sum.elim (fun p => (Sum.inr (Sum.inl p.1),p.2))
    (fun p => (Sum.inr (Sum.inr (Sum.inr (Sum.inl p.1))),p.2)) (G.splitLetter C j)

/-- A renaming only. Both letters of every pair are still present. -/
noncomputable def stageLabels (p : Letter (m+1) ι × Fin H) : Stages G C ι × Fin H :=
  Sum.elim (fun e => toEdge G C (e,p.2))
    (Sum.elim (fun e => toTarget G C (e,p.2)) (fun j => (toFree j,p.2))) p.1

variable (r : ι → Fin (n+1))

noncomputable def successive (T : ℕ) (P : Jets (Stages G C ι) H) : Jets ι H :=
  applyI (G.contract C) T (collapse C ∘ r)
    (onBlock (G.induced C) T (C.orderEmbOfFin rfl).toEmbedding (remainingOwner r G C) P)

theorem successive_target (T : ℕ) (j : Fin (m+1) × Fin H) (P : Jets (Stages G C ι) H) :
    successive G C r T (X (toTarget G C j) * P) =
      successive G C r T (-X (toEdge G C j) * P) := by
  unfold successive toTarget toEdge
  cases G.splitLetter C j with
  | inl i => rw [Sum.elim_inl, Sum.elim_inl, onBlock_target]
  | inr i =>
    let f : Letter (G.edgeSet C)ᶜ.card ι × Fin H → Stages G C ι × Fin H :=
      fun y => (.inr (.inr y.1),y.2)
    have he (y) : X (f y) = rename f (R := ℂ) (X y) := (rename_X f y).symm
    rw [Sum.elim_inr, Sum.elim_inr, he (.inr (.inl i.1),i.2), he (.inl i.1,i.2),
      ← map_neg, onBlock_free, onBlock_free, applyI_target]

theorem successive_eq_compose (T : ℕ) (P : Jets (Letter (m+1) ι) H) :
    successive G C r T (rename (stageLabels G C) P) = compose r C G T P := by
  refine compare_variables (successive G C r T) ?_ (rename (stageLabels G C))
    ((splitJets G C ι H).comp (differences _ _ _)) ?_ P
  · intro R S
    rw [successive, onBlock_add, applyI_add]
    rfl
  · rintro ⟨e|e|i,a⟩ Q <;>
      simp only [rename_X, stageLabels, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply,
        differences, aeval_X, splitJets, map_neg]
    exact successive_target G C r T (e,a) Q

noncomputable def originalLabels (p : Stages G C ι × Fin H) : Letter (m+1) ι × Fin H :=
  Sum.elim (fun e => (Sum.inl (G.innerEdge C e).val,p.2))
    (Sum.elim (fun e => (Sum.inr (Sum.inl (G.innerEdge C e).val),p.2))
      (Sum.elim (fun e => (Sum.inl (G.outerEdge C e).val,p.2))
        (Sum.elim (fun e => (Sum.inr (Sum.inl (G.outerEdge C e).val),p.2))
          (fun i => (Sum.inr (Sum.inr i),p.2))))) p.1

/-- Splitting the pairs preserves exactly the original jet variables. -/
noncomputable def stageEquiv (ι : Type) (H : ℕ) :
    Letter (m+1) ι × Fin H ≃ Stages G C ι × Fin H where
  toFun := stageLabels G C
  invFun := originalLabels G C
  left_inv := by
    rintro ⟨e|e|i,a⟩
    · by_cases h : e ∈ G.edgeSet C <;>
        simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceDIte, OrderIso.apply_symm_apply,
          stageLabels, toEdge, splitLetter, h, originalLabels]
    · by_cases h : e ∈ G.edgeSet C <;>
        simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceDIte, OrderIso.apply_symm_apply,
          stageLabels, toTarget, splitLetter, h, originalLabels]
    · rfl
  right_inv := by
    rintro ⟨i|i|j|j|u,a⟩
    · exact toEdge_inner G C i a
    · simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceDIte, originalLabels, stageLabels,
        toTarget, splitLetter, (G.innerEdge C i).prop]
      exact congrArg (fun t => (Sum.inr (Sum.inl t), a)) ((G.innerEdge C).symm_apply_apply i)
    · exact toEdge_outer G C j a
    · simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceDIte, originalLabels, stageLabels,
        toTarget, splitLetter, Finset.mem_compl.mp (G.outerEdge C j).prop]
      exact congrArg (fun t => (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))), a))
        ((G.outerEdge C).symm_apply_apply j)
    · rfl

/-- Apply the two operations directly to the original jet polynomial. -/
noncomputable def direct {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M ι) H) : Jets ι H :=
  match M, F, P with
  | 0, _, _ => 0
  | _ + 1, F, P => successive F C r T (rename (stageEquiv F C ι H) P)

theorem direct_eq_compose {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M ι) H) : direct C r F T P = compose r C F T P := by
  cases M with
  | zero => rfl
  | succ M => exact successive_eq_compose F C r T P

end HTProof.Pairing
