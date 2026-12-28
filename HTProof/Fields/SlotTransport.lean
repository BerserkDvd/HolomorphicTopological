module

public import HTProof.Fields.WickComposition

/-!
# Numberings of intermediate jet variables

Layer F, statement F1. The edge order is held fixed. A bijection on
the remaining variables preserving their owners commutes with the
contraction. The intermediate variables can themselves be ends of
edges in the next contraction.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {n m m' k H T : ℕ} {ι κ : Type}

def along (e : m = m') (f : ι → κ) : Letter m ι → Letter m' κ :=
  Sum.map (Fin.cast e) (Sum.map (Fin.cast e) f)

theorem applyI_extend [Fintype ι] [Fintype κ] (F : Graph (n+1) m) (G : Graph (n+1) m')
    (r : ι → Fin (n+1)) (s : κ → Fin (n+1)) (e : m = m') (f : ι ↪ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = F.src i) (ht : ∀ i, G.tgt (Fin.cast e i) = F.tgt i)
    (hf : ∀ i, s (f i) = r i) (hoff : ∀ i, i ∉ Set.range f → s i = Fin.last n)
    (T : ℕ) (P : Jets (Letter m ι) H) :
    applyI G T s (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (applyI F T r P) := by
  subst m'
  have h : G = F := by
    have h₁ : G.src = F.src := funext hs
    have h₂ : G.tgt = F.tgt := funext ht
    cases G
    simp only at h₁ h₂
    subst_vars
    rfl
  subst G
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases hg : F.Connected ∧ F.Laman H T
    · rw [applyI_eq _ hg.1 hg.2, applyI_eq _ hg.1 hg.2]
      apply MvPolynomial.funext
      intro x
      have hr (v : Fin n) : remainder s x v.castSucc =
          remainder r (x ∘ Prod.map f id) v.castSucc := by
        funext a
        unfold remainder
        symm
        refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
        · intro i hi
          rw [hoff _ hi,ite_eq_right (Fin.castSucc_lt_last v).ne.symm]
        · intro i
          rw [hf]
          rfl
      have hp : substitute _ x (rename (Prod.map (along rfl f) id) P) =
          substitute _ (x ∘ Prod.map f id) P := by
        induction P using MvPolynomial.induction_on with
        | C c => simp [substitute]
        | add P Q h h' => rw [map_add, map_add, map_add, h, h']
        | mul_X P i h =>
          rw [map_mul, map_mul, map_mul, h]
          rcases i with ⟨e|e|i,a⟩ <;> simp [substitute, along]
      rw [eval_rename, eval_contract, eval_contract]
      simp only [amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hp, hr]
    · simp [applyI,hg]

theorem applyI_along [Fintype ι] [Fintype κ] (F : Graph (n+1) m) (G : Graph (n+1) m')
    (r : ι → Fin (n+1)) (s : κ → Fin (n+1)) (e : m = m') (f : ι ≃ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = F.src i) (ht : ∀ i, G.tgt (Fin.cast e i) = F.tgt i)
    (hf : ∀ i, s (f i) = r i) (T : ℕ) (P : Jets (Letter m ι) H) :
    applyI G T s (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (applyI F T r P) :=
  applyI_extend F G r s e f.toEmbedding hs ht hf
    (fun i hi => (hi (f.surjective i)).elim) T P

/-- Spectator labels not in the selected word contribute no
independent momentum to the first operation. -/
theorem onBlock_extend [Fintype ι] [Fintype κ] {k' : ℕ}
    (F : Graph (k+1) m) (G : Graph k' m') (u : Fin k' ↪ Fin n)
    (r : ι → Fin (k+1)) (s : κ → Fin n) (c : k+1 = k') (e : m = m') (f : ι ↪ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = Fin.cast c (F.src i))
    (ht : ∀ i, G.tgt (Fin.cast e i) = Fin.cast c (F.tgt i))
    (hf : ∀ i, s (f i) = u (Fin.cast c (r i)))
    (hoff : ∀ i, i ∉ Set.range f → s i ∉ Set.range u) (T : ℕ) (P : Jets (Letter m ι) H) :
    onBlock G T u s (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (applyI F T r P) := by
  subst k'
  refine applyI_extend F G r (restrictOwner u s) e f hs ht ?_ ?_ T P
  · intro i
    have hh : ∃ j, u j = s (f i) := ⟨r i,(hf i).symm⟩
    rw [restrictOwner,dite_eq_left hh]
    exact u.injective ((Classical.choose_spec hh).trans (hf i))
  · intro i hi
    exact dite_eq_right (hoff _ hi)

theorem onBlock_along [Fintype ι] [Fintype κ] (F : Graph k m) (G : Graph k m')
    (u : Fin k ↪ Fin n) (r : ι → Fin n) (s : κ → Fin n) (e : m = m') (f : ι ≃ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = F.src i) (ht : ∀ i, G.tgt (Fin.cast e i) = F.tgt i)
    (hf : ∀ i, s (f i) = r i) (T : ℕ) (P : Jets (Letter m ι) H) :
    onBlock G T u s (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (onBlock F T u r P) := by
  cases k with
  | zero => simp [onBlock]
  | succ k =>
    refine applyI_along _ _ _ _ _ _ hs ht ?_ _ _
    intro i
    simp only [restrictOwner, hf]

variable (F : Graph (n+1) m) (B : Finset (Fin (n+1)))

abbrev Both (ι : Type) := Letter (F.edgeSet B).card (Letter (F.edgeSet B)ᶜ.card ι)

def mergeSlots : Both F B ι → Letter m ι :=
  Sum.elim (fun i => .inl (F.innerEdge B i).val)
    (Sum.elim (fun i => .inr (.inl (F.innerEdge B i).val))
      (Sum.elim (fun j => .inl (F.outerEdge B j).val)
        (Sum.elim (fun j => .inr (.inl (F.outerEdge B j).val))
          (fun k => .inr (.inr k)))))

def middleOwner (r : ι → Fin (n+1)) : Letter (F.edgeSet B)ᶜ.card ι → Fin (n+1) :=
  Sum.elim (fun j => F.src (F.outerEdge B j))
    (Sum.elim (fun j => F.tgt (F.outerEdge B j)) r)

theorem direct_merge [Fintype ι] (r : ι → Fin (n+1)) (hm : 0 < m) (T : ℕ)
    (Q : Jets (Both F B ι) H) :
    direct B r F T (rename (Prod.map (mergeSlots F B) id) Q) =
    applyI (F.contract B) T (collapse B ∘ r)
      (onBlock (F.induced B) T (B.orderEmbOfFin rfl).toEmbedding (middleOwner F B r) Q) := by
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m =>
    have he : Prod.map (mergeSlots F B) (id : Fin H → Fin H) =
        (stageEquiv F B ι H).symm := by
      funext ⟨i,a⟩
      rcases i with i|i|i|i|i <;> rfl
    rw [he, direct, rename_rename, Equiv.self_comp_symm, rename_id]
    rfl

end HTProof.Pairing
end
