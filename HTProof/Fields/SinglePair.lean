module

public import HTProof.Fields.WordFibres
public import HTProof.Fields.WordSpan
public import HTProof.Universal.GraphOneEdge

/-!
# One contraction between two words

Layer F of `SPEC.md`, statement F2. The graph of a matching with one pair has one edge, and its
weight is `exp(-λ · z)`. So the contraction replaces the derivatives on the paired letter of
the first word by minus the total derivative of the rest of that word, and the derivatives on
the paired letter of the second word by the total derivative of the rest of the first word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Koszul
open scoped Classical

variable {H T k l : ℕ}

/-- The total momentum of the free letters at the first vertex. -/
def momentum (r : Fin k → Fin 2) (c : Fin H) : Jets (Fin k) H :=
  ∑ i, if r i = 0 then X (i, c) else 0

/-- The substitution made by one edge from the first vertex to the second. -/
def singleEdgeValue (r : Fin k → Fin 2) : Jets (Letter 1 (Fin k)) H →ₐ[ℂ] Jets (Fin k) H :=
  aeval fun p => Sum.elim (fun _ => -momentum r p.2)
    (Sum.elim (fun _ => momentum r p.2) (fun i => X (i, p.2))) p.1

theorem applyI_oneEdge (hd : 0 < H + T) (r : Fin k → Fin 2)
    (P : Jets (Letter 1 (Fin k)) H) : applyI oneEdge T r P = singleEdgeValue r P := by
  rw [applyI_eq oneEdge oneEdge.connected_two (oneEdge.laman_one_edge H T)]
  apply MvPolynomial.funext
  intro x
  rw [eval_contract, amplitude, LinearMap.comp_apply, Iz_oneEdge hd]
  let f : Fin 1 × Fin H → ℂ := fun p => -remainder r x (Fin.castSucc 0) p.2
  have hm (c : Fin H) : eval x (momentum r c) = remainder r x (Fin.castSucc 0) c := by
    simp only [momentum, map_sum, remainder]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_ite (eval x), eval_X, map_zero]
    rfl
  have h : (aeval f).comp (substitute 1 x) = (aeval x).comp (singleEdgeValue r) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e | e | i, c⟩ <;>
      simp only [AlgHom.comp_apply, substitute, singleEdgeValue, aeval_X, Sum.elim_inl,
        Sum.elim_inr, map_neg, f, aeval_eq_eval, hm, neg_neg, aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply]
  exact DFunLike.congr_fun h P

theorem singleEdgeValue_tensor (r : Fin k → Fin 2) (e : Fin l ≃ Letter 1 (Fin k))
    (u : Fin l → MvPolynomial (Fin H) ℂ) :
    singleEdgeValue r (rename (Prod.map e id) (tensorJets u)) =
      aeval (fun c => -momentum r c) (u (e.symm (.inl 0))) *
        aeval (fun c => momentum r c) (u (e.symm (.inr (.inl 0)))) *
          ∏ i, rename (fun c => (i, c)) (u (e.symm (.inr (.inr i)))) := by
  let φ : Jets (Fin l) H →ₐ[ℂ] Jets (Fin k) H := (singleEdgeValue r).comp (rename (Prod.map e id))
  have hφ (i : Fin l) (v : MvPolynomial (Fin H) ℂ) : φ (rename (fun c => (i, c)) v) =
      aeval (fun c => φ (X (i, c))) v := by
    have h : φ.comp (rename fun c => (i, c)) = aeval fun c => φ (X (i, c)) := by
      apply MvPolynomial.algHom_ext
      intro c
      rw [AlgHom.comp_apply, rename_X, aeval_X]
    exact DFunLike.congr_fun h v
  have hx (j : Letter 1 (Fin k)) (c : Fin H) : φ (X (e.symm j, c)) =
      Sum.elim (fun _ => -momentum r c) (Sum.elim (fun _ => momentum r c)
        (fun i => X (i, c))) j := by
    simp only [φ, AlgHom.comp_apply, rename_X, Prod.map_apply, Equiv.apply_symm_apply, id_eq,
      singleEdgeValue, aeval_X]
  have hr (i : Fin k) : (rename fun c => (i, c) :
      MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Fin k) H) = aeval fun c => X (i, c) := by
    apply MvPolynomial.algHom_ext
    intro c
    rw [rename_X, aeval_X]
  change φ (tensorJets u) = _
  rw [tensorJets, map_prod, ← Equiv.prod_comp e.symm]
  simp only [hφ, hx, hr]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one,
    ← mul_assoc]
  rfl

/-- A function of the free letters depends only on their increasing enumeration. -/
theorem freeLabel_unique {n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) {g : Fin k → Fin l}
    (hg : StrictMono g) (hu : ∀ i, i ∈ unused p ↔ ∃ r, g r = i) {M : Sort*}
    (F : ∀ {k : ℕ}, (Fin k → Fin l) → M) : F (freeLabel p) = F g := by
  have hc : (unused p).card = k := by
    have h : unused p = Finset.univ.map ⟨g, hg.injective⟩ := by
      ext i
      simp [hu]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst hc
  exact congrArg (F (k := (unused p).card))
    (Finset.orderEmbOfFin_unique rfl (fun r => (hu _).mpr ⟨r, rfl⟩) hg).symm

variable {w : Fin l → Fin 2}

/-- The matching with one pair, from a letter of the first word to a letter of the second. -/
def onePair (hw : Monotone w) {s t : Fin l} (hs : w s = 0) (ht : w t = 1) : Matching w :=
  ⟨{toLex (s, t)}, by
    have hst : s < t := lt_of_not_ge fun h => by
      have := hw h
      rw [hs, ht] at this
      exact absurd this (by decide)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_singleton.mp he]
      exact hst
    · intro e he
      rw [Finset.mem_singleton.mp he]
      change w s ≠ w t
      rw [hs, ht]
      decide
    · intro e he f hf h
      exact absurd ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm) h⟩

theorem sum_onePair (hw : Monotone w) {M : Type*} [AddCommMonoid M] (F : Matching w → M) :
    ∑ p : Matching w with p.val.card = 1, F p =
      ∑ s : {s // w s = 0}, ∑ t : {t // w t = 1}, F (onePair hw s.prop t.prop) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun st _ => onePair hw st.1.prop st.2.prop) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro st _
    simp [onePair]
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ _ ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ _ h
    have he := Finset.singleton_injective (congrArg Subtype.val h)
    have he' := toLex.injective he
    simp only [Prod.mk.injEq] at he' ⊢
    exact ⟨Subtype.ext he'.1, Subtype.ext he'.2⟩
  · intro p hp
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hp).2
    have hm : e ∈ p.val := by simp [he]
    have hlt := lt_of_le_of_ne (hw (p.prop.ordered e hm).le) (p.prop.separate e hm)
    have h0 : w (ofLex e).1 = 0 := by omega
    have h1 : w (ofLex e).2 = 1 := by omega
    exact ⟨(⟨_, h0⟩, ⟨_, h1⟩), Finset.mem_univ _, Subtype.ext he.symm⟩

section Value

variable (hw : Monotone w) {s t : Fin l} (hs : w s = 0) (ht : w t = 1)

theorem onePair_graph :
    (graph (onePair hw hs ht) : Graph 2 1) = oneEdge := by
  refine eq_oneEdge _ ?_
  have h := label_mem (onePair hw hs ht) (0 : Fin 1)
  change w (ofLex (label (onePair hw hs ht) (0 : Fin 1))).1 = 0
  rw [Finset.mem_singleton.mp h]
  exact hs

theorem mem_unused_onePair (i : Fin l) :
    i ∈ unused (onePair hw hs ht) ↔ i ≠ s ∧ i ≠ t := by
  simp [unused, onePair, ends]

/-- The polynomial in the derivatives of the free letters `g` left by the pair `s, t`. -/
def pairPolynomial (w : Fin l → Fin 2) (s t : Fin l) (u : Fin l → MvPolynomial (Fin H) ℂ)
    (g : Fin k → Fin l) : Jets (Fin k) H :=
  aeval (fun c => -momentum (w ∘ g) c) (u s) * aeval (fun c => momentum (w ∘ g) c) (u t) *
    ∏ r, rename (fun c => (r, c)) (u (g r))

theorem wickJet_onePair (hd : 0 < H + T) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    wickJet (onePair hw hs ht) T (tensorJets u) =
      pairPolynomial w s t u (freeLabel (onePair hw hs ht)) := by
  let p := onePair hw hs ht
  refine (congrArg (fun F : Graph 2 1 => applyI F T (freeOwner p) (arrange p (tensorJets u)))
    (onePair_graph hw hs ht)).trans ((applyI_oneEdge hd (freeOwner p) _).trans
      ((singleEdgeValue_tensor (freeOwner p) (places p) u).trans ?_))
  have he := Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))
  have h1 : (places p).symm (.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = s :=
    congrArg (fun e : Edge l => (ofLex e).1) he
  have h2 : (places p).symm (.inr (.inl (⟨0, Nat.one_pos⟩ : Fin 1))) = t :=
    congrArg (fun e : Edge l => (ofLex e).2) he
  exact congrArg₂ (fun a b => aeval (fun c => -momentum (freeOwner p) c) (u a) *
    aeval (fun c => momentum (freeOwner p) c) (u b) *
      ∏ r, rename (fun c => (r, c)) (u (freeLabel p r))) h1 h2

end Value

end HTProof.Pairing
end
