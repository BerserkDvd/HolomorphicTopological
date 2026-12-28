module

public import HTProof.Fields.ListDescent

/-!
# Exchanging two adjacent letters

Layer F, statement F2. It suffices to check the signed exchange on
tuples of fixed length. The same test applies to lists of any length.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

variable {ι M A : Type} [AddCommGroup M] [Module ℂ M] {H : ℕ} {odd : ι → Bool}

theorem list_swap (L K : List A) (a b : A) :
    ∃ (l : ℕ) (w : Fin l → A) (i j : Fin l), i.val+1 = j.val ∧ w i = a ∧ w j = b ∧
      List.ofFn w = L ++ a :: b :: K ∧ List.ofFn (w ∘ Equiv.swap i j) = L ++ b :: a :: K := by
  let S := L ++ a :: b :: K
  let i : Fin S.length := ⟨L.length,by simp [S]⟩
  let j : Fin S.length := ⟨L.length+1,by simp [S]⟩
  have hi : S.get i = a := by simp [S,i,List.getElem_append_right]
  have hj : S.get j = b := by simp [S,j,List.getElem_append_right]
  refine ⟨_,S.get,i,j,rfl,hi,hj,List.ofFn_get _,?_⟩
  apply List.ext_getElem
  · simp [S,Nat.add_assoc]
  intro k hk hk'
  rw [List.getElem_ofFn,Function.comp_apply]
  by_cases ha : k = L.length
  · subst k
    rw [show (⟨L.length,_⟩ : Fin S.length) = i from rfl,Equiv.swap_apply_left,hj]
    simp [List.getElem_append_right]
  by_cases hb : k = L.length+1
  · subst k
    rw [show (⟨L.length+1,_⟩ : Fin S.length) = j from rfl,Equiv.swap_apply_right,hi]
    simp [List.getElem_append_right]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (congrArg Fin.val h))
    (fun h => hb (congrArg Fin.val h)),List.get_eq_getElem]
  by_cases hl : k < L.length
  · simp [S,List.getElem_append_left hl]
  have hl' : 2 ≤ k - L.length := by omega
  simp only [S,List.getElem_append_right (le_of_not_gt hl),List.getElem_cons]
  split_ifs <;> first | omega | rfl

def tupleRule (F : ∀ {l : ℕ}, (Fin l → Jet ι H) → M)
    (hs : ∀ {l : ℕ} (w : Fin l → Jet ι H) (i j : Fin l), i.val+1 = j.val →
      F (w ∘ Equiv.swap i j) = exchange odd (w i).1 (w j).1 • F w) : signedLists odd H M :=
  ⟨fun L => F L.get,by
    have e {l : ℕ} (w : Fin l → Jet ι H) : F (List.ofFn w).get = F w :=
      congrArg (fun t : Σ n, Fin n → Jet ι H => F t.2)
        (List.equivSigmaTuple.apply_symm_apply ⟨l,w⟩)
    intro L K a b
    obtain ⟨l,w,i,j,h,ha,hb,ha',hb'⟩ := list_swap L K b a
    dsimp only
    rw [← ha',← hb',e,e,hs w i j h,ha,hb]
    simp only [exchange,and_comm]⟩

end HTProof.Pairing.Operator
end
