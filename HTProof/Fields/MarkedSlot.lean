module

public import HTProof.Fields.GradedInputs
public import HTProof.Fields.SelectedSlots

/-!
# Inserting a jet polynomial at the marked input

Layer F, statements F1 and F2. Multiplication by a total momentum
in the shorter word becomes precisely the Leibniz sum at the marked
vertex. Thus insertion of the first output is a linear map on its
quotient by total derivatives, before applying the second bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n k l H : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  {ι : Type}

abbrev JetClass (k H : ℕ) :=
  Jets (Fin k) H ⧸ (totals (Fin k) H).restrictScalars ℂ

def jetClass (k H : ℕ) : Jets (Fin k) H →ₗ[ℂ] JetClass k H :=
  ((totals (Fin k) H).restrictScalars ℂ).mkQ

def groupWord (odd : ι → Bool) (w : Fin l → Fin (n+1)) (a : Fin l → ι) (H : ℕ) :
    Jets (Fin l) H →ₗ[ℂ] Inputs odd (w ∘ Tuple.sort w) H :=
  (inputRelations odd (w ∘ Tuple.sort w) H).mkQ.comp
    ((Finsupp.lsingle (a ∘ Tuple.sort w)).comp
      (rename (Prod.map (Tuple.sort w).symm id)).toLinearMap)

theorem groupWord_total (odd : ι → Bool) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (v : Fin (n+1)) (j : Fin H) (P : Jets (Fin l) H) :
    groupWord odd w a H (atInput w v j * P) = 0 := by
  have he : rename (Prod.map (Tuple.sort w).symm id) (atInput w v j) =
      atInput (w ∘ Tuple.sort w) v j := by
    rw [atInput, atInput, map_sum]
    refine Fintype.sum_equiv (Tuple.sort w).symm _ _ fun i => ?_
    simp [apply_ite (rename (R := ℂ) (Prod.map (Tuple.sort w).symm (id : Fin H → Fin H)))]
  change inputWord odd (w ∘ Tuple.sort w) (a ∘ Tuple.sort w)
    (rename (Prod.map (Tuple.sort w).symm id) (atInput w v j * P)) = 0
  rw [map_mul,he]
  exact inputWord_total _ _ (Submodule.subset_span ⟨v,j,_,rfl⟩)

variable (q : Matching (sectionOwner w hB))

def nextOwner := collapse B ∘ freeOwner (includeMatching q).val

theorem marked_total (j : Fin H) :
    rename (Prod.map (selectedFree q) id) (total j) = atInput (nextOwner q) (Fin.last _) j := by
  rw [total,map_sum,atInput]
  refine Fintype.sum_of_injective _ (selectedFree q).injective _ _ ?_ ?_
  · intro i hi
    rw [ite_eq_right]
    simpa only [nextOwner, Function.comp_apply, collapse_last, ← selected_range] using hi
  · intro i
    rw [ite_eq_left,rename_X]
    · rfl
    · rw [nextOwner,Function.comp_apply,collapse_last,← selected_range]
      exact ⟨i,rfl⟩

def injectJet (Q : Jets (Fin (sectionSet w Bᶜ).card) H) :
    Jets (Fin (unused q).card) H →ₗ[ℂ] Jets (Fin (unused (includeMatching q).val).card) H :=
  (LinearMap.mulLeft ℂ (rename (Prod.map (exteriorFree q) id) Q)).comp
    (rename (Prod.map (selectedFree q) id)).toLinearMap

theorem injectJet_total (Q : Jets (Fin (sectionSet w Bᶜ).card) H)
    (j : Fin H) (P : Jets (Fin (unused q).card) H) :
    injectJet q Q (total j * P) =
      atInput (nextOwner q) (Fin.last _) j * injectJet q Q P := by
  change substituteOutput q (total j * P) Q = _ * substituteOutput q P Q
  rw [substituteOutput,substituteOutput,map_mul,marked_total,mul_left_comm]

variable (odd : ι → Bool) (a : Fin l → ι) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

/-- The block output is the last input of the second bracket. -/
def slot : JetClass (unused q).card H →ₗ[ℂ]
    Inputs odd (nextOwner q ∘ Tuple.sort (nextOwner q)) H :=
  ((totals (Fin (unused q).card) H).restrictScalars ℂ).liftQ
    ((groupWord odd (nextOwner q) (a ∘ freeLabel (includeMatching q).val) H).comp
      (injectJet q Q)) (by
    intro P h
    let f := (groupWord odd (nextOwner q) (a ∘ freeLabel (includeMatching q).val) H).comp
      (injectJet q Q)
    suffices ∀ R, f (P * R) = 0 by
      rw [LinearMap.mem_ker]
      simpa only [mul_one,f] using this 1
    change P ∈ Submodule.span (Jets (Fin (unused q).card) H) (Set.range total) at h
    induction h using Submodule.span_induction with
    | mem P h =>
      obtain ⟨j,rfl⟩ := h
      intro R
      unfold f
      rw [LinearMap.comp_apply,injectJet_total,groupWord_total]
    | zero => simp
    | add P S _ _ hp hs =>
      intro R
      rw [add_mul,map_add,hp,hs,zero_add]
    | smul r P _ hp =>
      intro R
      rw [smul_eq_mul,mul_comm r P,mul_assoc]
      exact hp _)

theorem slot_apply (R : Jets (Fin (unused q).card) H) :
    slot q odd a Q (jetClass _ _ R) =
      groupWord odd (nextOwner q) (a ∘ freeLabel (includeMatching q).val) H
        (substituteOutput q R Q) := rfl

end HTProof.Pairing
end
