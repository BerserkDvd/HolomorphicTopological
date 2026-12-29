module

public import HTProof.Fields.MarkedSlot
public import HTProof.Fields.OperatorSubstitution
public import HTProof.Fields.SelectedWeight

/-!
# Output words of the local bracket

Layers F and D, statements F1 and D1. Compute a class of jets for
each possible surviving word. This is an output of the bracket in
two senses. Realization and summation give the value of the bracket,
which is an interaction (`bracket_output`). Insertion at the marked
vertex gives the next input, including its exterior derivatives.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul
open scoped Classical

variable {ι : Type} {n k l H T : ℕ} (G : PairingData ι H T) {w : Fin l → Fin (n+1)}
  (a : Fin l → ι) (c : ℂ)

def realizeClass : JetClass l H →ₗ[ℂ] In G.odd H :=
  (project G.odd H).comp
    (((totals (Fin l) H).restrictScalars ℂ).mapQ (outputDerivatives (derivatives G.odd H))
      (G.fields.letters a).realize (fun _ h => (G.fields.letters a).realize_mem h))

theorem realizeClass_apply (P : Jets (Fin l) H) :
    G.realizeClass a (jetClass _ _ P) =
      (totalsOp G.odd H).mkQ (remove G.odd H ((G.fields.letters a).realize P)) := rfl

/-- One summand of the bracket, with the loop and diagonal factors
and with the vacuum term removed. -/
def output (p : Matching w) (P : Jets (Fin l) H) : JetClass (unused p).card H :=
  if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
    (c ^ loops (n+1) p.val.card) •
      ((diagonal (H+T) (n+1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) •
        jetClass _ _ (wickJet p T P))
  else 0

theorem wickJet_off_laman (p : Matching w) (P : Jets (Fin l) H)
    (h : ¬(p.val.Nonempty ∧ (graph p).Laman H T)) : wickJet p T P = 0 := by
  have hz {m : ℕ} (F : Graph (n+1) m) (R : Jets (Letter m (Fin (unused p).card)) H)
      (h : ¬(0 < m ∧ F.Laman H T)) : applyI F T (freeOwner p) R = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      have hn : ¬(F.Connected ∧ F.Laman H T) := fun hg => h ⟨Nat.succ_pos _,hg.2⟩
      simp [applyI,hn]
  exact hz (graph p) (arrange p P) (by rwa [Finset.card_pos])

theorem bracket_output (hw : Monotone w) (hd : 0 < H+T) (P : Jets (Fin l) H) :
    G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar _ i c) hw hd
      (inputWord G.odd w a P) =
      ∑ p : Matching w, G.realizeClass (a ∘ freeLabel p) (G.output a c p P) := by
  rw [bracket_positive, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [output,positiveTerm]
  by_cases hu : (unused p).Nonempty
  · rw [ite_eq_left hu]
    split
    · simp only [map_smul,realizeClass_apply,mul_smul]
      rfl
    · rename_i h
      rw [wickJet_off_laman p P (fun he => h ⟨he.1,he.2,hu⟩)]
      simp
  · simp [hu]

variable {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner w hB)) (P : Jets (Fin (sectionSet w B).card) H)
  (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

theorem slot_output (hm : Monotone w) :
    slot q G.odd a Q (G.output (a ∘ sectionLabel w B) c q P) =
      let x := includeMatching q
      if allowedFirst B x H T ∧ (∃ i ∈ unused x.val, w i ∈ B) then
        (c ^ loops B.card x.val.val.card) •
          (firstFactor (oddPlaces G.odd a) (G.fields.coeff a) B x (H+T) •
            G.nextInput B x a (together w B P Q))
      else 0 := by
  dsimp only
  simp only [output,allowed_include,surviving_include,and_assoc]
  split
  · rw [map_smul,map_smul,slot_apply,firstFactor_eq q G a hm,
      show loops B.card (includeMatching q).val.val.card = loops (k+1) q.val.card by
        rw [include_card,hB]]
    unfold nextInput
    rw [firstJet_together]
    rfl
  · simp only [map_zero]
    rfl

end HTProof.Pairing.Operator.PairingData
end
