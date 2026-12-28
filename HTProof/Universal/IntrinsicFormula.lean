module

public import HTProof.Universal.IntrinsicLocalKernel
public import HTProof.Universal.DefectFormula

/-!
# Local differential operators for the fixed-ratio limit

Section 7, U8(d). The normal jet expansion depends on the restricted
times. Pulling its scalar coefficients back along the inclusion of
bulk clocks preserves the finite span of jets, uniformly in the test.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m a h t r s k l : ℕ}

section
variable {D : Finset (Fin (n+1))} {f : Coefficient D h t r s}
  (hf : Derived D f)
  (C : Times m → Fin m → Fin n → ℂ) (E : Times a → Fin a → Fin Dᶜ.card → ℂ)
  (j : Fin a ↪ Fin m)

include hf
theorem jet_formula (q : Fin k → Fin m × Fin h) (w : Fin l → Fin a × Fin r) :
    Formula D (fun u b => jointJet (C u) (E (u ∘ j)) w k q (f b)) := by
  induction k generalizing f with
  | zero =>
    simp only [jointJet]
    exact (normal_formula hf E w).pull (fun u => u ∘ j)
  | succ k ih =>
    simp only [jointJet]
    exact .sum fun j : Fin n =>
      (ih (hf.tangent j.castSucc (q 0).2) (Fin.tail q)).mul (fun u => C u (q 0).1 j)
end

section
variable {D : Finset (Fin (n+1))} {f : Coefficient D h t r s}
  {G : Graph (n+1) (m+1)} {B : Graph (Dᶜ.card+1) a} (j : Fin a ↪ Fin (m+1))
  (I : Finset (PosDir (n+1) h t)) (J : Finset (PosDir Dᶜ.card r s))
  (K : Finset (Fin (m+1))) (U : Finset (Fin a)) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin a × Fin r)

theorem joint_localizes (hg : G.Connected) (hb : B.Connected)
    (hl : Balanced n Dᶜ.card m a h t r s) (hk : K.card + U.card ≤ m)
    (hf : Derived D f) (hen : ∀ b, ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (f b)) :
    Localizes D (fun b => jointIntegrand G.lift B j I J K U q w (f b)) := by
  let C := fun u => Classical.epsilon (G.IsResponse u)
  let E := fun u => Classical.epsilon (B.IsResponse u)
  refine ⟨?_,fun u b => jointSymbol G B j I J K U q w (f b) u (C u) (E (u ∘ j)),?_,?_⟩
  · intro b u hu
    obtain ⟨v,hv⟩ := hen b
    exact joint_fibre j I J K U q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos) hv hu
  · unfold jointSymbol
    simp only [mul_comm _ (G.sMoment _ _ _),mul_comm _ (B.sMoment _ _ _)]
    apply Formula.sum
    intro A
    apply Formula.sum
    intro F
    exact (((jet_formula hf C E j (slotWord A q) (slotWord F w)).mul
      (fun u => G.sMoment h (realPart A) u)).mul (fun u => B.sMoment r (realPart F) (u ∘ j))).mul _
  · intro b u hu
    obtain ⟨v,hv⟩ := hen b
    exact joint_limit j I J K U q w hg hb hu hv hl hk
      (Classical.epsilon_spec (G.exists_response hg hu))
      (Classical.epsilon_spec (B.exists_response hb (t := u ∘ j) (fun i => hu _)))
end

end HTProof.Graph.Defect.Intrinsic
end
