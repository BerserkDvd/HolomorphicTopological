module

public import HTProof.Universal.DefectJetSpan

/-!
# Stability of the local limit under the Berezin expansion

Section 7, U8(d). The test is allowed to vary throughout the limit.
The time coefficients in a formula are independent of the test.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k l : ℕ}

section
variable {D : Finset (Fin (n+1))} {f : Coefficient D h t r s}
  (hf : Derived D f)
  (C : Times m → Fin m → Fin n → ℂ) (E : Times m → Fin m → Fin Dᶜ.card → ℂ)

include hf
theorem normal_formula (w : Fin l → Fin m × Fin r) :
    Formula D (fun u b => normalJet (E u) l w (f b)) := by
  induction l generalizing f with
  | zero =>
    simp only [normalJet]
    exact .jet hf
  | succ l ih =>
    simp only [normalJet]
    exact .sum fun j => (ih (hf.normal j (w 0).2) (Fin.tail w)).mul (fun u => E u (w 0).1 j)

theorem jet_formula (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r) :
    Formula D (fun u b => jointJet (C u) (E u) w k q (f b)) := by
  induction k generalizing f with
  | zero =>
    simp only [jointJet]
    exact normal_formula hf E w
  | succ k ih =>
    simp only [jointJet]
    exact .sum fun j : Fin n =>
      (ih (hf.tangent j.castSucc (q 0).2) (Fin.tail q)).mul (fun u => C u (q 0).1 j)
end

variable {D : Finset (Fin n)} {P Q : Probe n h t r s → Points D h t r s (m+1) → ℂ}

/-- Integrate all positions first and scale the remaining time density
by the face Jacobian. -/
def Localizes (D : Finset (Fin n)) (P : Probe n h t r s → Points D h t r s (m+1) → ℂ) : Prop :=
  (∀ b, ∀ u ∈ posTimes (m+1), Integrable (fun z => P b (z,u)) volume) ∧
    ∃ p : Times (m+1) → Probe n h t r s → ℂ, Formula D p ∧
      ∀ b, ∀ u ∈ posTimes (m+1), Tendsto (fun L : ℝ => L ^ m • integratePos (P b) (L • u))
        (𝓝[>] 0) (𝓝 (p u b))

theorem Localizes.zero : Localizes D (h := h) (t := t) (r := r) (s := s) (m := m)
    (fun _ _ => 0) := by
  refine ⟨fun _ _ _ => integrable_zero _ _ _,_,Formula.zero,fun b u hu => ?_⟩
  simp only [integratePos,integral_zero,smul_zero]
  exact tendsto_const_nhds

theorem Localizes.congr (hp : Localizes D P) (he : ∀ b z u, u ∈ posTimes (m+1) →
    P b (z,u) = Q b (z,u)) : Localizes D Q := by
  obtain ⟨hi,p,hp,h⟩ := hp
  refine ⟨fun b u hu => (hi b u hu).congr (.of_forall fun z => he b z u hu),p,hp,fun b u hu =>
    (h b u hu).congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)⟩
  exact congrArg (fun w : ℂ => L ^ m • w) (integral_congr_ae (.of_forall fun z =>
    he b z (L • u) (fun i => mul_pos hL (hu i))))

theorem Localizes.mul (hp : Localizes D P) (c : ℂ) : Localizes D (fun b z => c * P b z) := by
  obtain ⟨hi,p,hp,h⟩ := hp
  refine ⟨fun b u hu => (hi b u hu).const_mul _,_,hp.mul (fun _ => c),fun b u hu => ?_⟩
  simpa only [integratePos,integral_const_mul,mul_smul_comm] using (h b u hu).const_mul c

theorem Localizes.sum {ι : Type} [Fintype ι]
    {F : ι → Probe n h t r s → Points D h t r s (m+1) → ℂ}
    (hp : ∀ i, Localizes D (F i)) : Localizes D (fun b z => ∑ i, F i b z) := by
  choose p hf h using fun i => (hp i).2
  refine ⟨fun b u hu => integrable_finsetSum _ fun i _ => (hp i).1 b u hu,_,
    Formula.sum hf,fun b u hu => ?_⟩
  refine (tendsto_finsetSum Finset.univ fun i _ => h i b u hu).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [integratePos,integral_finsetSum _ (fun i _ =>
    (hp i).1 b (L • u) (fun j => mul_pos hL (hu j))),Finset.smul_sum]

section
variable {D : Finset (Fin (n+1))} {f : Coefficient D h t r s}
  {G : Graph (n+1) (m+1)} {B : Graph (Dᶜ.card+1) (m+1)}
  (I : Finset (PosDir (n+1) h t)) (J : Finset (PosDir Dᶜ.card r s))
  (K U : Finset (Fin (m+1))) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)

theorem joint_localizes (hg : G.Connected) (hb : B.Connected)
    (hl : Balanced n Dᶜ.card m h t r s) (hk : K.card + U.card ≤ m)
    (hf : Derived D f) (hen : ∀ b, ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (f b)) :
    Localizes D (fun b => jointIntegrand G.lift B I J K U q w (f b)) := by
  let C := fun u => Classical.epsilon (G.IsResponse u)
  let E := fun u => Classical.epsilon (B.IsResponse u)
  refine ⟨?_,fun u b => jointSymbol G B I J K U q w (f b) u (C u) (E u),?_,?_⟩
  · intro b u hu
    obtain ⟨v,hv⟩ := hen b
    exact joint_fibre I J K U q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos) hv hu
  · unfold jointSymbol
    simp only [mul_comm _ (G.sMoment _ _ _),mul_comm _ (B.sMoment _ _ _)]
    apply Formula.sum
    intro A
    apply Formula.sum
    intro F
    exact (((jet_formula hf C E (slotWord A q) (slotWord F w)).mul
      (fun u => G.sMoment h (realPart A) u)).mul (fun u => B.sMoment r (realPart F) u)).mul _
  · intro b u hu
    obtain ⟨v,hv⟩ := hen b
    exact joint_limit I J K U q w hg hb hu hv hl hk
      (Classical.epsilon_spec (G.exists_response hg hu))
      (Classical.epsilon_spec (B.exists_response hb hu))
end

end HTProof.Graph.Defect
end
