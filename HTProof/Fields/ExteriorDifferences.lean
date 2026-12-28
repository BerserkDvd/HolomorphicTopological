module

public import HTProof.Fields.InsertionAction

/-!
# Splitting the original jet variables at a collision

Layer F, for F1 and D3. Pack both ends of every pair for
the inner contraction and retain the difference of the two
derivatives for each exterior pair. This agrees with first
forming the signed differences on the original graph.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph

variable {n m k H T : ℕ}

theorem onBlock_smul {N M : ℕ} {ι : Type} [Fintype ι] (F : Graph N M) (T : ℕ)
    (u : Fin N ↪ Fin n) (r : ι → Fin n) (c : ℂ) (P : Jets (Letter M ι) H) :
    onBlock F T u r (c • P) = c • onBlock F T u r P := by
  cases N with
  | zero => simp [onBlock]
  | succ N =>
    cases M with
    | zero => simp [onBlock,applyI]
    | succ M =>
      by_cases h : F.Connected ∧ F.Laman H T
      · rw [onBlock,applyI_eq F h.1 h.2, onBlock,applyI_eq F h.1 h.2,map_smul]
      · simp [onBlock,applyI,h]

variable (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1))) (ρ : Fin k → Fin (n+1))

theorem outerJets_add (T : ℕ) (P Q : Jets (Stages G C (Fin k)) H) :
    outerJets G C ρ T (P + Q) = outerJets G C ρ T P + outerJets G C ρ T Q := by
  rw [outerJets,onBlock_add,map_add]
  rfl

theorem outerJets_smul (T : ℕ) (c : ℂ) (P : Jets (Stages G C (Fin k)) H) :
    outerJets G C ρ T (c • P) = c • outerJets G C ρ T P := by
  rw [outerJets,onBlock_smul,map_smul]
  rfl

theorem outerJets_target (T : ℕ) (j : Fin (m+1) × Fin H) (P : Jets (Stages G C (Fin k)) H) :
    outerJets G C ρ T (X (toTarget G C j) * P) =
      outerJets G C ρ T (-X (toEdge G C j) * P) := by
  unfold outerJets toTarget toEdge
  cases G.splitLetter C j with
  | inl i => rw [Sum.elim_inl,Sum.elim_inl,onBlock_target]
  | inr i =>
    let f : Letter (G.edgeSet C)ᶜ.card (Fin k) × Fin H → Stages G C (Fin k) × Fin H :=
      fun y => (.inr (.inr y.1),y.2)
    have he (y) : X (f y) = rename f (R := ℂ) (X y) := (rename_X f y).symm
    rw [Sum.elim_inr,Sum.elim_inr,he (.inr (.inl i.1),i.2),he (.inl i.1,i.2),
      ← map_neg,onBlock_free,onBlock_free,map_mul,map_mul,map_neg]
    simp only [differences,aeval_X,Sum.elim_inr,Sum.elim_inl]

theorem outerJets_stage (T : ℕ) (P : Jets (Letter (m+1) (Fin k)) H) :
    outerJets G C ρ T (rename (stageEquiv G C _ _) P) =
      outerJets G C ρ T (splitJets G C _ _ (differences _ _ _ P)) := by
  refine compare_variables (outerJets G C ρ T) (outerJets_add G C ρ T) (rename (stageLabels G C))
    ((splitJets G C (Fin k) H).comp (differences _ _ _)) ?_ P
  rintro ⟨e|e|i,a⟩ Q <;>
    simp only [rename_X,stageLabels,Sum.elim_inl,Sum.elim_inr,AlgHom.comp_apply,
      differences,aeval_X,splitJets,map_neg]
  exact outerJets_target G C ρ T (e,a) Q

end HTProof.Pairing
end
