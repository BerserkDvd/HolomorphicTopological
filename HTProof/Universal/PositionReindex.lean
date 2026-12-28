module

public import HTProof.Universal.AmplitudeSymmetry

/-!
# Reordering the arguments of a test form

Layer U, for U8(b) and D3. For a bijective first identification
the position chain rule has one term for each derivative. This
also handles repeated derivatives at a reindexed argument.
-/

@[expose] public section
noncomputable section

namespace HTProof

variable {k n H T : ℕ} (τ : Equiv.Perm (Fin k)) (ρ : Fin k → Fin n)
  {a : TestForm k H T} (ha : IsTestData a)

include ha in
theorem partialJet_reindex (l q : List (Fin k × Fin H)) :
    partialJet (ρ ∘ τ.symm) (q.map (Prod.map τ id)) (partialJet τ l a) =
      partialJet ρ (l ++ q) a := by
  induction q generalizing l with
  | nil =>
    rw [List.map_nil,partialJet_twice,List.append_nil]
    rw [show (ρ ∘ τ.symm) ∘ τ = ρ by funext i; simp]
  | cons i q ih =>
    have hf : Finset.univ.filter (fun j => τ j = τ i.1) = {i.1} := by
      ext j
      simp
    rw [List.map_cons,partialJet_chain ha,Prod.map_fst,hf,Finset.sum_singleton]
    simpa only [List.append_assoc,List.singleton_append,Prod.map_snd,id_eq] using
      ih (l ++ [i])

include ha in
theorem partialJet_permForm (q : List (Fin k × Fin H)) :
    partialJet (ρ ∘ τ.symm) (q.map (Prod.map τ id)) (permForm τ a) = partialJet ρ q a := by
  rw [permForm_eq_partialJet,partialJet_reindex τ ρ ha,List.nil_append]

include ha in
theorem partialJet_scale (c : ℂ) (q : List (Fin k × Fin H)) :
    partialJet ρ q (c • a) = c • partialJet ρ q a := by
  funext x
  rw [partialJet,Pi.smul_apply,partialJet,Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hf : BoundedDerivs (Form.coeff I a) := ⟨ha.1 I,ha.2.1 I⟩
  have he := positionWord_sum_mul (Finset.univ : Finset Unit) (fun _ => Form.coeff I a)
    (fun _ => c) (fun _ => hf) q (x ∘ ρ)
  simp only [Finset.univ_unique,Finset.sum_singleton] at he
  have h : Form.coeff I (c • a) = fun y => Form.coeff I a y * c := by
    funext y
    rw [Form.coeff,Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [h,he,mul_comm,mul_smul]

theorem Graph.WL_scale {m l : ℕ} (G : Graph n m) (a : TestForm n H T)
    (q : Fin l → Fin m × Fin H) (L : ℝ) (c : ℂ) :
    G.WL (c • a) q L = c * G.WL a q L := by
  rw [WL,WL,← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [coeff_boxIntegral,coeff_boxIntegral,← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  simp only [boxIntegrand,testForm,Pi.mul_apply,Pi.smul_apply,map_smul,smul_mul_assoc,
    smul_eq_mul]
  ring

end HTProof
end
