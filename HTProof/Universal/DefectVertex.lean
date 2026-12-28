module

public import HTProof.Universal.DefectPolynomial
public import HTProof.Universal.PositionChain

/-!
# Evaluating the mixed polynomial on a single vertex

Section 7, U8(d). Pull all letters back to one bulk point and take
the tangential volume there. Integration uses ordinary volume on the
defect. Only one compact slot in the original probe is needed.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory
open scoped Classical
variable {n m k h t r s : ℕ}

def pointInclusion (h t r s : ℕ) : Space h t →ₗ[ℝ] Space (h+r) (t+s) where
  toFun := embedPoint r s
  map_add' := by
    intro x y
    apply Prod.ext <;> ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [embedPoint]
  map_smul' := by
    intro c x
    apply Prod.ext <;> ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [embedPoint]

theorem pointInclusion_inj : Function.Injective (pointInclusion h t r s) := by
  intro x y he
  have hy : embedPoint r s x = embedPoint r s y := he
  apply Prod.ext
  · funext i
    simpa [embedPoint] using congrArg (fun a => a.1 (Fin.castAdd r i)) hy
  · funext i
    simpa [embedPoint] using congrArg (fun a => a.2 (Fin.castAdd s i)) hy

def oneIntegral (h t r s : ℕ) (a : TestForm 1 (h+r) (t+s)) :=
  ∫ z : Space h t, scalarTrace 1 h t r s (a (fun _ => embedPoint r s z))

theorem one_integrable {a : TestForm 1 (h+r) (t+s)} (ha : IsTestData a) :
    Integrable (fun z : Space h t => scalarTrace 1 h t r s (a (fun _ => embedPoint r s z))) := by
  let b : Probe 1 h t r s := ⟨a,ha⟩
  let g : Space (h+r) (t+s) → ℂ := fun x => b.scalar (fun _ => x)
  have hg : Continuous g := b.bounded.1.continuous.comp (continuous_pi fun _ => continuous_id)
  obtain ⟨v,K,hK,hv⟩ := ha.2.2
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK (by
    intro x hx
    by_contra hn
    exact hx (show scalarTrace 1 h t r s (a (fun _ => x)) = 0 by
      rw [hv _ hn,map_zero]))
  exact (hg.comp (pointInclusion h t r s).continuous_of_finiteDimensional).integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective
      (f := pointInclusion h t r s) (LinearMap.ker_eq_bot.mpr pointInclusion_inj)))

theorem one_sum {ι : Type} (S : Finset ι) (a : ι → TestForm 1 (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) :
    oneIntegral h t r s (∑ i ∈ S, a i) = ∑ i ∈ S, oneIntegral h t r s (a i) := by
  unfold oneIntegral
  rw [← integral_finsetSum S (fun i _ => one_integrable (h := h) (t := t) (ha i))]
  exact integral_congr_ae (.of_forall fun x => by simp only [Finset.sum_apply,map_sum])

theorem scalar_partial (a : Grassmann (PosDir n (h+r) (t+s))) :
    scalarTrace 1 h t r s (partialPull (fun _ => 0) a) = scalarTrace n h t r s a := by
  simp only [scalarTrace,tangentPull,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.comp_apply,partialPull_comp]
  rfl

theorem scalar_word (a : Probe n h t r s) (q : List (Fin n × Fin (h+r)))
    (x : Space (h+r) (t+s)) :
    positionWord q a.scalar (fun _ => x) =
      scalarTrace 1 h t r s (partialJet (fun _ => 0) q a.a (fun _ => x)) := by
  let c := fun I => scalarTrace n h t r s (monomial I)
  have he : a.scalar = fun y => ∑ I, Form.coeff I a.a y * c I := by
    funext y
    unfold Probe.scalar
    rw [Form.eq_sum_coeff a.a y]
    simp only [map_sum,map_smul,smul_eq_mul,c]
  rw [he,positionWord_sum_mul Finset.univ (fun I => Form.coeff I a.a) c
    (fun I => ⟨a.test.1 I,a.test.2.1 I⟩)]
  simp only [partialJet,map_sum,map_smul,scalar_partial,smul_eq_mul,c,Function.comp_def]

theorem action_one (a : Probe n h t r s) (q : List (Fin n × Fin (h+r))) :
    action a (variablesOf q) = oneIntegral h t r s (partialJet (fun _ => 0) q a.a) := by
  rw [action_word,oneIntegral]
  exact integral_congr_ae (.of_forall fun z => scalar_word a q _)

end HTProof.Graph.Defect
end
