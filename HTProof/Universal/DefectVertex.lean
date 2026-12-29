module

public import HTProof.Universal.DefectPolynomial
public import HTProof.Universal.PositionChain

/-!
# The action of a momentum polynomial as an integral over one position

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A polynomial in the momenta of
the vertices acts on a test form (`action`): its variables are holomorphic derivatives in the
positions of the vertices, all vertices are then put at the same point of the defect, and the
coefficient of the tangential volume is integrated over the defect. For a monomial this is the
integral `oneIntegral` over the defect of a form in the position of a single vertex, namely the test
form after the derivatives and the identification of all vertices (`partialJet`, `action_one`).

The integral converges for every test form, since a test form has compact support in the position of
one vertex (`one_integrable`), and it is additive (`one_sum`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory
open scoped Classical
variable {n m k h t r s : ℕ}

/-- The inclusion of the defect into the bulk, as a linear map. -/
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

/-- The inclusion of the defect into the bulk is injective. -/
theorem pointInclusion_inj : Function.Injective (pointInclusion h t r s) := by
  intro x y he
  have hy : embedPoint r s x = embedPoint r s y := he
  apply Prod.ext
  · funext i
    simpa [embedPoint] using congrArg (fun a => a.1 (Fin.castAdd r i)) hy
  · funext i
    simpa [embedPoint] using congrArg (fun a => a.2 (Fin.castAdd s i)) hy

/-- The integral over the defect of a form `a` in the position of one vertex, that is, of the
coefficient of the tangential volume of `a` at the points of the defect. -/
def oneIntegral (h t r s : ℕ) (a : TestForm 1 (h+r) (t+s)) :=
  ∫ z : Space h t, scalarTrace 1 h t r s (a (fun _ => embedPoint r s z))

/-- The integral `oneIntegral` of a test form converges absolutely. -/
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

/-- The integral `oneIntegral` is additive for finite sums of test forms. -/
theorem one_sum {ι : Type} (S : Finset ι) (a : ι → TestForm 1 (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) :
    oneIntegral h t r s (∑ i ∈ S, a i) = ∑ i ∈ S, oneIntegral h t r s (a i) := by
  unfold oneIntegral
  rw [← integral_finsetSum S (fun i _ => one_integrable (h := h) (t := t) (ha i))]
  exact integral_congr_ae (.of_forall fun x => by simp only [Finset.sum_apply,map_sum])

/-- The coefficient of the tangential volume of a form in the positions of all vertices does not
change if the vertices are identified first. -/
theorem scalar_partial (a : Grassmann (PosDir n (h+r) (t+s))) :
    scalarTrace 1 h t r s (partialPull (fun _ => 0) a) = scalarTrace n h t r s a := by
  simp only [scalarTrace,tangentPull,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.comp_apply,partialPull_comp]
  rfl

/-- The derivatives commute with taking the coefficient of the tangential volume. -/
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

/-- **The action of the monomial** given by the word `q` on a test form is the integral over the
defect of the form which results from the derivatives `q` and the identification of all vertices. -/
theorem action_one (a : Probe n h t r s) (q : List (Fin n × Fin (h+r))) :
    action a (variablesOf q) = oneIntegral h t r s (partialJet (fun _ => 0) q a.a) := by
  rw [action_word,oneIntegral]
  exact integral_congr_ae (.of_forall fun z => scalar_word a q _)

end HTProof.Graph.Defect
end
