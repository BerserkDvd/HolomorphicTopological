module

public import HTProof.Universal.AmplitudeSum
public import HTProof.Universal.HeatDecay

/-!
# Rules for the amplitudes of a graph

Layer U, for statement U8 of `SPEC.md`, section 3. The amplitude of a graph at the scale `L` is the
integral `Graph.WL` over the times in `(0, L]`. The function `Graph.heatTop` of the times is its
integrand.

* `Graph.Decay.WL_finsetSum`: the amplitude of a sum of test forms which decay along auxiliary edges
  (`Graph.Decay`) is the sum of the amplitudes.
* `Graph.heat_sum_limit`: if the integrand is a sum of integrable functions, the amplitude is the
  sum of the integrals, and it is the limit of the amplitudes with the lower cutoff `ε → 0`.
* `Graph.dOn_weightTest`: the Leibniz rule for the product of a test form and a function.
* `Graph.WL_single`: the amplitude of the graph with one vertex is the integral of the test form.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s a H T k : ℕ} (G : Graph s a)

open BoxTrace

variable {A : TestForm s H T} (p : Fin k → Fin a × Fin H)

/-- If the integrand is integrable over the times in `(0, L]`, the amplitude with the lower cutoff
`ε` converges to the amplitude for `ε → 0`. -/
theorem cutoff_of_integrable {L : ℝ}
    (hi : IntegrableOn (G.heatTop A p) (cube _ L)) :
    Tendsto (fun ε => G.WD A p ε L) (𝓝[>] 0) (𝓝 (G.WL A p L)) := by
  cases a with
  | zero =>
    have he (ε : ℝ) : timeBox 0 ε L = cube (Fin 0) L := by
      ext t
      simp [timeBox,cube,region,Set.mem_Icc]
    simp only [WD,he]
    exact tendsto_const_nhds
  | succ m => exact tendsto_setIntegral_Icc_const hi

variable {I : Type} [Fintype I]

/-- The integral over the positions is additive in the test form, if the integrands are
integrable. -/
theorem heatTop_sum {U : I → TestForm s H T} {t : Fin a → ℝ}
    (hi : ∀ i, Integrable (G.heatPosition (U i) p t)) :
    G.heatTop (∑ i, U i) p t = ∑ i, G.heatTop (U i) p t := by
  simp only [heatTop_eq]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [heatPosition,Finset.sum_apply,map_sum,Finset.mul_sum]

/-- Let the integrands for the `U i` be integrable over the times in `(0, L]`. If the integrand for
`D` is their sum at all positive times, the amplitude for `D` is the sum of the amplitudes, and it
is the limit of the amplitudes with the lower cutoff `ε → 0`. -/
theorem heat_sum_limit {D : TestForm s H T} {U : I → TestForm s H T} {L : ℝ}
    (hi : ∀ i, IntegrableOn (G.heatTop (U i) p) (cube _ L))
    (he : ∀ t, (∀ e, 0 < t e) → G.heatTop D p t = ∑ i, G.heatTop (U i) p t) :
    G.WL D p L = ∑ i, G.WL (U i) p L ∧
      Tendsto (fun ε => G.WD D p ε L) (𝓝[>] 0) (𝓝 (G.WL D p L)) := by
  have hs : MeasurableSet (cube (Fin a) L) := measurableSet_region _ _
  have heq : Set.EqOn (G.heatTop D p) (fun t => ∑ i, G.heatTop (U i) p t) (cube _ L) :=
    fun t ht => he t (fun e => (ht e trivial).1)
  refine ⟨(setIntegral_congr_fun hs heq).trans (integral_finsetSum _ fun i _ => hi i),
    G.cutoff_of_integrable p ?_⟩
  exact (IntegrableOn.congr_fun (integrable_finsetSum _ fun i _ => hi i) heq.symm hs)

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s H T : ℕ}

open BoxTrace

variable {A : TestForm s H T}

/-- The coefficients of the form are smooth with bounded derivatives. There is no condition on the
support. -/
def SmoothCoeffs (A : TestForm s H T) : Prop := ∀ I, BoundedDerivs (Form.coeff I A)

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology Grassmann BoxTrace
open scoped Classical

set_option maxHeartbeats 1000000

variable {s H T : ℕ} {A : TestForm s H T}

/-- The product of the differential `d` of a position and test data is again test data. -/
theorem test_leftTheta (hA : IsTestData A) (d : PosDir s H T) :
    IsTestData (fun x => θ d * A x) := by
  have he (I : Finset (PosDir s H T)) : Form.coeff I (fun x => θ d * A x) =
      fun x => ∑ J, coeff I (θ d * monomial J) * Form.coeff J A x := by
    funext x
    change coeff I (θ d * A x) = _
    conv_lhs => rw [← monomial.sum_repr (A x)]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,Form.coeff]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hb (I) : BoundedDerivs (Form.coeff I (fun x => θ d * A x)) := by
    rw [he]
    exact BoundedDerivs.sum _ _ fun J _ => (show BoundedDerivs (Form.coeff J A) from
      ⟨hA.1 J,hA.2.1 J⟩).const_mul _
  obtain ⟨v,S,hS,hs⟩ := hA.2.2
  exact ⟨fun I => (hb I).1,fun I => (hb I).2,v,S,hS,fun x hx => by change θ d * A x = 0; rw [hs x hx,mul_zero]⟩

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology Grassmann BoxTrace SmoothFamily Set
open scoped Classical

set_option maxHeartbeats 1000000

section Differentiation

variable {n H T : ℕ} {a : TestForm n H T} {g : (Fin n → Space H T) → ℂ}

/-- **The Leibniz rule** for the product of the test form `a` and the function `g`: the derivatives
of `g` come with the differentials of the positions, written on the left. -/
theorem dOn_weightTest (ha : SmoothCoeffs a) (hg : BoundedDerivs g)
    (s : Finset (PosDir n H T)) :
    Form.dOn (posFrame n H T) s (weightTest a g) =
      weightTest (Form.dOn (posFrame n H T) s a) g +
        ∑ d ∈ s, weightTest (fun x => θ d * a x) ((posFrame n H T).deriv d g) := by
  let F := posFrame n H T
  have hmap (d : PosDir n H T) (x : Fin n → Space H T) :
      Form.mapCoeff (F.deriv d) (weightTest a g) x =
        F.deriv d g x • a x + g x • Form.mapCoeff (F.deriv d) a x := by
    have he (I : Finset (PosDir n H T)) : Form.coeff I (weightTest a g) =
        fun x => g x * Form.coeff I a x := by
      funext x
      simp [Form.coeff,weightTest,smul_eq_mul]
    simp only [Form.mapCoeff,Form.ofCoeff,he]
    simp_rw [Frame.deriv_mul F d (hg.1.differentiable (by simp) x)
      ((ha _).1.differentiable (by simp) x),add_smul,← smul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [show (∑ I, Form.coeff I a x • monomial I) = a x from monomial.sum_repr _]
  funext x
  simp only [Form.dOn,Pi.add_apply,Finset.sum_apply,weightTest]
  dsimp only [F] at hmap
  simp_rw [hmap,mul_add,mul_smul_comm,Finset.sum_add_distrib,← Finset.smul_sum]
  exact add_comm _ _

end Differentiation

section Limit

variable {n m H T k : ℕ} {G : Graph n m} {a : TestForm n H T} (p : Fin k → Fin m × Fin H)
  (ha : G.Decay a) {g : (Fin n → Space H T) → ℂ} (hg : Enveloped (fun _ => 1) g) (hd : 0 < H+T)
  {L : ℝ} (hL : 0 < L)
include hd hL in
/-- The amplitude is additive for families of test forms which decay along auxiliary edges. -/
theorem Decay.WL_sum_tests {I : Type} [Fintype I] (U : I → TestForm n H T)
    (hU : ∀ i, G.Decay (U i)) :
    G.WL (∑ i, U i) p L = ∑ i, G.WL (U i) p L :=
  (G.heat_sum_limit p (fun i => (hU i).times p hd hL)
    (fun _ ht => G.heatTop_sum p (fun i => (hU i).position p ht))).1

end Limit

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology Grassmann BoxTrace SmoothFamily
open scoped Classical

set_option maxHeartbeats 1000000

variable {n m : ℕ}

/-- Two graphs are equal if their edges have the same ends. -/
theorem eq_of_endpoints {D F : Graph n m} (hs : ∀ i, D.src i = F.src i)
    (ht : ∀ i, D.tgt i = F.tgt i) : D = F := by
  cases D
  cases F
  congr 1
  · exact funext hs
  · exact funext ht

end HTProof.Graph

namespace HTProof

open Filter Topology Grassmann MeasureTheory
open scoped Classical

variable {H T : ℕ}

namespace Graph

variable {n m r : ℕ} (G : Graph n m)

/-- The amplitude of the test form zero is zero. -/
theorem WL_zero_test (q : Fin r → Fin m × Fin H) (L : ℝ) :
    G.WL (0 : TestForm n H T) q L = 0 := by
  unfold WL
  simp only [coeff_boxIntegral,boxIntegrand,testForm,Pi.zero_apply,Pi.mul_apply,map_zero,zero_mul,
    smul_zero,integral_zero]

end Graph

end HTProof

namespace HTProof

open MvPolynomial MeasureTheory BoxTrace Filter Topology Grassmann
open scoped Classical

set_option maxHeartbeats 400000

namespace Graph

variable {n m H T k : ℕ}

/-- A multiple of a test form which decays along auxiliary edges has the same property. -/
theorem Decay.smul {D : Graph n m} {a : TestForm n H T} (ha : D.Decay a) (c : ℂ) :
    D.Decay (c • a) := by
  obtain ⟨N,A,τ,hA,hτ,h⟩ := ha
  refine ⟨N,A,τ,hA,hτ,fun I => ?_⟩
  have he : Form.coeff I (c • a) = fun x => c * Form.coeff I a x := by
    funext x
    simp only [Form.coeff,Pi.smul_apply,map_smul,smul_eq_mul]
  rw [he]
  exact (h I).const_mul c

variable (D : Graph n m)

/-- **The amplitude of a finite sum of test forms is the sum of the amplitudes**, if the test forms
decay along auxiliary edges. -/
theorem Decay.WL_finsetSum {ι : Type} (s : Finset ι) (a : ι → TestForm n H T)
    (ha : ∀ i ∈ s, D.Decay (a i)) (q : Fin k → Fin m × Fin H)
    (hd : 0 < H+T) {L : ℝ} (hL : 0 < L) :
    D.WL (∑ i ∈ s, a i) q L = ∑ i ∈ s, D.WL (a i) q L := by
  have h := Decay.WL_sum_tests q hd hL (U := fun i : s => a i.val)
    (fun i => ha i i.prop)
  rw [Finset.sum_coe_sort s a,Finset.sum_coe_sort s (fun i => D.WL (a i) q L)] at h
  exact h

end Graph

end HTProof

namespace HTProof.Graph

open MeasureTheory MvPolynomial
open scoped Classical

set_option maxHeartbeats 800000

variable {k H T : ℕ}

/-- **The amplitude of the graph with one vertex and no edges** is the integral of the test form. -/
theorem WL_single (G : Graph 1 0) (a : TestForm 1 H T)
    (q : Fin k → Fin 0 × Fin H) (L : ℝ) : G.WL a q L = vertexIntegral a := by
  have hG : G = pointGraph := eq_of_endpoints (fun i => i.elim0) (fun i => i.elim0)
  subst G
  have hk : k = 0 := Nat.eq_zero_of_not_pos fun h => (q ⟨0,h⟩).1.elim0
  subst k
  rw [vertexIntegral_eq,WL]
  have hu : (Finset.univ : Finset (Fin 0)) = ∅ := by simp
  have hq : q = Fin.elim0 := Subsingleton.elim _ _
  have he (t : Fin 0 → ℝ) : pointGraph.wD a q t = pointGraph.wD a (k := 0) Fin.elim0 0 := by
    rw [hq,show t = 0 from Subsingleton.elim _ _]
  simp_rw [hu,he]
  rw [setIntegral_const,Measure.real,volume_pi_pi]
  simp

end HTProof.Graph

end
