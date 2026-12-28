module

public import HTProof.Fields.JetEvaluation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compactly supported probes of conserved momenta

Layer F, F3. Use two nested cutoffs. If the distinguished
component can be nonzero, all other components are pure
exponentials near the diagonal. Outside the smaller support
the entire product vanishes in a neighborhood.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Filter Topology Complex MeasureTheory
open scoped Classical

variable {k H T : ℕ}

def smallBump (H T : ℕ) : ContDiffBump (0 : Space H T) := ⟨1,2,by norm_num,by norm_num⟩
def largeBump (H T : ℕ) : ContDiffBump (0 : Space H T) := ⟨3,4,by norm_num,by norm_num⟩

variable (v : Fin k) (p : Fin k × Fin H → ℂ)

def testMode (T : ℕ) (i : Fin k) (x : Space H T) : ℂ :=
  ((if i = v then smallBump H T else largeBump H T) x : ℝ) *
    exp (∑ j, p (i,j) * x.1 j)

theorem mode_smooth (i : Fin k) : ContDiff ℝ (⊤ : ℕ∞) (testMode v p T i) := by
  unfold testMode
  exact (Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)).mul (by fun_prop)

theorem mode_compact (i : Fin k) : HasCompactSupport (testMode v p T i) :=
  (HasCompactSupport.comp_left
    (if i = v then smallBump H T else largeBump H T).hasCompactSupport
    Complex.ofReal_zero).mul_right

variable (ω : Grassmann (PosDir k H T))

/-- The support of a mode of a probe is in the ball of radius 4. -/
theorem mode_norm_le (i : Fin k) {x : Space H T}
    (hx : x ∈ tsupport (testMode v p T i)) : ‖x‖ ≤ 4 := by
  let f := if i = v then smallBump H T else largeBump H T
  have h1 : x ∈ tsupport f := closure_mono (Function.support_comp_subset Complex.ofReal_zero f)
    (tsupport_mul_subset_left hx)
  rw [f.tsupport_eq, mem_closedBall_zero_iff] at h1
  refine h1.trans ?_
  unfold f
  split <;> norm_num [smallBump, largeBump]

theorem mode_regular : IsTestData (separatedForm (testMode v p T) ω) :=
  separated_test _ _ (Fin.pos v) (mode_smooth v p) (mode_compact v p)

private theorem mode_translate {i : Fin k} (hi : i ≠ v) (j : Fin H) (c : ℂ)
    (x : Space H T) (hx : dist x 0 < 3) :
    ∀ᶠ t : ℝ in 𝓝 0, testMode v p T i (x + t • (Pi.single j c,0)) =
      exp (t • (p (i,j)*c)) * testMode v p T i x := by
  have he : (largeBump H T) =ᶠ[𝓝 x] 1 :=
    (largeBump H T).eventuallyEq_one_of_mem_ball hx
  have h : Tendsto (fun t : ℝ => x + t • (Pi.single j c,0)) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • (Pi.single j c,0)) by fun_prop).tendsto 0
  filter_upwards [h.eventually he] with t ht
  simp only [testMode,ite_eq_right hi,ht,he.eq_of_nhds,Pi.one_apply,Complex.ofReal_one,one_mul,
    Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,mul_add,Finset.sum_add_distrib,
    ← Complex.exp_add]
  rw [add_comm (t • _)]
  congr 2
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,mul_smul_comm]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb,smul_zero,mul_zero]
  · simp

private theorem mode_line {i : Fin k} (hi : i ≠ v) (j : Fin H) (c : ℂ)
    (I) (x : Fin k → Space H T) (hx : dist (x i) 0 < 3) :
    let f := Form.coeff I (separatedForm (testMode v p T) ω)
    fderiv ℝ f x (Pi.single i (Pi.single j c,0)) = p (i,j) * c * f x := by
  intro f
  let u : Fin k → Space H T := Pi.single i (Pi.single j c,0)
  have he : (fun t : ℝ => f (x + t • u)) =ᶠ[𝓝 0]
      (fun t => exp (t • (p (i,j)*c)) * f x) := by
    filter_upwards [mode_translate v p hi j c (x i) hx] with t ht
    have hh (y : Fin k → Space H T) : f y =
        (∏ a, testMode v p T a (y a)) * Grassmann.coeff I ω := by
      simp [f,Form.coeff,separatedForm]
    have hu (a) (ha : a ∈ Finset.univ.erase i) : (x + t • u) a = x a := by
      simp [u,(Finset.mem_erase.mp ha).1]
    rw [hh,hh,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      show (x + t • u) i = x i + t • (Pi.single j c,0) by simp [u],ht]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [Finset.prod_congr rfl (fun a ha => congrArg (testMode v p T a) (hu a ha))]
    ring
  have hx' : DifferentiableAt ℝ f (x + (0 : ℝ) • u) :=
    (mode_regular v p ω).1 I |>.differentiable (by simp) _
  have hd := hx'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)
  have hb := (((hasDerivAt_id' (0 : ℝ)).smul_const (p (i,j)*c)).cexp.mul_const (f x))
  have hc := hd.unique (hb.congr_of_eventuallyEq he)
  simpa using hc

theorem mode_eigen : EigenNearDiagonal (separatedForm (testMode v p T) ω) v p := by
  intro i hi j K z
  by_cases hz : dist z 0 < 3
  · have hn : ∀ᶠ x : Fin k → Space H T in 𝓝 (fun _ => z), dist (x i) 0 < 3 := by
      have h : IsOpen {x : Fin k → Space H T | dist (x i) 0 < 3} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      exact h.mem_nhds (x := fun _ => z) hz
    filter_upwards [hn] with x hx
    have hr (c) := mode_line v p ω hi j c K x hx
    dsimp only at hr
    rw [wirt,hr,hr]
    change _ = Grassmann.coeff K (p (i,j) • separatedForm (testMode v p T) ω x)
    rw [map_smul,smul_eq_mul]
    simp only [Form.coeff]
    linear_combination -(p (i,j) * Grassmann.coeff K (separatedForm (testMode v p T) ω x) / 2) *
      Complex.I_sq
  · let f := Form.coeff K (separatedForm (testMode v p T) ω)
    have hn : f =ᶠ[𝓝 (fun _ => z)] fun _ => 0 := by
      have hh : ∀ᶠ x : Fin k → Space H T in 𝓝 (fun _ => z), 2 < dist (x v) 0 := by
        have h : IsOpen {x : Fin k → Space H T | 2 < dist (x v) 0} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        exact h.mem_nhds (x := fun _ => z) (show 2 < dist z 0 by linarith)
      filter_upwards [hh] with x hx
      have h0 : testMode v p T v (x v) = 0 := by
        simp [testMode,(smallBump H T).zero_of_le_dist (x := x v) hx.le]
      have hh' : ∏ i, testMode v p T i (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) h0
      simp [f,Form.coeff,separatedForm,hh']
    filter_upwards [eventually_eventually_nhds.mpr hn] with x hx
    change f =ᶠ[𝓝 x] (fun _ => 0) at hx
    change wirt i j f x = Grassmann.coeff K (p (i,j) • separatedForm (testMode v p T) ω x)
    rw [map_smul]
    change _ = p (i,j) • f x
    simp [wirt,hx.eq_of_nhds,hx.fderiv_eq]

theorem mode_diagonal (hp : Conserved p) (z : Space H T) :
    (∏ i, testMode v p T i z) = (smallBump H T z : ℂ) := by
  have he : ∑ i, ∑ j, p (i,j) * z.1 j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := hp j
    simp only [total,map_sum,MvPolynomial.eval_X] at hj
    rw [← Finset.sum_mul,hj,zero_mul]
  simp only [testMode,Finset.prod_mul_distrib,← Complex.exp_sum,he,Complex.exp_zero,mul_one]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),ite_eq_left rfl]
  by_cases hz : dist z 0 < 3
  · have h1 : (largeBump H T) z = 1 := (largeBump H T).one_of_mem_closedBall hz.le
    rw [Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_erase.mp hi).1,h1]),mul_one]
  · have h0 : (smallBump H T) z = 0 :=
      (smallBump H T).zero_of_le_dist (show 2 ≤ dist z 0 by linarith)
    rw [h0,Complex.ofReal_zero,zero_mul]

end HTProof.Pairing
end
