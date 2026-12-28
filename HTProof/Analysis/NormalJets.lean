module

public import HTProof.Analysis.SecondDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Data.Finsupp.Multiset

/-!
# Prescribing holomorphic jets along a split subspace

For F3 in section 7. A divided monomial with a cutoff realizes one
specified normal derivative and kills every other one along the zero section.
-/

@[expose] public section
noncomputable section
namespace HTProof.Normal

open Complex Filter Topology

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] {r : ℕ}

abbrev Ambient (E : Type) (r : ℕ) (N : Type) := E × (Fin r → ℂ) × N

def dir (a : Fin r) (c : ℂ) : Ambient E r N := (0,Pi.single a c,0)

def frame : Frame (Ambient E r N) (Fin r) where
  re a := (2 : ℝ)⁻¹ • dir a 1
  im a := (2 : ℝ)⁻¹ • dir a (-I)

variable {f g : Ambient E r N → ℂ}

def derive (l : List (Fin r)) (f : Ambient E r N → ℂ) :=
  l.foldl (fun u a => frame.deriv a u) f

theorem smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin r)) :
    ContDiff ℝ (⊤ : ℕ∞) (derive l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    apply ih
    have h := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

theorem compact (hf : HasCompactSupport f) (l : List (Fin r)) :
    HasCompactSupport (derive l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    apply ih
    exact (hf.fderiv_apply ℝ _).add ((hf.fderiv_apply ℝ _).mul_left (f := fun _ => I))

theorem congr {x : Ambient E r N} (h : f =ᶠ[𝓝 x] g) (l : List (Fin r)) :
    derive l f =ᶠ[𝓝 x] derive l g := by
  induction l generalizing f g with
  | nil => exact h
  | cons a l ih =>
    apply ih
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [Frame.deriv,hy]

theorem perm (hf : ContDiff ℝ (⊤ : ℕ∞) f) {l l' : List (Fin r)} (h : l.Perm l') :
    derive l f = derive l' f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (smooth hf [a])
  | swap a b l =>
    have h : frame.deriv a (frame.deriv b f) = frame.deriv b (frame.deriv a f) := by
      funext x
      exact Frame.deriv_deriv_comm _ _ _ _ ((hf.of_le (by simp)).contDiffAt)
    simp only [derive,List.foldl_cons,h]
  | trans _ _ ih ih' => exact (ih hf).trans (ih' hf)

def indices (p : Fin r → ℕ) : List (Fin r) :=
  (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm p)).toList

theorem counts (p : Fin r → ℕ) : (fun a => (indices p).count a) = p := by
  funext a
  rw [indices,← Multiset.coe_count,Multiset.coe_toList,Finsupp.count_toMultiset]
  rfl

def trace (p : Fin r → ℕ) (f : Ambient E r N → ℂ) (x : E) :=
  derive (indices p) f (x,0)

theorem trace_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Fin r → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (trace p f) :=
  (smooth hf _).comp (contDiff_id.prodMk contDiff_const)

theorem trace_compact (hf : HasCompactSupport f) (p : Fin r → ℕ) :
    HasCompactSupport (trace p f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((compact hf (indices p)).image (continuous_fst)) ?_
  exact fun x hx => ⟨(x,0),subset_tsupport _ hx,rfl⟩

theorem derive_zero (l : List (Fin r)) : derive l (0 : Ambient E r N → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hz : frame.deriv a (0 : Ambient E r N → ℂ) = 0 := by
      funext x
      exact Frame.deriv_const _ _ 0 _
    simp only [derive,List.foldl_cons,hz] at *
    exact ih

theorem trace_zero (p : Fin r → ℕ) : trace p (0 : Ambient E r N → ℂ) = 0 := by
  funext x
  rw [trace,derive_zero]
  rfl

def term (p : Fin r → ℕ) (u : E → ℂ) (x : Ambient E r N) :=
  u x.1 * ∏ b, x.2.1 b ^ p b / (p b).factorial

theorem term_smooth (p : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (term (N := N) p u) := by
  unfold term
  fun_prop

private theorem line (p : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : Fin r) (c : ℂ) (x : Ambient E r N) :
    fderiv ℝ (term p u) x (dir a c) =
      if p a = 0 then 0 else c * term (p - Pi.single a 1) u x := by
  let v := dir (E := E) (N := N) a c
  let A := ∏ b ∈ Finset.univ.erase a, x.2.1 b ^ p b / (p b).factorial
  have he (t : ℝ) : term p u (x + t • v) =
      u x.1 * ((x.2.1 a + t • c) ^ p a / (p a).factorial * A) := by
    rw [term,← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have h : ∀ b ∈ Finset.univ.erase a, (x + t • v).2.1 b = x.2.1 b := by
      intro b hb
      simp [v,dir,(Finset.mem_erase.mp hb).1]
    rw [Finset.prod_congr rfl (fun b hb => by rw [h b hb] : ∀ b ∈ Finset.univ.erase a,
      (x + t • v).2.1 b ^ p b / (p b).factorial = x.2.1 b ^ p b / (p b).factorial)]
    simp [v,dir,A]
  have hd := (((((hasDerivAt_id' (0 : ℝ)).smul_const c).const_add (x.2.1 a)).pow (p a)
    ).div_const ((p a).factorial : ℂ) |>.mul_const A).const_mul (u x.1)
  have hx := ((term_smooth p hu).differentiable (by simp) (x + (0 : ℝ) • v)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hh := hx.unique (hd.congr_of_eventuallyEq (Eventually.of_forall he))
  simp only [zero_smul,one_smul,add_zero] at hh
  rw [show dir (E := E) (N := N) a c = v from rfl,hh]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [term,← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have hA : (∏ b ∈ Finset.univ.erase a, x.2.1 b ^ (p - Pi.single a 1 : Fin r → ℕ) b /
        ((p - Pi.single a 1 : Fin r → ℕ) b).factorial) = A := by
      refine Finset.prod_congr rfl fun b hb => ?_
      simp [(Finset.mem_erase.mp hb).1]
    rw [hA,Pi.sub_apply,Pi.single_eq_same]
    have hfac : ((p a).factorial : ℂ) = p a * (((p a - 1).factorial : ℕ) : ℂ) := by
      cases hp : p a with
      | zero => contradiction
      | succ n => simp [Nat.factorial_succ]
    have hn : (p a : ℂ) ≠ 0 := by exact_mod_cast h
    rw [hfac]
    field_simp

private theorem lower (p : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : Fin r) :
    frame.deriv a (term (N := N) p u) =
      if p a = 0 then 0 else term (p - Pi.single a 1) u := by
  funext x
  simp only [Frame.deriv,frame,map_smul,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_ofNat,line p hu]
  split <;> simp
  linear_combination -(term (p - Pi.single a 1) u x / 2) * I_sq

private theorem at_zero (p : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : E) (l : List (Fin r)) :
    derive l (term (N := N) p u) (x,0) =
      if p = (fun a => l.count a) then u x else 0 := by
  induction l generalizing p with
  | nil =>
    simp only [derive,List.foldl_nil,term]
    by_cases h : p = (fun a => ([] : List (Fin r)).count a)
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨b,hb⟩ := Function.ne_iff.mp h
      simp only [List.count_nil] at hb
      rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb]),mul_zero]
  | cons a l ih =>
    change derive l (frame.deriv a (term (N := N) p u)) (x,0) = _
    rw [lower p hu]
    by_cases h : p a = 0
    · have ne : p ≠ (fun b => (a::l).count b) := by
        intro he
        simpa [h] using congrFun he a
      rw [ite_eq_left h,derive_zero,ite_eq_right ne]
      rfl
    · have he : (p - Pi.single a 1 : Fin r → ℕ) = (fun b => l.count b) ↔
          p = (fun b => (a::l).count b) := by
        rw [funext_iff,funext_iff]
        refine forall_congr' fun b => ?_
        by_cases hb : b = a
        · subst b
          simp only [Pi.sub_apply,Pi.single_eq_same,List.count_cons_self]
          omega
        · simp [hb,Ne.symm hb]
      simp only [ite_eq_right h,ih,he]

variable [FiniteDimensional ℝ N]

def bump (r : ℕ) (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] :
    ContDiffBump (0 : (Fin r → ℂ) × N) := ⟨1,2,by norm_num,by norm_num⟩

def extend (p : Fin r → ℕ) (u : E → ℂ) (x : Ambient E r N) :=
  ((bump r N x.2 : ℝ) : ℂ) * term p u x

theorem extend_smooth (p : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (extend (N := N) p u) :=
  (Complex.ofRealCLM.contDiff.comp ((bump r N).contDiff.comp contDiff_snd)).mul
    (term_smooth p hu)

omit [NormedSpace ℝ E] in
theorem extend_compact (p : Fin r → ℕ) {u : E → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (extend (N := N) p u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hu.prod (bump r N).hasCompactSupport) ?_
  intro x hx
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩ <;>
    intro he <;> apply hx <;> simp [extend,term,he]

theorem trace_extend (p q : Fin r → ℕ) {u : E → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    trace q (extend (N := N) p u) = if p = q then u else 0 := by
  funext x
  have h : extend (N := N) p u =ᶠ[𝓝 (x,0)] term p u := by
    filter_upwards [(continuous_snd.tendsto (x,(0 : (Fin r → ℂ) × N))).eventually
      (bump r N).eventuallyEq_one] with y hy
    simp [extend,hy]
  rw [trace,(congr h _).eq_of_nhds,at_zero p hu,counts]
  split <;> rfl

end HTProof.Normal
end
