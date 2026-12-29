module

public import HTProof.Universal.EdgeForms
public import HTProof.Universal.VertexProduct

/-!
# Derivatives of products of functions at different vertices

Layer U, for statement U8 of `SPEC.md`, sections 3 and 7. A holomorphic derivative in the position
of one vertex acts on a product of functions of the positions only through the factors at this
vertex (`wirt_external_prod`, `positionWord_external`, `partialJet_external`). If the supports are
disjoint, the product of the restrictions to one point is zero (`partialJet_separated_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Topology Filter Graph
open scoped Classical

set_option maxHeartbeats 700000

variable {n k H T : ℕ}

section

variable (f : Fin k → Space H T → ℂ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) (v : Fin k) (a : Fin H)
include hf

/-- The derivative in the position of the vertex `v` of a function of the position of the vertex
`i`. -/
theorem wirt_factor (i : Fin k) (x : Fin k → Space H T) :
    wirt v a (fun z => f i (z i)) x = if i = v then holDir a (f i) (x i) else 0 := by
  let π : (Fin k → Space H T) →L[ℝ] Space H T := ContinuousLinearMap.proj i
  have h := (hf i).differentiable (by simp) (π x)
  change wirt v a (f i ∘ π) x = _
  rw [wirt_eq,Frame.deriv_of_hasFDerivAt _ _ (h.hasFDerivAt.comp x π.hasFDerivAt)]
  have hr : π ((wirtFrame k H T).re (v,a)) =
      if i = v then (gaugeFrame H T).re (.inl a) else 0 := by
    by_cases hi : i = v
    · subst i
      ext j <;> simp [π,wirtFrame,gaugeFrame,Pi.single_apply,Complex.real_smul]
    · simp [π,wirtFrame,hi]
  have hi' : π ((wirtFrame k H T).im (v,a)) =
      if i = v then (gaugeFrame H T).im (.inl a) else 0 := by
    by_cases hi : i = v
    · subst i
      ext j <;> simp [π,wirtFrame,gaugeFrame,Pi.single_apply,Complex.real_smul,div_eq_mul_inv,mul_comm]
    · simp [π,wirtFrame,hi]
  simp only [ContinuousLinearMap.comp_apply,hr,hi']
  split
  · rfl
  · simp

/-- The derivative in the position of `v` of a product acts on the factor at `v`. -/
theorem wirt_external_prod (x : Fin k → Space H T) :
    wirt v a (fun z => ∏ i, f i (z i)) x =
      ∏ i, (Function.update f v (holDir a (f v))) i (x i) := by
  let B (s : Finset (Fin k)) (z : Fin k → Space H T) := ∏ i ∈ s, f i (z i)
  have hb (s) : DifferentiableAt ℝ (B s) x :=
    (show ContDiff ℝ (⊤ : ℕ∞) (B s) from contDiff_prod fun i _ =>
      (hf i).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin k → Space H T => z i) by fun_prop)
    ).differentiable (by simp) x
  have hz (s : Finset (Fin k)) (hs : v ∉ s) : wirt v a (B s) x = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [B,wirt]
    | @insert i s hi ih =>
      simp only [Finset.mem_insert,not_or] at hs
      have hd : DifferentiableAt ℝ (fun z : Fin k → Space H T => f i (z i)) x :=
        ((hf i).differentiable (by simp) _).comp x (differentiableAt_apply i x)
      have he : B (insert i s) = fun z => f i (z i) * B s z := by
        funext z; simp only [B,Finset.prod_insert hi]
      rw [he,wirt_eq,Frame.deriv_mul _ _ hd (hb s),← wirt_eq,wirt_factor f hf,
        ite_eq_right (Ne.symm hs.1),ih hs.2,zero_mul,mul_zero,add_zero]
  let s := Finset.univ.erase v
  have he : (fun z : Fin k → Space H T => ∏ i, f i (z i)) = fun z => f v (z v) * B s z :=
    funext fun _ => (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm
  have hd : DifferentiableAt ℝ (fun z : Fin k → Space H T => f v (z v)) x :=
    ((hf v).differentiable (by simp) _).comp x (differentiableAt_apply v x)
  rw [he,wirt_eq,Frame.deriv_mul _ _ hd (hb s),← wirt_eq,wirt_factor f hf,ite_eq_left rfl,
    hz s (Finset.notMem_erase _ _),mul_zero,add_zero,← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])

end

/-- A word of derivatives acts on every factor by the derivatives for its vertex, in their order.
The words do not depend on the functions. -/
theorem positionWord_external (l : List (Fin k × Fin H)) :
    ∃ q : Fin k → List (Fin H), ∀ (f : Fin k → Space H T → ℂ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) → ∀ c : ℂ,
      positionWord l (fun z => (∏ i, f i (z i)) * c) =
        fun z => (∏ i, holWord (q i) (f i) (z i)) * c := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => [],fun _ _ _ => rfl⟩
  | append_singleton l i ih =>
    obtain ⟨v,a⟩ := i
    obtain ⟨q,hq⟩ := ih
    refine ⟨Function.update q v (a::q v),fun f hf c => ?_⟩
    let g := fun i => holWord (q i) (f i)
    have hg (i) : ContDiff ℝ (⊤ : ℕ∞) (g i) := holWord_smooth _ (hf i)
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin k → Space H T => ∏ i, g i (z i)) :=
      contDiff_prod fun i _ => (hg i).comp
        (show ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin k → Space H T => z i) by fun_prop)
    funext z
    simp only [positionWord,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change wirt v a (positionWord l _) z = _
    rw [hq f hf c,wirt_eq,Frame.deriv_mul_const _ _ (hd.differentiable (by simp) z),← wirt_eq,
      wirt_external_prod g hg]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = v
    · subst i; rw [Function.update_self,Function.update_self]; rfl
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]

/-- The same for the test form with these functions, after the vertices are identified by `ρ`. -/
theorem partialJet_external (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    ∃ q : Fin k → List (Fin H), ∀ (f : Fin k → Space H T → ℂ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) → ∀ D x,
      partialJet ρ l (separatedForm f D) x =
        (∏ i, holWord (q i) (f i) (x (ρ i))) • partialPull ρ D := by
  obtain ⟨q,hq⟩ := positionWord_external (T := T) l
  refine ⟨q,fun f hf D x => ?_⟩
  have he (I) : Form.coeff I (separatedForm f D) =
      fun z => (∏ i, f i (z i)) * Grassmann.coeff I D := by
    funext z; rw [Form.coeff,separatedForm,map_smul,smul_eq_mul]
  conv_rhs => rw [← Grassmann.monomial.sum_repr D]
  simp only [partialJet,he,hq f hf,map_sum,map_smul,Finset.smul_sum,smul_smul,Function.comp_apply]
  rfl

end HTProof

namespace HTProof

open Filter Topology Set
open scoped Classical

/-- At a point outside of the support of one of the functions all derivatives of the test form are
zero. -/
theorem partialJet_separated_zero {k n H T : ℕ} (f : Fin k → Space H T → ℂ)
    (a : Grassmann (PosDir k H T)) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H))
    (x : Fin n → Space H T) (i : Fin k) (hi : x (ρ i) ∉ tsupport (f i)) :
    partialJet ρ l (separatedForm f a) x = 0 := by
  have hopen : IsOpen ((fun y : Fin k → Space H T => y i) ⁻¹' (tsupport (f i))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (continuous_apply i)
  unfold partialJet
  refine Finset.sum_eq_zero fun I _ => ?_
  have hz : Form.coeff I (separatedForm f a) =ᶠ[𝓝 (x ∘ ρ)] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds (show (x ∘ ρ) i ∉ tsupport (f i) from hi)] with y hy
    have hy' : f i (y i) = 0 := by
      by_contra hne
      exact hy (subset_tsupport _ hne)
    simp only [Form.coeff,separatedForm,Finset.prod_eq_zero (f := fun j => f j (y j)) (Finset.mem_univ i) hy',zero_smul,map_zero]
  rw [positionWord_zero hz,zero_smul]

end HTProof

end
