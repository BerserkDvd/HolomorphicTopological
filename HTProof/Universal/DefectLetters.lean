module

public import HTProof.Analysis.NormalJets
public import HTProof.Universal.DefectKernel
public import HTProof.Universal.GraphPartialJet

/-!
# Derivatives of a product of functions at different points

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `f i` be smooth functions
on `ℂ^H × ℝ^T`, and let `x i` be the positions of `k` points. A holomorphic derivative of the
product `∏ f i (x i)` (`independent`) in the position `x i` acts only on the factor `f i`
(`independent_wirt`). So an iterated derivative of the product is the product of iterated
derivatives of the factors (`letterWord`), for a word of derivatives (`independent_word`) and for a
multi-index (`independent_multi`). The order of the derivatives of a factor does not matter
(`letter_perm`).

In layer F the factors are the letters which are left after the contractions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open scoped Classical
variable {k H T : ℕ}

/-- The holomorphic derivatives `∂/∂x^a` of functions on `ℂ^H × ℝ^T`. -/
def holFrame (H T : ℕ) : Frame (Space H T) (Fin H) where
  re j := (2 : ℝ)⁻¹ • (Pi.single j 1,0)
  im j := (2 : ℝ)⁻¹ • (Pi.single j (-Complex.I),0)

/-- The iterated holomorphic derivative of `f` along the word `l` of directions. -/
def letterWord (l : List (Fin H)) (f : Space H T → ℂ) :=
  l.foldl (fun u a => (holFrame H T).deriv a u) f

/-- The iterated derivatives of a smooth function are smooth. -/
theorem letter_smooth {f : Space H T → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : List (Fin H)) : ContDiff ℝ (⊤ : ℕ∞) (letterWord l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    apply ih
    have h := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

/-- The derivatives of the function zero are zero. -/
theorem letterWord_zero (l : List (Fin H)) : letterWord l (0 : Space H T → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (congrArg (letterWord l) (funext fun x => Frame.deriv_const _ _ 0 x)).trans ih

/-- The order of the derivatives does not matter. -/
theorem letter_perm {f : Space H T → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {l l' : List (Fin H)} (hl : l.Perm l') : letterWord l f = letterWord l' f := by
  induction hl generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (letter_smooth hf [a])
  | swap a b l =>
    let F := holFrame H T
    have hd : F.deriv a (F.deriv b f) = F.deriv b (F.deriv a f) := by
      funext x
      exact Frame.deriv_deriv_comm _ _ _ _ ((hf.of_le (by simp)).contDiffAt)
    simp only [letterWord,List.foldl_cons]
    exact congrArg (fun g => letterWord l g) hd
  | trans _ _ ih ih' => exact (ih hf).trans (ih' hf)

/-- The product of functions of the positions of `k` different points. -/
def independent (f : Fin k → Space H T → ℂ) (x : Positions k H T) :=
  ∏ i, f i (x i)

variable (f : Fin k → Space H T → ℂ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
include hs

/-- The derivative of the product in the position of the point `i` is the derivative of the factor
`f i` times the other factors. -/
theorem independent_deriv (i : Fin k) (x : Positions k H T) (v : Space H T) :
    fderiv ℝ (independent f) x (Pi.single i v) =
      (∏ j ∈ Finset.univ.erase i, f j (x j)) * fderiv ℝ (f i) (x i) v := by
  let e := fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Space H T) j
  have hd (j) := (((hs j).differentiable (by simp) (x j)).hasFDerivAt.comp x (e j).hasFDerivAt)
  have he := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun j => f j ∘ e j)
    (g' := fun j => (fderiv ℝ (f j) (x j)).comp (e j)) (fun j _ => hd j)).fderiv
  change fderiv ℝ (independent f) x = _ at he
  rw [he,sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [e]
  · intro j _ hj
    simp [e,hj]

/-- A holomorphic derivative in the position of the point `i` acts only on the factor `f i`. -/
theorem independent_wirt (i : Fin k) (a : Fin H) :
    wirt i a (independent f) = independent
      (Function.update f i ((holFrame H T).deriv a (f i))) := by
  funext x
  rw [wirt,independent_deriv f hs,independent_deriv f hs]
  unfold independent
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  have he : (∏ j ∈ Finset.univ.erase i,
        (Function.update f i ((holFrame H T).deriv a (f i))) j (x j)) =
      ∏ j ∈ Finset.univ.erase i, f j (x j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [Frame.deriv,holFrame,map_smul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

/-- An iterated derivative of the product is a product of iterated derivatives of the factors. The
derivatives of the factor `i` are those in the position of the point `i`. -/
theorem independent_word (l : List (Fin k × Fin H)) :
    ∃ w : Fin k → List (Fin H), (∀ i a, (w i).count a = l.count (i,a)) ∧
      positionWord l (independent f) = independent (fun i => letterWord (w i) (f i)) := by
  induction l generalizing f with
  | nil => exact ⟨fun _ => [],fun _ _ => rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨j,b⟩ := x
    let g := Function.update f j ((holFrame H T).deriv b (f j))
    have hg (i) : ContDiff ℝ (⊤ : ℕ∞) (g i) := by
      by_cases hi : i = j
      · subst i
        rw [show g j = _ from Function.update_self _ _ _]
        exact letter_smooth (hs j) [b]
      simpa [g,hi] using hs i
    obtain ⟨w,hw,hg'⟩ := ih g hg
    refine ⟨Function.update w j (b :: w j),fun i a => ?_,?_⟩
    · by_cases hi : i = j
      · subst i
        simp [List.count_cons,hw]
      simp [hw,hi,Ne.symm hi]
    · change positionWord l (wirt j b (independent f)) = _
      rw [independent_wirt f hs,hg']
      apply congrArg independent
      funext i
      by_cases hi : i = j
      · subst i
        simp [g,letterWord]
      simp [g,hi]

/-- The iterated derivative of the product with the multi-index `d` is the product of iterated
derivatives of the factors. The factor `i` has the multi-index `a ↦ d (i, a)`. -/
theorem independent_multi (d : Fin k × Fin H →₀ ℕ) :
    positionWord (Finsupp.toMultiset d).toList (independent f) = independent
      (fun i => letterWord (Normal.indices (fun a => d (i,a))) (f i)) := by
  obtain ⟨w,hw,he⟩ := independent_word f hs (Finsupp.toMultiset d).toList
  rw [he]
  apply congrArg independent
  funext i
  apply letter_perm (hs i)
  apply List.perm_iff_count.mpr
  intro a
  rw [hw,← Multiset.coe_count,Multiset.coe_toList,Finsupp.count_toMultiset]
  exact (congrFun (Normal.counts (fun b => d (i,b))) a).symm

end HTProof.Graph.Defect
end
