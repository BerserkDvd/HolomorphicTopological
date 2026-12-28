module

public import HTProof.Universal.DefectVertex
public import HTProof.Analysis.NormalJets

/-!
# Derivatives of a product in independent positions

Section 7, U8(d). Each derivative hits just the factor at its own
position. Group a word of derivatives into one multi-index per letter
before identifying the positions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open scoped Classical
variable {k H T : ℕ}

def holFrame (H T : ℕ) : Frame (Space H T) (Fin H) where
  re j := (2 : ℝ)⁻¹ • (Pi.single j 1,0)
  im j := (2 : ℝ)⁻¹ • (Pi.single j (-Complex.I),0)

def letterWord (l : List (Fin H)) (f : Space H T → ℂ) :=
  l.foldl (fun u a => (holFrame H T).deriv a u) f

theorem letter_smooth {f : Space H T → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : List (Fin H)) : ContDiff ℝ (⊤ : ℕ∞) (letterWord l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    apply ih
    have h := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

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

def independent (f : Fin k → Space H T → ℂ) (x : Positions k H T) :=
  ∏ i, f i (x i)

variable (f : Fin k → Space H T → ℂ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
include hs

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
