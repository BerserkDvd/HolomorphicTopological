module

public import HTProof.Universal.GraphPartialJet

/-!
# Products of compactly supported factors

Layer U, for D2 and D3. Place one scalar factor at each independent
position, differentiate, then identify positions and their odd
directions. A position in the target may receive no factors at all.
It suffices that some factor survives.
-/

@[expose] public section
noncomputable section

namespace HTProof

open scoped Classical

variable {k n H T : ℕ} (f : Fin k → Space H T → ℂ)
  (a : Grassmann (PosDir k H T))

def separatedForm : Form (Fin k → Space H T) (PosDir k H T) :=
  fun x => (∏ i, f i (x i)) • a

theorem separated_compact (hc : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x : Fin k → Space H T => ∏ i, f i (x i)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun i => hc i) ?_
  intro x hx i _
  apply subset_tsupport
  exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _)

theorem separated_test (hk : 0 < k) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hc : ∀ i, HasCompactSupport (f i)) : IsTestData (separatedForm f a) := by
  let g (x : Fin k → Space H T) := ∏ i, f i (x i)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_prod (f := fun i (x : Fin k → Space H T) => f i (x i)) fun i _ =>
      (hs i).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin k → Space H T => x i) by fun_prop)
  have hb : BoundedDerivs g := by
    refine ⟨hg,fun r => ?_⟩
    obtain ⟨C,_,hC⟩ := (separated_compact f hc).exists_bound_iteratedFDeriv hg r
    exact ⟨C,hC r le_rfl⟩
  have ht (I) : BoundedDerivs (Form.coeff I (separatedForm f a)) := by
    have he : Form.coeff I (separatedForm f a) =
        fun x => Grassmann.coeff I a * g x := by
      funext x
      rw [Form.coeff,separatedForm,map_smul,smul_eq_mul,mul_comm]
    rw [he]
    exact hb.const_mul _
  let i : Fin k := ⟨0,hk⟩
  refine ⟨fun I => (ht I).1,fun I => (ht I).2,i,tsupport (f i),hc i,fun x hx => ?_⟩
  have he : f i (x i) = 0 := by
    by_contra hn
    exact hx (subset_tsupport _ hn)
  rw [separatedForm,Finset.prod_eq_zero (Finset.mem_univ i) he,zero_smul]

theorem vertexProduct_test (hk : 0 < k) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hc : ∀ i, HasCompactSupport (f i)) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    IsTestData (partialJet ρ l (separatedForm f a)) :=
  (separated_test f a hk hs hc).partialJet ρ l

end HTProof
end
