module

public import HTProof.Fields.IntrinsicPlanePull

/-!
# Tangential and normal jets at arbitrary surviving positions
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 225000
open Graph Graph.Defect Grassmann Operator
open Graph.Defect.Intrinsic (restrictForm tangentIndex_inj includePlane planeTest)
variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n : ℕ}

theorem separated_many {H T : ℕ} (ρ : Fin k → Fin n)
    (f : Fin k → Space H T → ℂ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hc : ∀ i, HasCompactSupport (f i)) (A : Grassmann (PosDir k H T)) (d : Fin k × Fin H →₀ ℕ) (z : Fin n → Space H T) :
    partialJet ρ (Finsupp.toMultiset d).toList
      (separatedForm f A) z =
      Graph.Defect.independent (fun i => letterWord (Normal.indices (fun a => d (i,a))) (f i)) (z ∘ ρ) • partialPull ρ A := by
  have hb : BoundedDerivs (Graph.Defect.independent f) := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (Graph.Defect.independent f) :=
      contDiff_prod (f := fun i (x : Fin k → Space H T) => f i (x i))
        fun i _ => (hs i).comp (show ContDiff ℝ (⊤ : ℕ∞)
          (fun x : Fin k → Space H T => x i) by fun_prop)
    refine ⟨hh,fun q => ?_⟩
    obtain ⟨C,_,hC⟩ := (separated_compact f hc).exists_bound_iteratedFDeriv hh q
    exact ⟨C,hC q le_rfl⟩
  have he (I) :
      positionWord (Finsupp.toMultiset d).toList (Form.coeff I (separatedForm f A))
        (z ∘ ρ) = Graph.Defect.independent (fun i => letterWord (Normal.indices (fun a => d (i,a))) (f i)) (z ∘ ρ) * coeff I A := by
    have hx := positionWord_sum_mul Finset.univ (fun _ : Unit => Graph.Defect.independent f)
      (fun _ => coeff I A) (fun _ => hb) (Finsupp.toMultiset d).toList (z ∘ ρ)
    have hi : Form.coeff I (separatedForm f A) = fun x => Graph.Defect.independent f x * coeff I A := by
      funext x
      rw [Form.coeff,separatedForm,map_smul,smul_eq_mul]
      rfl
    rw [hi]
    simp only [Fintype.sum_unique,independent_multi f hs d] at hx
    exact hx
  have hz : A = ∑ I, coeff I A • monomial I := (monomial.sum_repr _).symm
  conv_rhs => rw [hz,map_sum,Finset.smul_sum]
  simp only [partialJet,he,map_smul,smul_smul]

variable (φ : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι) (j : Fin k → J)
  (ρ : Fin k → Fin n) (d : Fin k × Fin (h+r) →₀ ℕ)

theorem restrict_jets (z : Fin n → Space h t) :
    restrictForm n h t r s (partialJet ρ (Finsupp.toMultiset d).toList (φ.separated x j)
        (includePlane n h t r s z)) =
      partialJet ρ (Finsupp.toMultiset (tangentIndex d)).toList
        ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j) z := by
  let ψ := restrict odd h t r s φ
  let y := jetLabels x (normalIndex d)
  unfold TestField.separated
  rw [separated_many ρ _ (fun i => φ.smooth _ _) (fun i => φ.compact _ _),
    separated_many ρ _ (fun i => ψ.smooth (y i) (j i)) (fun i => ψ.compact _ _),
    map_smul,restrict_partial]
  by_cases ha : Tangential h t r s φ x j
  · rw [restrict_diffs φ x j (normalIndex d) ha]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have he : includePlane n h t r s z (ρ i) = embedPoint r s (z (ρ i)) := by
      simp [includePlane,merge,embedPoint]
    simp only [Function.comp_apply,he,ψ,y,restrict,jetLabels,ite_eq_left (ha i)]
    exact jet_trace (φ.smooth (x i) (j i)) (fun a => d (i,a)) (z (ρ i))
  · rw [restrict_zero φ x j ha,map_zero,smul_zero]
    unfold Tangential at ha
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    symm
    suffices hh : ∀ u : ℂ, u = 0 → u • partialPull ρ (ψ.differentials y j) = 0 from hh _ (by
      unfold Graph.Defect.independent
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [ψ,y,restrict,jetLabels,hi,ite_false]
      have he (u : List (Fin h)) : letterWord u (0 : Space h t → ℂ) = 0 := by
        induction u with
        | nil => rfl
        | cons a l ih =>
          have hz : (Graph.Defect.holFrame h t).deriv a (0 : Space h t → ℂ) = 0 := by
            funext x
            simp [Frame.deriv]
          rw [letterWord,List.foldl_cons,hz]
          exact ih
      rw [he]; rfl)
    rintro _ rfl
    exact zero_smul _ _

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
