module

public import HTProof.Universal.DefectLetters
public import HTProof.Universal.DiagonalVertex
public import HTProof.Universal.VertexProduct

/-!
# Scalar and Berezin densities of separated letters

Section 7, U8(d). Compare the ordinary vertex convention on the
defect with the scalar convention of the mixed symbol. The factor
of π depends only on the holomorphic dimension of the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Grassmann GraphDir
open scoped Classical
variable {k H T h t r s : ℕ}

def singleDir (h t : ℕ) : (Fin h ⊕ₗ Fin t) ↪ GraphDir 1 0 h t :=
  ⟨pos 0,fun _ _ he => (pos_inj.mp he).2⟩

theorem single_top (a : Grassmann (Fin h ⊕ₗ Fin t)) :
    coeff Finset.univ (Grassmann.ext (singleDir h t) a) = coeff Finset.univ a := by
  let f := singleDir h t
  have hf : StrictMono f := fun _ _ he => Sum.Lex.inl (Prod.Lex.right _ he)
  have hm (I : Finset (Fin h ⊕ₗ Fin t)) :
      Grassmann.ext f (monomial I) = monomial (I.map f) := by
    rw [monomial_sorted,monomial_sorted,← (hf.strictMonoOn (s := I)).map_finsetSort,
      map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i _ => ext_θ f.injective i))
  have htop : Finset.univ.map f = Finset.univ := by
    ext j
    rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
    · rw [Subsingleton.elim v 0]
      exact iff_of_true (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩) (Finset.mem_univ _)
    · exact Fin.elim0 e
  have he : coeff Finset.univ ∘ₗ (Grassmann.ext f).toLinearMap = coeff Finset.univ := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hm]
    conv_lhs => arg 1; rw [← htop]
    simp [coeff,Finsupp.single_apply]
  exact DFunLike.congr_fun he a

def vertexFactor (h : ℕ) := ((Real.pi ^ (-((h * 1 : ℕ) : ℝ)) : ℝ) : ℂ)

theorem vertexFactor_ne (h : ℕ) : vertexFactor h ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'

def multiProduct (f : Fin k → Space H T → ℂ) (d : Fin k × Fin H →₀ ℕ) (z : Space H T) :=
  ∏ i, letterWord (Normal.indices (fun a => d (i,a))) (f i) z

variable (f : Fin k → Space H T → ℂ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
  (hc : ∀ i, HasCompactSupport (f i))
include hs hc

theorem separated_jet (A : Grassmann (PosDir k H T)) (d : Fin k × Fin H →₀ ℕ) (z : Space H T) :
    partialJet (fun _ => (0 : Fin 1)) (Finsupp.toMultiset d).toList
      (separatedForm f A) (fun _ => z) =
      multiProduct f d z • partialPull (fun _ => (0 : Fin 1)) A := by
  have hb : BoundedDerivs (independent f) := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (independent f) :=
      contDiff_prod (f := fun i (x : Positions k H T) => f i (x i))
        fun i _ => (hs i).comp (show ContDiff ℝ (⊤ : ℕ∞)
          (fun x : Positions k H T => x i) by fun_prop)
    refine ⟨hh,fun q => ?_⟩
    obtain ⟨C,_,hC⟩ := (separated_compact f hc).exists_bound_iteratedFDeriv hh q
    exact ⟨C,hC q le_rfl⟩
  have he (I) :
      positionWord (Finsupp.toMultiset d).toList (Form.coeff I (separatedForm f A))
        (fun _ => z) = multiProduct f d z * coeff I A := by
    have hx := positionWord_sum_mul Finset.univ (fun _ : Unit => independent f)
      (fun _ => coeff I A) (fun _ => hb) (Finsupp.toMultiset d).toList (fun _ => z)
    have hi : Form.coeff I (separatedForm f A) = fun x => independent f x * coeff I A := by
      funext x
      rw [Form.coeff,separatedForm,map_smul,smul_eq_mul]
      rfl
    rw [hi]
    simp only [Fintype.sum_unique,independent_multi f hs d] at hx
    exact hx
  have hz : A = ∑ I, coeff I A • monomial I := (monomial.sum_repr _).symm
  conv_rhs => rw [hz,map_sum,Finset.smul_sum]
  simp only [partialJet,Function.comp_def,he,map_smul,smul_smul]

theorem vertex_separated (A : Grassmann (PosDir k H T)) (d : Fin k × Fin H →₀ ℕ) :
    vertexJet (separatedForm f A) (MvPolynomial.monomial d 1) =
      vertexFactor H * ∫ z, multiProduct f d z *
        coeff Finset.univ (posEmbed (m := 0) (partialPull (fun _ => (0 : Fin 1)) A)) := by
  have hu (g : Positions 1 H T → ℂ) : (∫ x, g x) = ∫ z, g (fun _ => z) :=
    (((volume_preserving_funUnique (Fin 1) (Space H T)).symm _).integral_comp' g).symm
  rw [vertexJet_monomial,vertexIntegral,hu,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change vertexDensity _ (fun _ => z) = _
  rw [vertexDensity,separated_jet f hs hc,show (∅ : Finset (Fin 0)) = Finset.univ by
    exact Finset.univ_eq_empty.symm, full_coeff,map_smul,map_smul,smul_eq_mul]
  rfl

omit hs hc in
theorem mixed_separated (g : Fin k → Space (h+r) (t+s) → ℂ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) (hc' : ∀ i, HasCompactSupport (g i))
    (A : Grassmann (PosDir k (h+r) (t+s))) (hk : 0 < k)
    (d : Fin k × Fin (h+r) →₀ ℕ) :
    action (⟨_,separated_test g A hk hg hc'⟩ : Probe k h t r s) (MvPolynomial.monomial d 1) =
      ∫ z : Space h t, multiProduct g d (embedPoint r s z) * scalarTrace k h t r s A := by
  rw [← variablesOf_list,action_one,oneIntegral]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [separated_jet g hg hc',map_smul,scalar_partial,smul_eq_mul]

end HTProof.Graph.Defect
end
