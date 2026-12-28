module

public import HTProof.Analysis.TopWedge
public import HTProof.Analysis.PermSign
public import HTProof.Analysis.Dilation

/-!
# Perfect pairing by the top Berezin coefficient

Layer A, for §7 and U8(d). The dual of a linear functional is an
explicit sum of complementary monomials. The defining identity
retains the order of the two factors.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical
variable {J : Type} [Fintype J] [LinearOrder J]

def topDual (F : Module.Dual ℂ (Grassmann J)) :=
  ∑ K : Finset J, (F (monomial Kᶜ) /
    coeff Finset.univ (monomial Kᶜ * monomial K)) • monomial K

theorem topDual_apply (F : Module.Dual ℂ (Grassmann J)) (a : Grassmann J) :
    coeff Finset.univ (a * topDual F) = F a := by
  have he : coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (topDual F) = F := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,LinearMap.mulRight_apply,topDual,Finset.mul_sum,map_sum,
      Finset.sum_eq_single_of_mem Iᶜ (Finset.mem_univ _)]
    · rw [mul_smul_comm,map_smul,smul_eq_mul,compl_compl,
        div_mul_cancel₀ _ (by simpa only [compl_compl] using complementary_top Iᶜ)]
    · intro K _ hk
      rw [mul_smul_comm,map_smul,smul_eq_mul]
      have h := top_pairing Iᶜ (monomial K)
      rw [compl_compl] at h
      rw [h]
      simp [coeff,Ne.symm hk]
  exact DFunLike.congr_fun he a

theorem topDual_ext {x y : Grassmann J}
    (he : ∀ b, coeff Finset.univ (b * x) = coeff Finset.univ (b * y)) : x = y := by
  by_contra hn
  obtain ⟨I,hI⟩ := detects _ (sub_ne_zero.mpr hn)
  exact hI (by rw [mul_sub,map_sub,he,sub_self])

omit [Fintype J] [LinearOrder J] in
theorem involute_sq (x : Grassmann J) : involute (involute x) = x :=
  CliffordAlgebra.involute_involute _

theorem involute_top (x : Grassmann J) :
    coeff Finset.univ (involute x) = (-1 : ℂ)^Fintype.card J * coeff Finset.univ x := by
  have he : coeff (Finset.univ : Finset J) ∘ₗ involute.toLinearMap =
      ((-1 : ℂ)^Fintype.card J) • coeff Finset.univ := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,LinearMap.smul_apply,smul_eq_mul]
    obtain ⟨l,hl,he⟩ := monomial_eq_prod I
    have hh := involute_prod l
    rw [← he,hl] at hh
    rw [hh,map_smul,smul_eq_mul]
    by_cases h : I = Finset.univ
    · rw [h,Finset.card_univ]
    · simp [coeff,Ne.symm h]
  exact DFunLike.congr_fun he x

end HTProof.Grassmann
end
