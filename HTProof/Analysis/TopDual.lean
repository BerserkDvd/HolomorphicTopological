module

public import HTProof.Analysis.TopWedge
public import HTProof.Analysis.PermSign
public import HTProof.Analysis.Dilation

/-!
# The dual of a linear functional for the top coefficient

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). The pairing of `a` and `b` in a
Grassmann algebra with finitely many generators by the top coefficient of `a b` is perfect. For
every linear functional `F` there is an element `topDual F` such that the top coefficient of
`a · topDual F` is `F(a)` (`topDual_apply`), and an element is determined by its pairings
(`topDual_ext`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical
variable {J : Type} [Fintype J] [LinearOrder J]

/-- **The dual element of a linear functional `F`**: the combination of the monomials whose
coefficients are, up to signs, the values of `F` at the complementary monomials. -/
def topDual (F : Module.Dual ℂ (Grassmann J)) :=
  ∑ K : Finset J, (F (monomial Kᶜ) /
    coeff Finset.univ (monomial Kᶜ * monomial K)) • monomial K

/-- The top coefficient of `a · topDual F` is `F a`. -/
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

/-- An element `x` is determined by the top coefficients of all products `b x`. -/
theorem topDual_ext {x y : Grassmann J}
    (he : ∀ b, coeff Finset.univ (b * x) = coeff Finset.univ (b * y)) : x = y := by
  by_contra hn
  obtain ⟨I,hI⟩ := detects _ (sub_ne_zero.mpr hn)
  exact hI (by rw [mul_sub,map_sub,he,sub_self])

omit [Fintype J] [LinearOrder J] in
/-- The grade involution is an involution. -/
theorem involute_sq (x : Grassmann J) : involute (involute x) = x :=
  CliffordAlgebra.involute_involute _

omit [Fintype J] [LinearOrder J] in
/-- An element which the parity involution multiplies by `a` can be moved past an ordered product of
one-forms with a factor `a` for each of them. -/
theorem mul_prod_ι_of_involute (z : Grassmann J) (a : ℂ) (hz : involute z = a • z)
    (l : List (J → ℂ)) : z * (l.map (ExteriorAlgebra.ι ℂ)).prod =
      a^l.length • ((l.map (ExteriorAlgebra.ι ℂ)).prod * z) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have he := ι_mul v (involute z)
    rw [involute_sq,hz,mul_smul_comm] at he
    rw [List.map_cons,List.prod_cons,← mul_assoc,← he,smul_mul_assoc,mul_assoc,ih,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ',mul_assoc]

/-- The grade involution multiplies the top coefficient by `(-1)^n`, where `n` is the number of the
generators. -/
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
