module

public import HTProof.Analysis.TopCut
public import HTProof.Analysis.CoeffHomogeneous

/-!
# The top coefficient after a permutation of the generators

Layer A, for statement U4 of `SPEC.md` with a defect (section 7). If the generators of a Grassmann
algebra are permuted by `σ`, the coefficient of the product of all generators is multiplied by the
sign of `σ` (`Grassmann.top_permutation`), for any finite ordered set of generators.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical

/-- A permutation of the generators multiplies the top coefficient by its sign. -/
theorem top_permutation {J : Type} [Fintype J] [LinearOrder J] (σ : Equiv.Perm J)
    (x : Grassmann J) :
    coeff Finset.univ (relabel (⇑σ) x) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * coeff Finset.univ x := by
  let e : J ≃o Fin (Fintype.card J) := (Fintype.orderIsoFinOfCardEq J rfl).symm
  let f := e.toEquiv.toEmbedding
  let p := e.toEquiv.permCongr σ
  have he : (ext f).comp (relabel (⇑σ)) = (relabel (⇑p)).comp (ext f) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
    change ext f (relabel (⇑σ) (θ i)) = relabel (⇑p) (ext f (θ i))
    rw [relabel_θ,ext_θ f.injective,ext_θ f.injective,relabel_θ]
    change θ (e (σ.symm i)) = θ (e (σ.symm (e.symm (e i))))
    rw [e.symm_apply_apply]
  have hh : StrictMono f := e.strictMono
  have hs : Function.Surjective f := e.surjective
  rw [← top_reindex hh hs,← AlgHom.comp_apply,he,AlgHom.comp_apply,coeff_univ_relabel_perm,
    top_reindex hh hs,Equiv.Perm.sign_permCongr]

end HTProof.Grassmann
end
