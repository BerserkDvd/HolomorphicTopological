module

public import HTProof.Analysis.TopDual
public import HTProof.Analysis.GrassmannProject

/-!
# Top coefficient after contracting a block of odd variables

Layer A, for §7 and U8(d). Pair one block against the dual of its
restriction to a smaller space. On the whole exterior algebra this
equals restricting that block first and taking the new top coefficient,
with the two changes of order exhibited separately.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical
variable {A B J R K : Type} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
  [Fintype J] [LinearOrder J] [Fintype R] [LinearOrder R] [Fintype K] [LinearOrder K]

omit [Fintype A] [LinearOrder A] [Fintype J] [LinearOrder J] in
theorem involute_map (L : (A → ℂ) →ₗ[ℂ] (J → ℂ)) (x : Grassmann A) :
    involute (ExteriorAlgebra.map L x) = ExteriorAlgebra.map L (involute x) := by
  have he : involute.comp (ExteriorAlgebra.map L) = (ExteriorAlgebra.map L).comp involute := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι,involute,CliffordAlgebra.involute_ι,map_neg]
  exact DFunLike.congr_fun he x

def splitSign (u : A → J) (v : B → J) :=
  coeff Finset.univ (ext u (monomial Finset.univ) * ext v (monomial Finset.univ))

theorem split_coeff {u : A → J} {v : B → J} (hu : Function.Injective u)
    (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j) (x : Grassmann A) (y : Grassmann B) :
    coeff Finset.univ (ext u x * ext v y) =
      splitSign u v * (coeff Finset.univ x * coeff Finset.univ y) := by
  have hh := apply_ext_mul_ext hu hv hd (coeff Finset.univ) Finset.univ
    (fun κ _ => coeff_scale κ _) (coeff Finset.univ) Finset.univ
    (fun κ _ => coeff_scale κ _) (by simp) (coeff Finset.univ) Finset.univ
    (fun κ _ => coeff_scale κ _) (by simp) x (monomial Finset.univ) y (monomial Finset.univ)
  have he {T : Type} [Fintype T] [LinearOrder T] :
      coeff Finset.univ (monomial (Finset.univ : Finset T)) = 1 := by simp [coeff]
  rwa [he,he,one_mul,mul_one] at hh

omit [Fintype A] [Fintype B] in
theorem split_monomial {u : A → J} {v : B → J} (hu : Function.Injective u)
    (hv : Function.Injective v) (h : ∀ j, j ∈ Set.range u ∨ j ∈ Set.range v) (I : Finset J) :
    ∃ x y, monomial I = ext u x * ext v y := by
  rw [monomial_sorted]
  generalize I.sort = l
  induction l with
  | nil => exact ⟨1,1,by simp⟩
  | cons i l ih =>
    obtain ⟨x,y,he⟩ := ih
    rw [List.map_cons,List.prod_cons,he]
    rcases h i with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨θ a * x,y,by rw [map_mul,ext_θ hu,mul_assoc]⟩
    · refine ⟨involute x,θ b * y,?_⟩
      rw [map_mul,ext_θ hv,← mul_assoc,θ_mul,ext,involute_map,mul_assoc]

def blockDual (P : Grassmann B →ₐ[ℂ] Grassmann R) : Grassmann B :=
  topDual ((coeff Finset.univ) ∘ₗ P.toLinearMap ∘ₗ involute.toLinearMap)

theorem blockDual_apply (P : Grassmann B →ₐ[ℂ] Grassmann R) (x : Grassmann B) :
    coeff Finset.univ (x * blockDual P) = coeff Finset.univ (P (involute x)) :=
  topDual_apply _ x

theorem blockDual_graded (P : Grassmann B →ₐ[ℂ] Grassmann R)
    (hp : ∀ x, P (involute x) = involute (P x)) :
    involute (blockDual P) =
      ((-1 : ℂ)^Fintype.card B * (-1 : ℂ)^Fintype.card R) • blockDual P := by
  apply topDual_ext
  intro b
  have he := involute_top (involute b * blockDual P)
  rw [map_mul,involute_sq,blockDual_apply,involute_sq] at he
  rw [he,mul_smul_comm,map_smul,smul_eq_mul,blockDual_apply,hp,involute_top]
  rw [mul_assoc,← mul_assoc ((-1 : ℂ)^Fintype.card R),← mul_pow]
  simp

theorem contract_top {u : A → J} {v : B → J} {u' : A → K} {v' : R → K}
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j)
    (hall : ∀ j, j ∈ Set.range u ∨ j ∈ Set.range v)
    (hu' : Function.Injective u') (hv' : Function.Injective v') (hd' : ∀ i j, u' i ≠ v' j)
    (P : Grassmann B →ₐ[ℂ] Grassmann R) (Q : Grassmann J →ₐ[ℂ] Grassmann K)
    (hp : ∀ x, P (involute x) = involute (P x))
    (h₁ : ∀ x, Q (ext u x) = ext u' x) (h₂ : ∀ y, Q (ext v y) = ext v' (P y))
    (z : Grassmann J) :
    splitSign u' v' * coeff Finset.univ (z * ext v (blockDual P)) =
      (splitSign u v * (-1 : ℂ)^Fintype.card R) * coeff Finset.univ (Q z) := by
  let L : Grassmann J →ₗ[ℂ] ℂ :=
    (splitSign u' v') • (coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (ext v (blockDual P)))
  let M : Grassmann J →ₗ[ℂ] ℂ :=
    (splitSign u v * (-1 : ℂ)^Fintype.card R) • (coeff Finset.univ ∘ₗ Q.toLinearMap)
  suffices he : L = M from DFunLike.congr_fun he z
  apply monomial.ext
  intro I
  obtain ⟨x,y,he⟩ := split_monomial hu hv hall I
  simp only [L,M,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,he]
  rw [mul_assoc (ext u x),← map_mul,split_coeff hu hv hd,blockDual_apply,hp,involute_top,
    map_mul Q,h₁,h₂,split_coeff hu' hv' hd']
  ring

theorem top_reindex {f : A ↪ J} (hf : StrictMono f) (hs : Function.Surjective f)
    (x : Grassmann A) : coeff Finset.univ (ext f x) = coeff Finset.univ x := by
  have hm (I : Finset A) : ext f (monomial I) = monomial (I.map f) := by
    rw [monomial_sorted,monomial_sorted,← (hf.strictMonoOn (s := I)).map_finsetSort,
      map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i _ => ext_θ f.injective i))
  have htop : Finset.univ.map f = Finset.univ := by
    ext j
    obtain ⟨i,rfl⟩ := hs j
    simp
  have he : coeff Finset.univ ∘ₗ (ext f).toLinearMap = coeff Finset.univ := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hm]
    conv_lhs => arg 1; rw [← htop]
    simp [coeff,Finsupp.single_apply]
  exact DFunLike.congr_fun he x

end HTProof.Grassmann
end
