module

public import HTProof.Universal.DefectSecondCurrent

/-!
# Components of the mixed two-time current

Section 7, U7. The two omitted differentials give a single coefficient.
This allows the same weighted estimate with either time distinguished.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical

structure Corner (h t r s : ℕ) extends Diagram h t r s where
  ω : Fin (m+1)
  L : ℝ
  pos : 0 < L

namespace Corner
variable {h t r s : ℕ} (d : Corner h t r s)

private theorem coeff_insert {J : Type} [LinearOrder J] [Fintype J] (K : Finset J) (e : J) (he : e ∈ K) (a : Grassmann J) :
    coeff K (θ e * a)
      = coeff K (θ e * monomial (K.erase e))
        * coeff (K.erase e) a := by
  classical
  have hθ : ∀ κ : J → ℂ, scale κ (θ e) = κ e • θ e := fun κ => by
    rw [θ, scale_ι, ← map_smul]
    congr 1
    funext k
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · simp
  have h := eq_mul_coeff_of_scale ((coeff K) ∘ₗ (LinearMap.mulLeft ℂ (θ e)))
    (K.erase e) (fun κ hκ a => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      have h1 : scale κ (θ e * a) = κ e • (θ e * scale κ a) := by
        rw [map_mul, hθ, smul_mul_assoc]
      have h2 := coeff_scale κ K (θ e * a)
      rw [h1, map_smul, smul_eq_mul, ← Finset.mul_prod_erase K κ he,
        mul_assoc] at h2
      exact mul_left_cancel₀ (hκ e) h2) a
  exact h

private theorem coeff_pair {J : Type} [LinearOrder J] [Fintype J] (i e : J)
    (he : e ≠ i) (a : Grassmann J) :
    coeff Finset.univ (θ i * (θ e * a)) =
      coeff Finset.univ (θ i * monomial (Finset.univ.erase i)) *
      (coeff (Finset.univ.erase i) (θ e * monomial ((Finset.univ.erase i).erase e)) *
        coeff ((Finset.univ.erase i).erase e) a) := by
  rw [coeff_univ_θ_mul i]
  exact congrArg _ (coeff_insert _ _ (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) a)

def vector (e : Fin (d.m+1)) (u : Times (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Second.flow d.ω d.D d.G d.q d.a e u

theorem vector_self (u : Times (d.m+1)) : d.vector d.ω u = 0 := by
  rw [vector,Second.flow_self,mul_zero]

def indices (e : Fin (d.m+1)) := (Finset.univ.erase d.ω).erase e

theorem erase (e : Fin (d.m+1)) :
    output d.D h t r s (d.indices e) =
      (Finset.univ.erase (d.dt d.ω)).erase (d.dt e) := by
  ext j
  simp only [indices,output,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
  constructor
  · intro he
    exact ⟨fun hj => (he e (congrArg Subtype.val hj)).1 rfl,
      fun hj => (he d.ω (congrArg Subtype.val hj)).2 rfl⟩
  · intro hn i hi
    exact ⟨fun h => hn.1 (h ▸ Subtype.ext hi),fun h => hn.2 (h ▸ Subtype.ext hi)⟩

def sign (e : Fin (d.m+1)) :=
  d.faceSign d.ω * coeff (Finset.univ.erase (d.dt d.ω))
    (θ (d.dt e) * monomial ((Finset.univ.erase (d.dt d.ω)).erase (d.dt e)))

theorem vector_eq (e : Fin (d.m+1)) (hne : e ≠ d.ω)
    {τ : Times (d.m+1)} (hp : τ ∈ posTimes (d.m+1)) :
    d.vector e τ = d.sign e *
      integratePos (componentDensity d.D d.G h t r s d.q d.a (d.indices e)) τ := by
  have hm : d.dt e ∈ Finset.univ.erase (d.dt d.ω) :=
    Finset.mem_erase.mpr ⟨fun he => hne (Sum.inr.inj (congrArg Subtype.val he)),Finset.mem_univ _⟩
  rw [vector,Second.flow,integratePos,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he : ∀ i, 0 < (ambient d.D (z,τ)).2 i := hp
  simp only [Second.field,Second.current,current,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    top,LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_mul,d.projected_time,projected _ _ _ _ _ he,
    mul_smul_comm,map_smul,smul_eq_mul,sign,Diagram.faceSign,componentDensity,d.erase]
  rw [coeff_pair (d.dt d.ω) (d.dt e) (Finset.mem_erase.mp hm).1]
  ring_nf
  congr 12 <;> exact Subsingleton.elim _ _

end Corner

end HTProof.Graph.Defect
end
