module

public import HTProof.Analysis.GrassmannExt
public import Mathlib.LinearAlgebra.Determinant

/-!
# Top products in a fixed subspace and the Berezin pairing

Layer A. Products of at least the dimension of the subspace all lie
on one line. A nonzero element can be detected by multiplying by a
complementary monomial and extracting the volume coefficient.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open Module
open scoped Classical
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem wedge_line (W : Submodule ℂ (J → ℂ)) {d : ℕ} (hd : finrank ℂ W ≤ d) :
    ∃ y : Grassmann J, ∀ l : List (J → ℂ), l.length = d → (∀ v ∈ l, v ∈ W) →
      ∃ c : ℂ, (l.map (ExteriorAlgebra.ι ℂ)).prod = c • y := by
  rcases lt_or_eq_of_le hd with h|h
  · refine ⟨0,fun l hl hw => ⟨0,?_⟩⟩
    rw [zero_smul]
    exact prod_map_ι_eq_zero l (not_linearIndependent_get l W hw (h.trans_eq hl.symm))
  subst d
  let b := Module.finBasis ℂ W
  let A := (ExteriorAlgebra.ιMulti ℂ (finrank ℂ W)).compLinearMap W.subtype
  refine ⟨A b,fun l hl hw => ?_⟩
  let x : Fin l.length → W := fun i => ⟨l.get i,hw _ (l.get_mem i)⟩
  let B := (ExteriorAlgebra.ιMulti ℂ l.length).compLinearMap W.subtype
  have hv : (l.map (ExteriorAlgebra.ι ℂ)).prod = B x := by
    change _ = ExteriorAlgebra.ιMulti ℂ l.length l.get
    rw [ExteriorAlgebra.ιMulti_apply]
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
    rfl
  rw [hv]
  clear hv
  generalize hx : x = y
  clear hx x
  unfold B
  clear B
  generalize l.length = k at hl y
  subst k
  refine ⟨b.det y,monomial.ext_elem fun i => ?_⟩
  change coeff i (A y) = coeff i (b.det y • A b)
  have he := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b
    ((coeff i).compAlternatingMap A)) y
  rw [map_smul,smul_eq_mul,mul_comm]
  exact he

theorem monomial_sorted (K : Finset J) :
    monomial K = (K.sort.map (θ : J → Grassmann J)).prod := by
  rw [monomial_eq_prod_θ K rfl,List.ofFn_eq_map,← Finset.listMap_orderEmbOfFin_finRange K rfl,
    List.map_map]
  rfl

theorem complementary_top (K : Finset J) :
    coeff Finset.univ (monomial Kᶜ * monomial K) ≠ 0 := by
  let l := (Finset.univ : Finset J).sort
  have h := prod_map_ι_shuffle (fun j => j ∈ Kᶜ) (fun j => Pi.single j (1 : ℂ)) l
  have h₁ : (l.filter fun j => j ∈ Kᶜ) = Kᶜ.sort := by
    refine ((Finset.sortedLT_sort _).pairwise.filter _).sortedLT.eq_of_mem_iff
      (Finset.sortedLT_sort _) fun j => ?_
    simp
  have h₂ : (l.filter fun j => ¬j ∈ Kᶜ) = K.sort := by
    refine ((Finset.sortedLT_sort _).pairwise.filter _).sortedLT.eq_of_mem_iff
      (Finset.sortedLT_sort _) fun j => ?_
    simp
  rw [h₁,h₂] at h
  have he : monomial (Finset.univ : Finset J) =
      (-1 : ℂ)^invCount (fun j => j ∈ Kᶜ) l • (monomial Kᶜ * monomial K) := by
    simp only [monomial_sorted]
    exact h
  intro hz
  have ht := congrArg (coeff Finset.univ) he
  rw [map_smul,hz,smul_zero,coeff,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_eq_same] at ht
  exact one_ne_zero ht

theorem top_pairing (K : Finset J) (x : Grassmann J) :
    coeff Finset.univ (monomial Kᶜ * x) =
      coeff Finset.univ (monomial Kᶜ * monomial K) * coeff K x := by
  refine eq_mul_coeff_of_scale (coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (monomial Kᶜ)) K
    (fun κ hk a => ?_) x
  simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply]
  have he := coeff_scale κ Finset.univ (monomial Kᶜ * a)
  rw [map_mul,scale_monomial,smul_mul_assoc,map_smul,smul_eq_mul,
    ← Finset.prod_mul_prod_compl K,mul_comm _ (∏ j ∈ Kᶜ, κ j),mul_assoc] at he
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hk j) he

theorem detects (x : Grassmann J) (hx : x ≠ 0) :
    ∃ I, coeff Finset.univ (monomial I * x) ≠ 0 := by
  by_contra! hz
  refine hx (monomial.ext_elem fun K => ?_)
  change coeff K x = coeff K 0
  rw [map_zero]
  exact (mul_eq_zero.mp ((top_pairing K x).symm.trans (hz _))).resolve_left (complementary_top K)

end HTProof.Grassmann
end
