module

public import HTProof.Universal.DefectPaired
public import HTProof.Universal.IntrinsicConvergence

/-!
# Top coefficient when only bulk times are shared

Section 7, U8. For a nonzero product of basis monomials every
position generator must occur in the corresponding factor.
Their two sets of time generators are disjoint after inclusion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n p m l h t r s : ℕ} {α : Type} [LinearOrder α] [Fintype α]

variable {a : GraphDir n m h t → α} {b : GraphDir p l r s → α}
  (ha : Function.Injective a) (hb : Function.Injective b)
  (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s))

variable {S : Finset α}

def orientation (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p l r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s)) : ℂ :=
  coeff S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))

include ha hb in
theorem multiplicity (hne : orientation S a b M N ≠ 0) (j : α) :
    (if j ∈ M.image a then (2 : ℂ) else 1) * (if j ∈ N.image b then (2 : ℂ) else 1) =
      if j ∈ S then 2 else 1 := by
  let κ := fun i => if i = j then (2 : ℂ) else 1
  have hx := coeff_scale κ S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))
  rw [map_mul,scale_ext ha,scale_ext hb,scale_monomial,scale_monomial,map_smul,map_smul,
    smul_mul_smul_comm,map_smul,smul_eq_mul] at hx
  simp only [Function.comp_apply] at hx
  rw [← Finset.prod_image ha.injOn (f := κ),
    ← Finset.prod_image hb.injOn (f := κ)] at hx
  simp only [κ,Finset.prod_ite_eq'] at hx
  exact mul_right_cancel₀ hne hx

variable {j : Fin l ↪ Fin m} (hS : ∀ v i, a (pos v i) ∈ S) (hT : ∀ v i, b (pos v i) ∈ S)
  (hpos : ∀ v i j, a (pos v i) ≠ b j)
  (hneg : ∀ v i j, b (pos v i) ≠ a j) (htime : ∀ e, a (time (j e)) = b (time e))

include ha hb hpos hneg htime hS hT in
theorem admissible (hne : orientation S a b M N ≠ 0) :
    (∀ v i, pos v i ∈ M) ∧ (∀ v i, pos v i ∈ N) ∧ Disjoint (Defect.clocks M) ((Defect.clocks N).map j) := by
  have H := multiplicity ha hb M N hne
  refine ⟨fun v i => ?_,fun v i => ?_,Finset.disjoint_left.mpr fun e he hf => ?_⟩
  · have hx := H (a (pos v i))
    have hn : a (pos v i) ∉ N.image b :=
      fun h => let ⟨j,_,hj⟩ := Finset.mem_image.mp h; hpos v i j hj.symm
    by_contra h
    have hm : a (pos v i) ∉ M.image a := fun h' =>
      let ⟨j,hj,he⟩ := Finset.mem_image.mp h'; h (ha he ▸ hj)
    norm_num [hm,hn,hS] at hx
  · have hx := H (b (pos v i))
    have hm : b (pos v i) ∉ M.image a :=
      fun h => let ⟨j,_,hj⟩ := Finset.mem_image.mp h; hneg v i j hj.symm
    by_contra h
    have hn : b (pos v i) ∉ N.image b := fun h' =>
      let ⟨j,hj,he⟩ := Finset.mem_image.mp h'; h (hb he ▸ hj)
    norm_num [hm,hn,hT] at hx
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hf
    have hx := H (a (time (j k)))
    have hm := Finset.mem_image_of_mem a ((clock_mem M (j k)).mp he)
    have hn : a (time (j k)) ∈ N.image b :=
      (htime k).symm ▸ Finset.mem_image_of_mem b ((clock_mem N k).mp hk)
    by_cases hs : a (time (j k)) ∈ S <;> norm_num [hm,hn,hs] at hx

def factor (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p l r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s)) : ℂ :=
  orientation S a b M N * (basisWeight M * basisWeight N)

include ha hb hpos hneg htime hS hT in
theorem expand (x : Grassmann (GraphDir n m h t)) (y : Grassmann (GraphDir p l r s)) :
    coeff S (Grassmann.ext a x * Grassmann.ext b y) =
      ∑ M, ∑ N, factor S a b M N * ((coeff (Defect.clocks M) ∘ₗ fibreMap n m h t) x *
        (coeff (Defect.clocks N) ∘ₗ fibreMap p l r s) y) := by
  have hex {ι : Type} [LinearOrder ι] [Fintype ι] (z : Grassmann ι) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  conv_lhs => rw [hex x,hex y]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  change (coeff M x * coeff N y) * orientation S a b M N = _
  by_cases hz : orientation S a b M N = 0
  · simp [factor,hz]
  obtain ⟨hx,hy,_⟩ := admissible ha hb M N hS hT hpos hneg htime hz
  rw [complete_coeff M hx x,complete_coeff N hy y,factor]
  ring

end HTProof.Graph.Defect.Intrinsic
end
