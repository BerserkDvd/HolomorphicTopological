module

public import HTProof.Analysis.Grassmann
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.List.NodupEquivFin

/-!
# Products of too many vectors of a subspace vanish

Layer A of `SPEC.md`: no graph and no field appears here.

In a Grassmann algebra, an ordered product of vectors vanishes if some of them, in their order,
lie in a subspace of dimension smaller than their number
(`Grassmann.prod_map_ι_eq_zero_of_sublist`).
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*}

/-- A list of vectors of a subspace of dimension smaller than its length is not linearly
independent. -/
theorem not_linearIndependent_get {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (l : List V) (W : Submodule ℂ V) (hW : ∀ v ∈ l, v ∈ W)
    (hdim : Module.finrank ℂ W < l.length) : ¬ LinearIndependent ℂ l.get := by
  intro h
  have hw : LinearIndependent ℂ (fun i : Fin l.length => (⟨l.get i, hW _ (l.get_mem i)⟩ : W)) :=
    LinearIndependent.of_comp W.subtype h
  have hcard := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- An ordered product of vectors which are not linearly independent vanishes. -/
theorem prod_map_ι_eq_zero (l : List (J → ℂ)) (h : ¬ LinearIndependent ℂ l.get) :
    (l.map (ExteriorAlgebra.ι ℂ)).prod = 0 := by
  have h1 : l.map (ExteriorAlgebra.ι ℂ)
      = List.ofFn fun i : Fin l.length => ExteriorAlgebra.ι ℂ (l.get i) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [h1, ← ExteriorAlgebra.ιMulti_apply]
  exact AlternatingMap.map_linearDependent _ _ h

/-- An ordered product of vectors vanishes if some of them, in their order, lie in a subspace
of dimension smaller than their number. -/
theorem prod_map_ι_eq_zero_of_sublist [Finite J] {l l' : List (J → ℂ)} (hsub : l'.Sublist l)
    (W : Submodule ℂ (J → ℂ)) (hW : ∀ v ∈ l', v ∈ W)
    (hdim : Module.finrank ℂ W < l'.length) :
    (l.map (ExteriorAlgebra.ι ℂ)).prod = 0 := by
  refine prod_map_ι_eq_zero l fun h => ?_
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have h' : LinearIndependent ℂ l'.get := by
    have hcomp := h.comp f f.injective
    have heq : l.get ∘ f = l'.get := funext fun i => (hf i).symm
    rwa [heq] at hcomp
  exact not_linearIndependent_get l' W hW hdim h'

/-- A vector times an ordered product which contains it vanishes. -/
theorem ι_mul_prod_map_ι_eq_zero (v : J → ℂ) (l : List (J → ℂ)) (hv : v ∈ l) :
    ExteriorAlgebra.ι ℂ v * (l.map (ExteriorAlgebra.ι ℂ)).prod = 0 := by
  rw [← List.prod_cons, ← List.map_cons]
  refine prod_map_ι_eq_zero (v :: l) fun h => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  have heq : (v :: l).get ⟨0, by simp⟩ = (v :: l).get ⟨i.val + 1, by simp⟩ := by
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [← hi, List.get_eq_getElem]
  have h0 := congrArg Fin.val (h.injective heq)
  simp at h0

end Grassmann

end HTProof
