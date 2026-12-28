module

public import HTProof.Fields.QuadraticPairings
public import HTProof.Fields.WickBracket

/-!
# Spectator jets and exponential couplings

Layer F, F1 and F2 with momenta. Add unpaired letters with prescribed
holomorphic momenta. Differentiating the product of the old letters
with the new ones contributes the sum of the spectator momenta.
The same substitution can be made under any number of uncontracted
pairs of edge variables.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι κ σ : Type} {H T n m k l : ℕ}

abbrev Mom (H : ℕ) := Fin H → ℂ

def images (μ : σ → Mom H) (i : (ι ⊕ σ) × Fin H) : Jets ι H :=
  Sum.elim (fun j => X (j,i.2)) (fun s => MvPolynomial.C (μ s i.2)) i.1

def under (m : ℕ) (f : κ × Fin H → Jets ι H)
    (i : Letter m κ × Fin H) : Jets (Letter m ι) H :=
  Sum.elim (fun e => X (.inl e,i.2)) (Sum.elim (fun e => X (.inr (.inl e),i.2))
    (fun j => rename (fun a => (Sum.inr (Sum.inr a.1),a.2)) (f (j,i.2)))) i.1

def includeFree (m : ℕ) (σ : Type) : Jets (Letter m ι) H →ₐ[ℂ] Jets (Letter m (ι ⊕ σ)) H :=
  rename (Prod.map (Sum.map id (Sum.map id Sum.inl)) id)

theorem under_includeFree (μ : σ → Mom H) (P : Jets (Letter m ι) H) :
    aeval (under m (images μ)) (includeFree m σ P) = P := by
  have he : (aeval (under m (images (ι := ι) μ))).comp (includeFree m σ) =
      AlgHom.id ℂ (Jets (Letter m ι) H) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|e|i,a⟩ <;> simp [includeFree,under,images]
  exact DFunLike.congr_fun he P

theorem substitute_under (f : κ × Fin H → Jets ι H) (x : ι × Fin H → ℂ)
    (P : Jets (Letter m κ) H) :
    substitute m x (aeval (under m f) P) =
      substitute m (fun i => eval x (f i)) P := by
  have he : (substitute m x).comp (aeval (under m f)) =
      substitute m (fun i => eval x (f i)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|e|i,a⟩
    · simp [under,substitute]
    · simp [under,substitute]
    · rw [AlgHom.comp_apply,aeval_X,under,Sum.elim_inr,Sum.elim_inr,substitute_free]
      simp [substitute]
  exact DFunLike.congr_fun he P

variable [Fintype ι] [Fintype σ]

def shifted (μ : Mom H) (a : Fin H) : Jets ι H := total a + MvPolynomial.C (μ a)

def relations (ι : Type) [Fintype ι] (μ : Mom H) : Ideal (Jets ι H) :=
  Ideal.span (Set.range (shifted μ))

theorem images_total (μ : σ → Mom H) (a : Fin H) :
    aeval (images (ι := ι) μ) (total a) = shifted (∑ s, μ s) a := by
  simp [total,shifted,Fintype.sum_sum_type,images,Finset.sum_apply]

theorem images_mem (μ : σ → Mom H) {P : Jets (ι ⊕ σ) H} (hp : P ∈ totals _ H) :
    aeval (images μ) P ∈ relations ι (∑ s, μ s) := by
  have h : totals (ι ⊕ σ) H ≤
      Ideal.comap (aeval (images (ι := ι) μ)) (relations ι (∑ s, μ s)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap,images_total]
    exact Ideal.subset_span (Set.mem_range_self a)
  exact h hp

theorem images_vertex (r : ι → Fin n) (μ : Fin n → Mom H) (v : Fin n) (a : Fin H) :
    aeval (images μ) (jetAt (Sum.elim r id) v a) =
      jetAt r v a + MvPolynomial.C (μ v a) := by
  rw [jetAt,Fintype.sum_sum_type,map_add,map_sum,jetAt]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r i = v <;> simp [hi,images]
  · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · simp [images]
    · intro i _ hi
      simp [hi]

end HTProof.Pairing.Lambda
end
