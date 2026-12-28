module

public import HTProof.Fields.BracketParity
public import HTProof.Fields.OutputParity
public import HTProof.Fields.FiniteEta

/-!
# The homogeneous coupling space inside In ⊗ R

Layer F, statement F2. Impose both ideal membership and total
parity on the tensor itself. So a coupling is an interaction with
coefficients in the ideal and with the given total parity
(`couplings`). Field reflection acts on the space `In` of interactions,
in which total derivatives and constants are zero. The coefficient
action is an algebra map τ, typically the parity involution on the
parameter algebra.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {R ι : Type} [Ring R] [Algebra ℂ R] {n l H T : ℕ} (τ : R →ₐ[ℂ] R)

theorem Koszul.reflect_collect (f t : Fin n → ℕ) (r : Fin n → R)
    (ht : ∀ i, τ (r i) = (-1 : ℂ)^t i • r i) :
    τ (collect f t r Finset.univ) = (-1 : ℂ)^(∑ i, t i) • collect f t r Finset.univ := by
  have aux (L : List (Fin n)) :
      τ (L.map r).prod = (L.map (fun i => (-1 : ℂ)^t i)).prod • (L.map r).prod := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,ht,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
      rw [mul_comm]
  rw [collect,map_smul,aux,indices_prod,Finset.prod_pow_eq_pow_sum,smul_comm]

namespace Operator

/-- The elements of `In ⊗ R` with coefficients in the ideal `I` and of total parity `d`, of the
letters and the coefficients together. -/
def couplings (odd : ι → Bool) (H : ℕ) (I : Ideal R) (d : ℕ) :
    Submodule ℂ (In odd H ⊗[ℂ] R) :=
  LinearMap.range ((I.restrictScalars ℂ).subtype.lTensor (In odd H)) ⊓
    LinearMap.ker (TensorProduct.map (reflectIn odd H) τ.toLinearMap -
      (-1 : ℂ)^d • LinearMap.id)

variable (G : PairingData ι H T) (I : Ideal R)

theorem PairingData.class_mem (a : Fin l → ι) (P : JetClass l H) (r : R) (d t : ℕ)
    (hr : r ∈ I) (ht : τ r = (-1 : ℂ)^t • r)
    (hp : (-1 : ℂ)^((oddPlaces G.odd a).card+t) = (-1 : ℂ)^d) :
    G.realizeClass a P ⊗ₜ[ℂ] r ∈ couplings τ G.odd H I d := by
  rw [couplings,Submodule.mem_inf]
  constructor
  · refine ⟨G.realizeClass a P ⊗ₜ[ℂ] (⟨r,hr⟩ : I.restrictScalars ℂ),?_⟩
    rw [LinearMap.lTensor_tmul]
    rfl
  · rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      TensorProduct.map_tmul,G.reflect_class,AlgHom.toLinearMap_apply,ht,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,← pow_add,hp,sub_self]

namespace PairingData

variable {w : Fin l → Fin (n+1)} (a : Fin l → ι) (t : Fin (n+1) → ℕ)
  (r : Fin (n+1) → R) (h : R) (hd : 0 < H+T)

include hd in
theorem output_parity (p : Matching w) (P : Jets (Fin l) H)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hn : G.output a 1 p P ≠ 0) :
    (-1 : ℂ)^((oddPlaces G.odd (a ∘ freeLabel p)).card + ∑ i, t i) = (-1 : ℂ)^(H+T+1) := by
  obtain ⟨hL,he⟩ := G.output_support _ p P hn
  have hv := total_pow Finset.univ hp
  rw [pow_add,← field_pow,Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,free_odd_pow _ _ he,laman_degree _ hd hL,
    pow_add,mul_assoc] at hv
  have hf : oddPlaces G.odd (a ∘ freeLabel p) =
      freeOdd p (oddPlaces G.odd a) := G.fields.free_odd a p
  rw [hf,pow_add]
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hv

theorem gradedBracket_mem (hw : Monotone w) (P : Jets (Fin l) H)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : ∀ i, r i ∈ I) (he : τ h = h) (ht : ∀ i, τ (r i) = (-1 : ℂ)^t i • r i) :
    G.gradedBracket (count (oddPlaces G.odd a) w) t r h hw hd (inputWord G.odd w a P) ∈
      couplings τ G.odd H (I^(n+1)) (H+T+1) := by
  rw [gradedBracket_word]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [gradedOutput,loopOutput,times_tmul,LinearMap.rTensor_tmul]
  by_cases hn : G.output a 1 p P = 0
  · simp [hn]
  apply G.class_mem τ _ _ _ _ _ (∑ i, t i)
  · exact Ideal.mul_mem_left _ _ (collect_mem _ _ _ hr)
  · rw [map_mul,map_pow,he,reflect_collect _ _ _ _ ht,mul_smul_comm]
  · exact G.output_parity a t hd p P hp hn

end PairingData
end Operator
end HTProof.Pairing
end
