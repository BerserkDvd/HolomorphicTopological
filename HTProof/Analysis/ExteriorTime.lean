module

public import HTProof.Analysis.PermSign
public import HTProof.Analysis.CoeffHomogeneous

/-!
# Extracting one exterior generator from an ordered product

Layer A for U8. The coefficient is taken with the new
generator on the left. Moving it to the right is recorded explicitly.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

open scoped Classical


variable {I J M : Type} [LinearOrder M]

theorem pass_list {A : Type} [Ring A] [Algebra ℂ A] (X : A) (f : I → A)
    (s : ℂ) (l : List I) (h : ∀ i ∈ l, X * f i = s • (f i * X)) :
    X * (l.map f).prod = s ^ l.length • ((l.map f).prod * X) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [← mul_assoc,h i List.mem_cons_self,smul_mul_assoc,mul_assoc,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj)),mul_smul_comm,smul_smul,pow_succ',mul_assoc]

def timeCoeff (V : I → Grassmann J) (c : I → ℂ) : List I → Grassmann J
  | [] => 0
  | i :: l => c i • (l.map V).prod - V i * timeCoeff V c l

variable (φ : Grassmann J →ₐ[ℂ] Grassmann M)
  (V : I → Grassmann J) (c : I → ℂ) (w : M)
  (hv : ∀ i, θ w * φ (V i) = -(φ (V i) * θ w))

include hv

theorem timeCoeff_split (l : List I) :
    (l.map fun i => φ (V i) + c i • θ w).prod =
      φ (l.map V).prod + θ w * φ (timeCoeff V c l) := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,timeCoeff,ih,map_mul,map_sub,map_smul]
    rw [add_mul,mul_add,smul_mul_assoc,mul_add,← mul_assoc (θ w) (θ w),
      θ_mul_self,zero_mul,add_zero,mul_sub,mul_smul_comm,← mul_assoc (θ w),hv,
      neg_mul,sub_neg_eq_add,mul_assoc]
    abel

theorem timeCoeff_right (l : List I) :
    θ w * φ (timeCoeff V c l) =
      (-1 : ℂ) ^ (l.length + 1) • (φ (timeCoeff V c l) * θ w) := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    have he : θ w * φ (l.map V).prod = (-1 : ℂ)^l.length • (φ (l.map V).prod * θ w) := by
      rw [map_list_prod,List.map_map]
      exact pass_list _ _ _ _ (fun j _ => by simpa using hv j)
    simp only [timeCoeff,List.length_cons,map_sub,map_smul,map_mul,mul_sub,sub_mul]
    rw [mul_smul_comm,he,← mul_assoc (θ w) (φ (V i)),hv,neg_mul,mul_assoc,ih,
      mul_smul_comm,smul_mul_assoc,mul_assoc,pow_succ,pow_succ]
    simp only [pow_succ,mul_neg_one,neg_neg,neg_smul,smul_add,smul_neg,sub_eq_add_neg,smul_comm (c i)]

end HTProof.Grassmann
end
