module

public import HTProof.Universal.IntrinsicPlaneRank

/-!
# Projective plane-wave weights with intrinsic propagators

Section 7, U6. The tangent plane wave has one translation mode
removed. The normal graph is rooted at the collapsed defect and
carries momenta only at unconfined vertices. Its time differentials
are included in the original edge order before taking the wedge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann MeasureTheory
variable {b k l c d p : ℕ} {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {j : Fin (b+1) ↪ Fin (m+1)}

private theorem overlap (S K : Finset (Fin (m+1))) (U : Finset (Fin (b+1)))
    (hn : ¬ Disjoint K (U.map j)) :
    coeff S (monomial K * Grassmann.ext j (monomial U)) = 0 := by
  obtain ⟨i,hk,hu⟩ := Finset.not_disjoint_iff.mp hn
  have hh : i ∈ U.image j := by simpa using hu
  let w := fun a => if a = i then (2 : ℂ) else 1
  have hx := coeff_scale w S (monomial K * Grassmann.ext j (monomial U))
  rw [map_mul,scale_ext j.injective,scale_monomial,scale_monomial,map_smul,
    smul_mul_smul_comm,map_smul,smul_eq_mul] at hx
  simp only [Function.comp_apply] at hx
  rw [← Finset.prod_image j.injective.injOn (f := w)] at hx
  simp only [w,Finset.prod_ite_eq',hk,hh,↓reduceIte] at hx
  split at hx
  · linear_combination hx / 2
  · linear_combination hx / 3

theorem wedge {F : TimeForm (m+1)} {V : TimeForm (b+1)}
    (hf : Controlled A d F) (hv : Controlled B c V)
    (hr : Rank A B j d c) (S : Finset (Fin (m+1))) :
    Majorized (fun x => coeff S (F x * Grassmann.ext j (V (x ∘ j)))) := by
  have hex {a : ℕ} (x : Grassmann (Fin a)) : x = ∑ I, coeff I x • monomial I :=
    (monomial.sum_repr x).symm
  have he : (fun x => coeff S (F x * Grassmann.ext j (V (x ∘ j)))) =
      fun x => ∑ K, ∑ U, coeff S (monomial K * Grassmann.ext j (monomial U)) *
        (coeff K (F x) * coeff U (V (x ∘ j))) := by
    funext x
    conv_lhs => rw [hex (F x),hex (V (x ∘ j))]
    simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_smul_comm,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  apply Majorized.sum
  intro K
  apply Majorized.sum
  intro U
  by_cases hj : Disjoint K (U.map j)
  · exact (pair hr hj hf hv).const_mul _
  · simp only [overlap S K U hj,zero_mul]
    exact ⟨fun _ _ => continuousAt_const,0,le_rfl,fun _ _ _ => by simp⟩

variable (A' : Graph (n+1) (m+1)) (B' : Graph (p+1) b) (i : Fin b ↪ Fin (m+1))
  (lam : Fin n → Fin h → ℂ) (mu : Fin p → Fin r → ℂ)
  (z : Fin (m+1) → Fin h → ℂ) (w : Fin b → Fin r → ℂ)
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin b × Fin r)

def omega (t s : ℕ) : TimeForm (m+1) :=
  fun x => A'.omegaD t lam z q x * Grassmann.ext i (B'.omegaD s mu w u (x ∘ i))

def faceDensity (t s : ℕ) (e : Fin (m+1)) (x : Times m) : ℂ :=
  coeff Finset.univ (θ e * omega A' B' i lam mu z w q u t s (faceTimes e x))

def planeWeight (t s : ℕ) : ℂ :=
  ∑ e, ∫ x in timeCube m, faceDensity A' B' i lam mu z w q u t s e x

theorem u6 (hg : A'.Connected) (hb : B'.Connected) (hp : 0 < b)
    (hr : Rank A' B' i (h+t) (r+s)) (e : Fin (m+1)) :
    IntegrableOn (faceDensity A' B' i lam mu z w q u t s e) (timeCube m) volume := by
  cases b with
  | zero => omega
  | succ b =>
    have ha := wedge (plane (T := t) hg lam z q) (plane (T := s) hb mu w u) hr
      (Finset.univ.erase e)
    unfold faceDensity
    conv =>
      arg 1
      ext x
      rw [coeff_univ_θ_mul]
    exact (ha.face e).const_mul _

end HTProof.Graph.Defect.Intrinsic
end
