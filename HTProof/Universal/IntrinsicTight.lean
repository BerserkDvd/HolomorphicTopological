module

public import HTProof.Universal.IntrinsicProjective

/-!
# The plane-wave integral vanishes unless `τ(Γ) = 0`

Layer U, for statements U2 and U6 of `SPEC.md` with a defect (section 7).

The integral over the positions of the tangential graph is a form in the Schwinger times whose
degree is the number of its one-forms minus the number of the directions of its positions. The same
is true for the normal graph, whose edges are the bulk edges. The density on a face contains all
time differentials but one. So if `planeWeight` is not zero, the numbers of vertices and edges
satisfy an equation (`total`). For a graph with a vertex on the defect, in which the defect edges
are all edges between vertices on the defect, this equation is `τ(Γ) = 0` (`tight`). No condition
for convergence is needed.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann MeasureTheory
variable {b k l p : ℕ} (A : Graph (n+1) (m+1)) (B : Graph (p+1) b)
  (j : Fin b ↪ Fin (m+1)) (t s : ℕ)
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin b × Fin r)
  (hg : A.Connected) (hb : B.Connected)

private theorem card (S K : Finset (Fin (m+1))) (U : Finset (Fin b))
    (hn : coeff S (monomial K * Grassmann.ext j (monomial U)) ≠ 0) :
    K.card + U.card = S.card := by
  have hx := coeff_scale (fun _ => 2) S (monomial K * Grassmann.ext j (monomial U))
  rw [map_mul,scale_ext j.injective,scale_monomial,scale_monomial,map_smul,
    smul_mul_smul_comm,map_smul,smul_eq_mul] at hx
  simp only [Function.comp_apply,Finset.prod_const,← pow_add] at hx
  have he := mul_right_cancel₀ hn hx
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast he)

/-- If the plane-wave integral of a tangential graph with `n + 1` vertices and `m + 1` edges and a
normal graph with `p + 1` vertices and `b` edges is not zero, the number of the time differentials
on a face is the total degree of the two integrals over the positions. -/
theorem total (lam : Fin n → Fin h → ℂ) (mu : Fin p → Fin r → ℂ)
    (z : Fin (m+1) → Fin h → ℂ) (w : Fin b → Fin r → ℂ)
    (hn : planeWeight A B j lam mu z w q u t s ≠ 0) :
    m + (h+t)*n + (r+s)*p = (h+t)*(m+1) + (r+s)*b := by
  by_contra hne
  apply hn
  apply Finset.sum_eq_zero
  intro e _
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let y := faceTimes e x
  have hy : ∀ i, 0 < y i := faceTimes_pos e hx
  have hv : ∀ i, 0 < (y ∘ j) i := fun i => hy _
  have hex {a : ℕ} (v : Grassmann (Fin a)) : v = ∑ I, coeff I v • monomial I :=
    (monomial.sum_repr v).symm
  rw [faceDensity,omega,coeff_univ_θ_mul,hex (A.omegaD t lam z q y),
    hex (B.omegaD s mu w u (y ∘ j)),map_sum]
  apply mul_eq_zero_of_right
  rw [Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun K _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun U _ => ?_
  rw [map_smul,smul_mul_smul_comm,map_smul,smul_eq_mul]
  by_cases ha : K.card + (h+t)*n = (h+t)*(m+1)
  · by_cases hb : U.card + (r+s)*p = (r+s)*b
    · refine mul_eq_zero_of_right _ (by_contra fun hf => ?_)
      have h := card j _ _ _ hf
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,Nat.add_sub_cancel] at h
      omega
    · rw [B.omegaD_degree s mu w u hv U hb,mul_zero,zero_mul]
  · rw [A.omegaD_degree t lam z q hy K ha,zero_mul,zero_mul]

/-- **The plane-wave integral of a graph with a vertex on the defect is zero unless `τ(Γ) = 0`.**
The defect edges are all edges between vertices on the defect. -/
theorem tight {D : Finset (Fin (n+1))} (hd : D.Nonempty)
    (v : Fin l → Fin (A.edgeSet D)ᶜ.card × Fin r)
    (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
    (z : Fin (m+1) → Fin h → ℂ) (w : Fin (A.edgeSet D)ᶜ.card → Fin r → ℂ)
    (hn : planeWeight A (A.contract D) (clocks D A) lam mu z w q v t s ≠ 0) :
    tau D A (A.edgeSet D) Finset.univ h t r s = 0 := by
  have hh := total A (A.contract D) (clocks D A) t s q v lam mu z w hn
  have hc := Finset.card_add_card_compl (A.edgeSet D)
  rw [Fintype.card_fin] at hc
  have hu : A.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeList]
  rw [tau,tau_full hd,hu,Finset.univ_inter]
  zify at hh hc
  push_cast
  linear_combination hh + (r+s : ℤ) * hc

end HTProof.Graph.Defect.Intrinsic
end
