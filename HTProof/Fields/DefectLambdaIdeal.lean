module

public import HTProof.Fields.DefectLambdaDetect
public import HTProof.Fields.DefectLastRule
public import HTProof.Fields.SpectatorJets

/-!
# The ideal of shifted tangential totals

Section 7, F3. Reassemble finitely many normal coefficients.
The normal powers are unconstrained in this quotient.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

def gen (r : ℕ) (ν : Lambda.Mom h) (a : Fin h) : Jets (Fin n) (h+r) :=
  total (Fin.castAdd r a) + MvPolynomial.C (ν a)

def ideal (n r : ℕ) (ν : Lambda.Mom h) : Ideal (Jets (Fin n) (h+r)) :=
  Ideal.span (Set.range (gen r ν))

theorem gen_mem (ν : Lambda.Mom h) (a : Fin h) :
    gen r ν a ∈ ideal n r ν :=
  Ideal.subset_span (Set.mem_range_self a)

theorem gen_zero (a : Fin h) :
    (gen r (0 : Lambda.Mom h) a : Jets (Fin n) (h+r)) = total (Fin.castAdd r a) := by
  simp [gen]

def assemble (b : Fin n → Fin r → ℕ) (h : ℕ) :=
  Marked.liftJets h (fun i => ((), b i))

theorem assemble_part (d : Fin n × Fin (h+r) →₀ ℕ) :
    assemble (normalIndex d) h (monomial (tangentIndex d) 1) = monomial d 1 := by
  rw [assemble,← tensor_separate,Marked.lift_tensor,← tensor_separate]
  congr 1
  funext i
  unfold separate Marked.normalMonomial
  rw [Fin.prod_univ_add,map_prod]
  simp only [map_pow,rename_X]
  rfl

theorem reassemble (P : Jets (Fin n) (h+r)) :
    ∃ S : Finset (Fin n → Fin r → ℕ), ∀ Z ⊇ S,
      ∑ b ∈ Z, assemble b h (part b h P) = P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨S,hS⟩ := hp
    obtain ⟨U,hU⟩ := hq
    refine ⟨S ∪ U,fun Z hZ => ?_⟩
    simp only [map_add,Finset.sum_add_distrib,hS Z (Finset.union_subset_iff.mp hZ).1,
      hU Z (Finset.union_subset_iff.mp hZ).2]
  | monomial d c =>
    refine ⟨{normalIndex d},fun Z hZ => ?_⟩
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      Finset.sum_eq_single_of_mem _ (hZ (Finset.mem_singleton_self _))]
    · rw [map_smul,part_monomial,ite_eq_left rfl,map_smul,assemble_part]
    · intro b _ hb
      rw [map_smul,part_monomial,ite_eq_right hb,smul_zero,map_zero]

theorem assemble_mem (b : Fin n → Fin r → ℕ) {P : Jets (Fin n) h}
    (hp : P ∈ totals (Fin n) h) : assemble b h P ∈ ideal n r (0 : Lambda.Mom h) := by
  suffices ∀ Q, assemble b h (P * Q) ∈ ideal n r (0 : Lambda.Mom h) by simpa using this 1
  change P ∈ Submodule.span (Jets (Fin n) h) (Set.range total) at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨a,rfl⟩ := hp
    intro Q
    rw [assemble,Marked.lift_total,← gen_zero]
    exact Ideal.mul_mem_right _ _ (gen_mem _ _)
  | zero => intro Q; simp
  | add P Q _ _ hp hq =>
    intro U
    rw [add_mul,map_add]
    exact Ideal.add_mem _ (hp U) (hq U)
  | smul c P _ hp =>
    intro Q
    rw [smul_eq_mul,mul_comm c, mul_assoc]
    exact hp _

theorem action_kernel (v : Fin n) (P : Jets (Fin n) (h+r))
    (he : ∀ a : Probe n h t r s, Graph.Defect.action a P = 0) :
    P ∈ ideal n r (0 : Lambda.Mom h) := by
  obtain ⟨S,hS⟩ := reassemble P
  rw [← hS S (Finset.Subset.refl S)]
  exact Ideal.sum_mem _ fun b _ => assemble_mem b (part_mem b v P he)

end HTProof.Pairing.Defect.Momentum
end
