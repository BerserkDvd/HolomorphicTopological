module

public import HTProof.Fields.TaylorCuts

/-!
# Summing all pairs of arities

Layer D, statement D1. The inner arity starts at two and the
number of ordinary outer inputs starts at one. Sum the diagonal
identities by total arity and retain exactly this finite rectangle.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Taylor

open scoped Classical

variable {β M : Type} [Fintype β] [AddCommGroup M] [Module ℂ M]

def allowed (b i j : ℕ) : Prop := 1 ≤ i ∧ i < b ∧ 2 ≤ j ∧ j < b

def truncate (K : Family β M) (b : ℕ) : Family β M :=
  fun i j e g => if allowed b i j then K i j e g else 0

theorem weight_truncate (K : Family β M) (b i j : ℕ) :
    weight (truncate K b) i j = if allowed b i j then weight K i j else 0 := by
  by_cases h : allowed b i j <;> simp [weight,total,truncate,h]

def triangle (b : ℕ) : Finset ((_:ℕ) × ℕ) :=
  (Finset.range (2*b+1)).sigma fun n => Finset.range (n+1)

theorem unpolarize (K : Family β M) (b : ℕ)
    (hc : ∀ n (e : Fin n → β), ∑ B, cutValue (truncate K b) e B = 0) :
    ∑ i ∈ Finset.range (b-1), ∑ j ∈ Finset.range (b-2), weight K (i+1) (j+2) = 0 := by
  have h : ∑ p ∈ triangle b, weight (truncate K b) (p.1-p.2) p.2 = 0 := by
    rw [triangle,Finset.sum_sigma]
    exact Finset.sum_eq_zero fun n _ => diagonal_sum _ (hc n)
  simp_rw [weight_truncate] at h
  rw [← Finset.sum_filter] at h
  rw [← Finset.sum_product _ _ (fun p => weight K (p.1+1) (p.2+2)),← h]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+1+(p.2+2),p.2+2⟩)
    (fun p _ => (p.1-p.2-1,p.2-2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [Finset.mem_product,Finset.mem_range] at hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_sigma.mpr
      simp only [Finset.mem_range]
      omega
    · change allowed b (i+1+(j+2)-(j+2)) (j+2)
      unfold allowed
      omega
  · rintro ⟨n,j⟩ hp
    have hq := (Finset.mem_filter.mp hp).2
    change allowed b (n-j) j at hq
    unfold allowed at hq
    simp only [Finset.mem_product,Finset.mem_range]
    omega
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨n,j⟩ hp
    have hq := (Finset.mem_filter.mp hp).2
    change allowed b (n-j) j at hq
    unfold allowed at hq
    change Sigma.mk (β := fun _ : ℕ => ℕ) (n-j-1+1+(j-2+2)) (j-2+2) = ⟨n,j⟩
    rw [show n-j-1+1+(j-2+2) = n by omega,show j-2+2 = j by omega]
  · intro p _
    simp

end HTProof.Pairing.Taylor
end
