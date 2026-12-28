module

public import HTProof.Fields.WordSpan
public import HTProof.Fields.EtaTarget

/-!
# Finite homogeneous presentations

Layer F, statement F2. The span of tensors of words and homogeneous
coefficients of prescribed total parity is contained in the coupling
space. Addition uses disjoint index sets, so different presentations
may use different numbers of terms.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)
  (τ : R →ₐ[ℂ] R) (I : Ideal R) (d : ℕ)

def Presented (g : In G.odd H ⊗[ℂ] R) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R),
    (∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^d) ∧
    (∀ i, c i ∈ I) ∧ (∀ i, τ (c i) = (-1 : ℂ)^v i • c i) ∧ G.present X c = g

theorem presented_zero : G.Presented τ I d 0 := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,
    fun i => i.elim,fun i => i.elim,fun i => i.elim,?_⟩
  simp [present]

theorem presented_single (x : JetWord ι H) (t : ℕ) (r : R)
    (hp : (-1 : ℂ)^(degree G.odd x + t) = (-1 : ℂ)^d)
    (hr : r ∈ I) (ht : τ r = (-1 : ℂ)^t • r) :
    G.Presented τ I d (G.wordClass x ⊗ₜ[ℂ] r) := by
  refine ⟨Unit,inferInstance,fun _ => x,fun _ => t,fun _ => r,fun _ => hp,fun _ => hr,
    fun _ => ht,?_⟩
  simp [present,wordClass]

theorem presented_add {g g' : In G.odd H ⊗[ℂ] R} (hg : G.Presented τ I d g)
    (hg' : G.Presented τ I d g') : G.Presented τ I d (g+g') := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,rfl⟩ := hg
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,rfl⟩ := hg'
  refine ⟨β ⊕ γ,inferInstance,Sum.elim X Y,Sum.elim v u,Sum.elim c r,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hp i
    · exact hq j
  · rintro (i|j)
    · exact hc i
    · exact hr j
  · rintro (i|j)
    · exact ht i
    · exact hs j
  · rw [present,Fintype.sum_sum_type]
    rfl

theorem presented_smul (s : ℂ) {g : In G.odd H ⊗[ℂ] R} (hg : G.Presented τ I d g) :
    G.Presented τ I d (s • g) := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,rfl⟩ := hg
  refine ⟨β,inferInstance,X,v,fun i => s • c i,hp,?_,?_,?_⟩
  · intro i
    change s • c i ∈ I
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hc i)
  · intro i
    rw [map_smul,ht,smul_comm]
  · rw [present,present,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => TensorProduct.tmul_smul _ _ _

theorem presented_mem {g : In G.odd H ⊗[ℂ] R} (hg : G.Presented τ I d g) :
    g ∈ couplings τ G.odd H I d := by
  obtain ⟨β,_,X,v,c,hp,hc,ht,rfl⟩ := hg
  exact Submodule.sum_mem _ fun i _ => G.class_mem τ I _ _ _ d (v i) (hc i) (ht i) (hp i)

end HTProof.Pairing.Operator.PairingData
end
