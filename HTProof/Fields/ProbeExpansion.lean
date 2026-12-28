module

public import HTProof.Fields.ProbeRecovery

/-!
# Finite probe expansions

Layer F, F3. An expansion associates a jet polynomial to each
nonempty list of labels, with finite support even for infinitely
many labels. Conserved momenta see its evaluations and the
interaction is the sum of its normalized realizations.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Koszul Operator Graph MvPolynomial
open scoped Classical

variable {ι : Type} {k n H T : ℕ}

open JetWord

abbrev Key (ι : Type) := Σ n : ℕ, Fin (n+1) → ι

abbrev Family (ι : Type) (H : ℕ) := ∀ i : Key ι, Jets (Fin (i.1+1)) H

variable (G : PairingData ι H T)

def sample (i : Key ι) (p : Fin (i.1+1) × Fin H → ℂ) : In G.odd H →ₗ[ℂ] ℂ :=
  let D := detector G.odd i.2 H T
  (probeMass H T * D.c)⁻¹ • (Grassmann.coeff D.K).comp (G.integratedClass (field G.odd i.2 T p))

/-- The samples with another number of letters are zero on the class of a jet polynomial. -/
theorem sample_length (b : Fin k → ι) (a : Fin (n+1) → ι) (hk : 0 < k) (hn : n+1 ≠ k)
    (P : Jets (Fin k) H) (p : Fin (n+1) × Fin H → ℂ) :
    sample G ⟨n,a⟩ p (G.realizeClass b (jetClass _ _ P)) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial m z =>
    rw [show monomial m z = z • tensorJets (separate m) by
      rw [tensor_separate,smul_monomial,smul_eq_mul,mul_one],map_smul,map_smul,map_smul]
    refine smul_eq_zero_of_right _ ?_
    change sample G ⟨n,a⟩ p (G.wordClass ⟨k,hk,b,separate m⟩) = 0
    simp only [sample,LinearMap.smul_apply,LinearMap.comp_apply,G.integratedClass_word,
      TestField.integrateWord_eq,(detector G.odd a H T).wrong_length p b hn.symm,smul_zero]
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ,add_zero]

def Expansion (x : In G.odd H) (A : Finset (Key ι)) (U : Family ι H) : Prop :=
  (∀ i ∉ A, U i = 0) ∧
  (∀ i p, Conserved p → sample G i p x = eval p (U i)) ∧
  ∑ i ∈ A, restore G i.2 (U i) = x

def atLength (k : ℕ) (u : (Fin (k+1) → ι) → Jets (Fin (k+1)) H) : Family ι H := by
  rintro ⟨n,a⟩
  exact if e : n = k then by subst n; exact u a else 0

theorem atLength_apply (u : (Fin (k+1) → ι) → Jets (Fin (k+1)) H) (a : Fin (k+1) → ι) :
    atLength k u ⟨k,a⟩ = u a := by simp [atLength]

theorem atLength_ne (u : (Fin (k+1) → ι) → Jets (Fin (k+1)) H) (a : Fin (n+1) → ι)
    (hn : n ≠ k) : atLength k u ⟨n,a⟩ = 0 := by simp [atLength,hn]

theorem expand_word (b : Fin (k+1) → ι) (u : Fin (k+1) → MvPolynomial (Fin H) ℂ) :
    Expansion G (G.wordClass ⟨k+1,Nat.succ_pos _,b,u⟩) ((lists b).image (Sigma.mk k))
      (atLength k (orbit G.odd b (tensorJets u))) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨n,a⟩ ha
    by_cases hn : n = k
    · subst n
      rw [atLength_apply]
      exact orbit_outside G b _ (fun h => ha (Finset.mem_image.mpr ⟨a,h,rfl⟩))
    · exact atLength_ne _ _ hn
  · rintro ⟨n,a⟩ p hp
    by_cases hn : n = k
    · subst n
      simp only [sample,LinearMap.smul_apply,LinearMap.comp_apply,
        G.integratedClass_word,TestField.integrateWord_eq,smul_eq_mul]
      rw [atLength_apply,(detector G.odd a H T).integrate_orbit p b _ hp,
        inv_mul_cancel_left₀ (mul_ne_zero (probeMass_ne _ _) (detector G.odd a H T).ne)]
    · rw [atLength_ne _ a hn,map_zero]
      exact sample_length G b a k.succ_pos (mt Nat.succ.inj hn) _ p
  · rw [Finset.sum_image]
    · simp only [atLength_apply]
      exact recover_word G b (tensorJets u)
    · intro a _ c _ h
      exact eq_of_heq (Sigma.mk.inj h).2

section

variable {G} {x y : In G.odd H} {A B : Finset (Key ι)} {U V : Family ι H}

theorem Expansion.enlarge (h : Expansion G x A U) (ha : A ⊆ B) :
    ∑ i ∈ B, restore G i.2 (U i) = x := by
  refine Eq.trans (Finset.sum_subset ha ?_).symm h.2.2
  intro i _ hi
  rw [h.1 i hi,map_zero]

theorem Expansion.add (h : Expansion G x A U) (h' : Expansion G y B V) :
    Expansion G (x+y) (A ∪ B) (U+V) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [Finset.mem_union,not_or] at hi
    rw [Pi.add_apply,h.1 i hi.1,h'.1 i hi.2,add_zero]
  · intro i p hp
    rw [map_add,h.2.1 i p hp,h'.2.1 i p hp,Pi.add_apply,map_add]
  · simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
    rw [h.enlarge Finset.subset_union_left,h'.enlarge Finset.subset_union_right]

theorem Expansion.smul (h : Expansion G x A U) (c : ℂ) :
    Expansion G (c • x) A (c • U) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [Pi.smul_apply,h.1 i hi,smul_zero]
  · intro i p hp
    rw [map_smul,h.2.1 i p hp,Pi.smul_apply,smul_eq_C_mul,map_mul,eval_C,smul_eq_mul]
  · simp only [Pi.smul_apply,map_smul,← Finset.smul_sum,h.2.2]

end

theorem expansion (x : In G.odd H) : ∃ A U, Expansion G x A U := by
  refine G.wordClass_induction (fun y => ∃ A U, Expansion G y A U) ?_ ?_ ?_ ?_ x
  · exact ⟨∅,0,fun _ _ => rfl,fun _ _ _ => by simp,Finset.sum_empty⟩
  · rintro ⟨(_|k),hk,b,u⟩
    · exact (Nat.lt_irrefl _ hk).elim
    · exact ⟨_,_,expand_word G b u⟩
  · rintro x y ⟨A,U,h⟩ ⟨B,V,h'⟩
    exact ⟨_,_,h.add h'⟩
  · rintro c x ⟨A,U,h⟩
    exact ⟨_,_,h.smul c⟩

end HTProof.Pairing.Probe
end
