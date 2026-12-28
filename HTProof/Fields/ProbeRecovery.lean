module

public import HTProof.Fields.ProbeOrbit

/-!
# Reconstruction for a word

Layer F, F3. The sign from the change of variables in the word
cancels the sign in the probe polynomial. Sum over distinct label
lists and divide by the number of permutations. This counts each
bijection exactly once, regardless of multiplicities of labels.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Koszul Operator Graph MvPolynomial
open scoped Classical

variable {ι : Type} {k n H T : ℕ}

variable (G : PairingData ι H T) (b : Fin n → ι) (P : Jets (Fin n) H)

def lists : Finset (Fin n → ι) :=
  Finset.univ.image fun π : Equiv.Perm (Fin n) => b ∘ π.symm

theorem match_iff (a : Fin n → ι) (π : Equiv.Perm (Fin n)) :
    b = a ∘ π ↔ a = b ∘ π.symm := by
  constructor
  · intro h
    ext i
    simp [h]
  · intro h
    ext i
    simp [h]

theorem orbit_outside {a : Fin n → ι} (ha : a ∉ lists b) : orbit G.odd b P a = 0 := by
  refine orbit_zero _ _ _ _ fun π h => ha ?_
  exact Finset.mem_image.mpr ⟨π,Finset.mem_univ _,((match_iff b a π).mp h).symm⟩

def restore (a : Fin n → ι) : Jets (Fin n) H →ₗ[ℂ] In G.odd H :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • (G.realizeClass a).comp (jetClass _ _)

private theorem letter_move (a : Fin n → ι) (π : Equiv.Perm (Fin n)) (hb : b = a ∘ π) :
    G.realizeClass a (jetClass _ _
      (letterSign (oddPlaces G.odd b) π • rename (Prod.map π id) P)) =
      G.realizeClass b (jetClass _ _ P) := by
  have hj : ∀ i, (G.fields.letters a).jet (π i) = (G.fields.letters b).jet i := by
    intro i
    rw [hb]
    rfl
  rw [G.realizeClass_apply,G.realizeClass_apply,map_smul,
    Letters.realize_move (G.fields.super_letters b) π hj,smul_smul]
  rw [show oddPlaces G.fields.odd b = oddPlaces G.odd b from rfl,letterSign_sq,one_smul]

theorem recover_word :
    ∑ a ∈ lists b, restore G a (orbit G.odd b P a) = G.realizeClass b (jetClass _ _ P) := by
  simp only [restore,LinearMap.smul_apply,LinearMap.comp_apply,orbit,map_sum,← Finset.smul_sum]
  rw [Finset.sum_comm]
  have h (π : Equiv.Perm (Fin n)) :
      ∑ a ∈ lists b, G.realizeClass a (jetClass _ _ (if b = a ∘ π then
        letterSign (oddPlaces G.odd b) π • rename (Prod.map π id) P else 0)) =
        G.realizeClass b (jetClass _ _ P) := by
    have hm : b ∘ π.symm ∈ lists b := Finset.mem_image.mpr ⟨π,Finset.mem_univ _,rfl⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · have he := (match_iff b _ π).mpr rfl
      rw [ite_eq_left he,letter_move G b P _ π he]
    · intro a _ ha
      rw [ite_eq_right (mt (match_iff b a π).mp ha),map_zero,map_zero]
  simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

end HTProof.Pairing.Probe
end
