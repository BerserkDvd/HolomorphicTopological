module

public import HTProof.Fields.OddShift
public import HTProof.Fields.SingleMark
public import HTProof.Fields.MarkInput
public import HTProof.Fields.CoefficientPermutation

/-!
# The coefficient of a single marked vertex

Layer D, for D3. Do the slot permutation in the extended algebra,
where the marked word has the same total parity as the other
words. At the last slot the right coefficient of θ can be read
off directly. The answer uses only the original parameter ring.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul JetWord OddExtension
open scoped Classical

variable {ι β γ R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ}
  (G : PairingData ι H T) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)

def slotSign (x : Fin (n+1) → JetWord ι H) (i : Fin (n+1)) : ℂ :=
  let π := Equiv.swap i (Fin.last n)
  fieldMove (degree G.odd ∘ x) π * permSign π (H+T)

def lastCoeff (x : Fin n → JetWord ι H) (t : Fin n → ℕ) (a : Fin n → R)
    (y : JetWord ι H) (b : R) : R :=
  interchange (∑ j, t j) (degree G.odd y) •
    (collect (degree G.odd ∘ x) t a Finset.univ * b)

variable (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
  (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j)

include hq hs in
theorem coeff_tagged (e : Fin n → β) (y : γ) :
    (-1 : ℂ)^(H+T+1) • coeff P.parity
      (collect (degree G.odd ∘ (Sum.elim X Y ∘ tagged e y))
        (shiftedDegree v u ∘ tagged e y) (G.extendCoeff P c Y r ∘ tagged e y) Finset.univ) =
      G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y y) (r y) := by
  rw [← Function.comp_assoc,tagged,final_comp,final_comp,final_comp]
  change (-1 : ℂ)^(H+T+1) • coeff P.parity
    (collect (finalWord (degree G.odd ∘ (X ∘ e)) (degree G.odd (Y y)))
      (finalWord (v ∘ e) (u y + 1)) (finalWord (base P.parity ∘ (c ∘ e))
        ((-1 : ℂ)^degree G.odd (Y y) • (gen P.parity * base P.parity (r y)))) _) = _
  rw [collect_final_any,← collect_map,map_smul,coeff_mul,coeff_base,body_base,
    zero_mul,add_zero,map_smul,coeff_mul,coeff_base,body_base,mul_zero,zero_add,
    ← pair_gen,coeff_pair,one_mul,hs,smul_smul _ _ (r y),← pow_add,hq,
    mul_smul_comm,smul_comm,smul_smul ((-1 : ℂ)^(H+T+1)) ((-1 : ℂ)^(H+T+1)),negOne_sq,one_smul,lastCoeff]

include hq hs in
theorem coeff_markAt
    (hp : ∀ j, (-1 : ℂ)^(degree G.odd (X j) + v j) = (-1 : ℂ)^(H+T))
    (ht : ∀ j, P.parity (c j) = (-1 : ℂ)^v j • c j)
    (i : Fin (n+1)) (e : Fin n → β) (y : γ) :
    (-1 : ℂ)^(H+T+1) • coeff P.parity
      (collect (degree G.odd ∘ (Sum.elim X Y ∘ markAt i e y))
        (shiftedDegree v u ∘ markAt i e y) (G.extendCoeff P c Y r ∘ markAt i e y) Finset.univ) =
      G.slotSign (Sum.elim X Y ∘ markAt i e y) i •
        G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y y) (r y) := by
  let a := markAt i e y
  have he := G.extendCoeff_eigen P v c Y u r ht hs
  have h := collect_permute (degree G.odd ∘ (Sum.elim X Y ∘ a)) (shiftedDegree v u ∘ a)
    (G.extendCoeff P c Y r ∘ a) (Equiv.swap i (Fin.last n)) (d := H+T)
    (fun j => G.shift_parity X v Y u hp hq (a j))
    (fun j k => P.extend.graded (p := shiftedDegree v u (a j))
      (q := shiftedDegree v u (a k)) (he (a j)) (he (a k)))
  have ha : a ∘ (Equiv.swap i (Fin.last n)).symm = tagged e y := by
    funext j
    simp [a,markAt]
  rw [Function.comp_assoc,Function.comp_assoc,ha,Function.comp_assoc,ha,
    Function.comp_assoc,ha] at h
  rw [h,map_smul,smul_comm,G.coeff_tagged P X v c Y u r hq hs]
  rfl

end HTProof.Pairing.Operator.PairingData
end
