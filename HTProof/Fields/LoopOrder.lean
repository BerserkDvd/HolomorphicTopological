module

public import HTProof.Fields.BracketLoops
public import HTProof.Fields.PresentedCoupling
public import HTProof.Fields.ScaledPairing

/-!
# The order of the terms of eta with loops

Layer F, for statement F2 of `SPEC.md`, section 4. Let `𝔪` be the ideal of the parameters, and let
the loop parameter `ħ` be in `𝔪^q`. For `q = 0` this is no condition. A term of eta with `b ≥ 1`
loops has `2 + (H+T-1) b` inputs with coefficients in `𝔪` and the factor `ħ^b`, and for `T > 0` the
number `b` is even. So its coefficient is in `𝔪^N`, where `N` is `2 + (H+T-1+q)` for `T = 0` and
`2 + 2 (H+T-1+q)` for `T > 0` (`loopOrder`).

* `eta_loop_order`: the values of eta for the loop parameters `s ħ` and `t ħ`, with complex numbers
  `s` and `t`, differ by an interaction with coefficients in `𝔪^N`.
* `eta_loop_cutoff`: if `𝔪^N = 0`, then eta is the quadratic term without loops.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T q n : ℕ}

omit [Algebra ℂ R] in
private theorem loop_mul_mem {I : Ideal R} {h c : R} (hh : h ∈ I^q)
    (hc : c ∈ I^(n+1)) (b : ℕ) : h^b * c ∈ I^(b*q + (n+1)) := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [pow_succ', mul_assoc, Nat.succ_mul, Nat.add_comm (b*q), Nat.add_assoc,
      Submodule.pow_add _ (by omega : b*q + (n+1) ≠ 0)]
    exact Ideal.mul_mem_mul hh ih

/-- The lowest order in the ideal of the parameters in which terms with loops can occur, if the loop
parameter is in the `q`-th power of the ideal. -/
def loopOrder (H T q : ℕ) : ℕ :=
  2 + (H + T - 1 + q) * (if T = 0 then 1 else 2)

variable (G : PairingData ι H T) (hd : 0 < H+T)

private theorem wordBracket_loop_order (I : Ideal R) {h h' : R} (hh : h ∈ I^q) (hh' : h' ∈ I^q)
    (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
    (hr : ∀ i, r i ∈ I) :
    G.wordBracket hd x t r h - G.wordBracket hd x t r h' ∈
      LinearMap.range (((I ^ loopOrder H T q).restrictScalars ℂ).subtype.lTensor (In G.odd H)) := by
  rw [wordBracket_sum, wordBracket_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p _ => ?_
  let b := loops (n+1) p.val.card
  let A := G.contribution (labels x) (tensorJets (jets x)) p
  let c := collect (degree G.odd ∘ x) t r Finset.univ
  change A ⊗ₜ[ℂ] (h^b * c) - A ⊗ₜ[ℂ] (h'^b * c) ∈ _
  by_cases ha : A = 0
  · rw [ha, zero_tmul, zero_tmul, sub_zero]
    exact Submodule.zero_mem _
  by_cases hb : b = 0
  · rw [hb, pow_zero, pow_zero, sub_self]
    exact Submodule.zero_mem _
  have hmin : (if T = 0 then 1 else 2) ≤ b := by
    split
    · omega
    · rename_i ht
      obtain ⟨k,hk⟩ : Even b := contribution_even_loops ha (by omega)
      omega
  have le : loopOrder H T q ≤ b*q + (n+1) := by
    have he : n+1 = 2 + (H+T-1)*b := contribution_arity ha hd
    unfold loopOrder
    rw [he]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmin) 2).trans (by
      rw [Nat.add_mul, Nat.mul_comm q]; omega)
  have hc : c ∈ I^(n+1) := collect_mem _ _ _ hr
  have hm := Ideal.pow_le_pow_right (I := I) le
  have hsub := sub_mem (hm (loop_mul_mem hh hc b)) (hm (loop_mul_mem hh' hc b))
  rw [← tmul_sub]
  refine ⟨A ⊗ₜ[ℂ] (⟨_, hsub⟩ : (I ^ loopOrder H T q).restrictScalars ℂ), ?_⟩
  rw [LinearMap.lTensor_tmul]
  rfl

variable (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H+T))

/-- **The dependence of eta on the loop parameter.** The values for two multiples of `ħ` are equal
up to terms with coefficients in the power `loopOrder H T q` of the ideal. No equation on the
coupling is assumed. -/
theorem eta_loop_order (hh : P.hbar ∈ P.ideal^q) (s t : ℂ) :
    (G.eta hd hG (P.withLoop s) g).val - (G.eta hd hG (P.withLoop t) g).val ∈
      couplings P.parity G.odd H (P.ideal ^ loopOrder H T q) (H+T+1) := by
  refine ⟨?_, sub_mem (G.eta hd hG (P.withLoop s) g).prop.2
    (G.eta hd hG (P.withLoop t) g).prop.2⟩
  obtain ⟨X⟩ := G.presentation_exists P _ g
  rw [G.eta_eq hd hG (P.withLoop s) g X.word X.parity X.coeff P.nil
        X.degree_eq X.mem X.homogeneous X.presents,
      G.eta_eq hd hG (P.withLoop t) g X.word X.parity X.coeff P.nil
        X.degree_eq X.mem X.homogeneous X.presents,
      finiteEta, finiteEta, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [etaOrder, etaOrder]
  have hm (u : ℂ) : (P.withLoop u).hbar ∈ P.ideal^q :=
    ((P.ideal^q).restrictScalars ℂ).smul_mem u hh
  have hs := Submodule.smul_mem _ ((Nat.factorial (k+2) : ℂ)⁻¹)
    (Submodule.sum_mem _ (t := Finset.univ) fun (e : Fin (k+2) → X.Index) _ =>
      G.wordBracket_loop_order hd P.ideal (hm s) (hm t) (X.word ∘ e)
        (X.parity ∘ e) (X.coeff ∘ e) (fun i => X.mem (e i)))
  rw [Finset.sum_sub_distrib, smul_sub] at hs
  exact hs

/-- **Eta without loops.** If the power `loopOrder H T q` of the ideal is zero, eta is the quadratic
sum over pairs of words of any presentation of the coupling. -/
theorem eta_loop_cutoff (hh : P.hbar ∈ P.ideal^q) (hn : P.ideal ^ loopOrder H T q = ⊥)
    (s : ℂ) (X : G.Presentation P (H+T) g) :
    (G.eta hd hG (P.withLoop s) g).val = (2 : ℂ)⁻¹ • ∑ e : Fin 2 → X.Index,
      G.single (X.word ∘ e) ⊗ₜ[ℂ]
        collect (degree G.odd ∘ X.word ∘ e) (X.parity ∘ e) (X.coeff ∘ e) Finset.univ := by
  have hz := G.eta_loop_order hd hG P g hh s 0
  rw [hn] at hz
  obtain ⟨y, hy⟩ := hz.1
  have he : ((⊥ : Ideal R).restrictScalars ℂ).subtype = 0 := by
    ext i
    exact Ideal.mem_bot.mp i.prop
  rw [he, LinearMap.lTensor_zero, LinearMap.zero_apply] at hy
  rw [sub_eq_zero.mp hy.symm,
    G.eta_eq hd hG (P.withLoop 0) g X.word X.parity X.coeff
      (P.nil_of_le (le_max_left P.bound 3)) X.degree_eq X.mem X.homogeneous X.presents,
    show (P.withLoop 0).hbar = 0 from zero_smul ℂ P.hbar,
    G.finiteEta_classical X.word hd _ _ _ (le_max_right P.bound 3)]

end HTProof.Pairing.Operator.PairingData
end
