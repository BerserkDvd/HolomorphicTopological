module

public import HTProof.Uniform.SingletDefectEta

/-!
# The source of a singlet on a stack of branes

Layer D, the example in statement M8 of `SPEC.md`, section 8. Let `s = φ_i` be a singlet of the bulk, and let `a ≠ o`
be another type of indices. The interaction `[s] ⊗ ν_a z` on the defect is a uniform coupling with singlets for every
parameter `z` with the right parity (`singletSource_mem`). The coefficient `z` need not be nilpotent, for example
`z = 1`, because `s` is a field of the bulk. The constant term of `ν_a z` is zero, so the condition for a single
singlet holds. For `N_a` indices of the type `a`, a stack of `N_a` branes, its value is `κ N_a s ⊗ z`
(`singletSource_ev`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Strings.Lines (sizes)
open scoped Classical

variable {ι ι' C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types ι' C} {R : Type} [Ring R] [Algebra ℂ R] {o : C}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t} {P : Parameters R}

variable (G A) in
/-- **The source `[s] ⊗ ν_a z`** on the defect of the singlet `s = φ_i` of the bulk, for a type `a` of indices and a
parameter `z`. -/
def singletSource (i : ι) (a : C) (z : R) : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
  wordClass _ h (word _ [((.inl (i, 0), 0) : Jet (Label ι ι' r) h)]) ⊗ₜ[ℂ] (MvPolynomial.X (some a) ⊗ₜ[ℂ] z)

variable {i : ι} {a : C} {z : R}

/-- **The source of a singlet is a uniform coupling on the defect.** The coefficient `z` can be any parameter such
that the parities of the field and of `z` add up to `h + t`. -/
theorem singletSource_mem (hs : SingletType q o) (hi : q.src i = o) (ha : a ≠ o) {m : ℕ}
    (hz : P.parity z = (-1 : ℂ) ^ m • z) (hp : (-1 : ℂ) ^ ((G.odd i).toNat + m) = (-1 : ℂ) ^ (h+t)) :
    singletSource G A i a z ∈ singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P
      (fun l => l.isLeft = true) (h+t) := by
  let j : Jet (Label ι ι' r) h := (.inl (i, 0), 0)
  have h1 : wordProduct (letterOdd (theory G.odd A r).odd h) [[j]] = word _ [j] := by
    rw [wordProduct_cons, wordProduct_nil, mul_one]
  refine Submodule.subset_span ⟨[[j]], m, MvPolynomial.X (some a) ⊗ₜ[ℂ] z, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_,
    .inr ?_, ?_, ?_, by rw [h1]; rfl⟩
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact ⟨List.cons_ne_nil _ _, q.src i, rfl, ((hs i).mp hi).trans hi.symm⟩
  · intro w hw _
    rw [List.mem_singleton.mp hw]
    rfl
  · rw [Coeff.atOne_tmul, MvPolynomial.aeval_X, ite_eq_right fun h2 => ha (Option.some_injective _ h2)]
  · intro _ _ _
    rw [Coeff.constant_tmul, MvPolynomial.aeval_X, zero_smul]
  · intro w hw l hl
    rw [List.mem_singleton.mp hw] at hl
    rw [List.mem_singleton.mp hl]
    rfl
  · rw [Coeff.parity_tmul, hz, tmul_smul]
  · rw [← hp]
    refine congrArg (fun k => (-1 : ℂ) ^ (k + m)) ?_
    rw [List.map_singleton, List.sum_singleton, deg_cons, deg_nil, add_zero]
    rfl

/-- **The value of the source of a singlet**: `κ N_a s ⊗ z`. Here `p` is the index of the type `o`, the only one, and
`s` is the only entry of the matrix of the singlet. -/
theorem singletSource_ev (hs : SingletType q o) (hi : q.src i = o) (ha : a ≠ o) {m : ℕ}
    (hz : P.parity z = (-1 : ℂ) ^ m • z) (hp : (-1 : ℂ) ^ ((G.odd i).toNat + m) = (-1 : ℂ) ^ (h+t)) {τ : I → C}
    [Fintype I] (hτ : sizes τ o = 1) {p : I} (h0 : τ p = o) (κ : R) (hκ : P.parity κ = κ) :
    (SingletDefectSpace.ev (⟨singletSource G A i a z, singletSource_mem (q' := q') hs hi ha hz hp⟩ :
      SingletDefectSpace q q' o G A P) τ κ hκ).val = (theory (G.matrices q τ).odd (A.matrices q' τ) r).localClass
        (jet _ (.inl (⟨(i, p, p), h0.trans hi.symm, h0.trans ((hs i).mp hi).symm⟩, 0)) 0) ⊗ₜ[ℂ]
          (κ * (sizes τ a * z)) := by
  let j : Jet (Label ι ι' r) h := (.inl (i, 0), 0)
  let F := theory (G.matrices q τ).odd (A.matrices q' τ) r
  let e : Names (defectTypes q q' r) τ (theory G.odd A r).odd F.odd := Names.defect G A
  have h1 := singletValue_product (o := o) F e (P.evenCentral κ hκ) (sizes τ) [j] (fun j' hj => by
    rw [List.mem_singleton.mp hj]; exact hi) [] (fun w hw => absurd hw List.not_mem_nil) 0 (Finsupp.single a 1)
      (Finsupp.single_eq_of_ne ha.symm) z (by simp)
  have h2 : (block e j).trace = jet F.odd (e.name ⟨(j.1, p, p), h0.trans hi.symm, h0.trans ((hs i).mp hi).symm⟩) 0 := by
    have h3 (p' : I) (hp' : τ p' = o) : p' = p := by
      have h4 := (Nat.card_eq_one_iff_unique.mp hτ).1
      exact congrArg Subtype.val (h4.elim ⟨p', hp'⟩ ⟨p, h0⟩)
    rw [Matrix.trace, Finset.sum_eq_single p (fun p' _ hp' => ?_) fun hp' => absurd (Finset.mem_univ p) hp']
    · exact block_typed e _
    · exact block_zero e fun h4 => hp' (h3 p' (h4.1.trans hi))
  have h3 : wordProduct (letterOdd (theory G.odd A r).odd h) ([j].map (fun j => [j]) ++ []) = word _ [j] := by
    rw [List.append_nil, List.map_singleton, wordProduct_cons, wordProduct_nil, mul_one]
  have h4 : (MvPolynomial.X none ^ 0 * (Finsupp.single a 1).prod fun a k => MvPolynomial.X (some a) ^ k :
      MvPolynomial (Option C) ℂ) = MvPolynomial.X (some a) := by
    rw [pow_zero, one_mul]
    exact (Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _)
  have h5 : ((Finsupp.single a 1).prod fun a k => sizes τ a ^ k) = sizes τ a :=
    (Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _)
  rw [h3, h4, h5, List.map_singleton, List.prod_singleton, List.map_nil, List.prod_nil, mul_one, h2,
    Finsupp.sum_single_index rfl] at h1
  refine h1.trans (congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  change κ ^ 1 * _ = _
  rw [pow_one]

end HTProof.Uniform
end
