module

public import HTProof.Fields.FiniteCouplingOrdered
public import HTProof.Uniform.DefectEta

/-!
# The vector field on the defect with the vertices in the order of section 7

Layer D, for statement M6 of `SPEC.md`, section 8. In `DefectEta.lean` the sum over the graphs with `n` vertices runs
over all orders of the vertices, with the factor `1/n!`. In section 7 the `b` vertices in the bulk come first and then
the `a` vertices on the defect, and the factor is `1/(a! b!)`. By `mixedEta_ordered` and `defectEta_eq_ordered` both
sums are equal also for the words without indices. There the numbers of the vertices are written `b + 1` and `a + 1`,
because both are positive.

The contribution of a tuple of words (`tupleTerm`) does not depend on the order of the words (`tupleTerm_perm`). By M5
it is enough to prove this for the values, where it is a theorem of the library.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι κ C : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

variable (G A) in
/-- **The contribution of a tuple of words** of the bulk and on the defect: the sum over the matchings with a connected
tight graph and vertices of both kinds. -/
def tupleTerm (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) {n : ℕ}
    (e : Fin (n + 1) → f.Index ⊕ f'.Index) : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
  ∑ p, defectTerm G A (marked e) ((jointTraces f f').word ∘ e) ((jointTraces f f').parity ∘ e)
    ((jointTraces f f').coeff ∘ e) p

variable {f : TraceFamily q (h+r) (Coeff C R)} {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}

/-- The value is the sum of the contributions of the tuples of words in the entries of the matrices. -/
theorem value_tupleTerm {I : Type} [Fintype I] {τ : I → C} (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R)
    (hc : 0 < r+s) {n : ℕ} (e : Fin (n + 1) → f.Index ⊕ f'.Index) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (tupleTerm G A f f' e) =
      ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (e v)).label),
        Finite.etaTuple (G := G.matrices q τ) (A := A.matrices q' τ) P.hbar (f.expand (Names.self G) P)
          (f'.expand (Names.defect G A) P) (masterOrientation h t r s) hc
            fun v => jointIndex G A f f' P ⟨e v, y v⟩ := by
  refine Eq.trans (map_sum _ _ _) (Eq.trans ?_ (Finset.sum_congr rfl fun y _ => etaTuple_joint P hc e y).symm)
  exact Eq.trans (Finset.sum_congr rfl fun p _ => (value_defectTerm hq hq' P (marked e) ((jointTraces f f').word ∘ e)
    ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p).symm) Finset.sum_comm

variable (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (hd : 0 < h+t) (hc : 0 < r+s)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)
include hf hf' hd hq hq'

/-- The contribution of a tuple is an interaction on the defect with coefficients in the ideal. -/
theorem tupleTerm_mem {n : ℕ} (e : Fin (n + 1) → f.Index ⊕ f'.Index) : tupleTerm G A f f' e ∈
    couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun _ => False) (h+t+1) := by
  obtain ⟨h1, h2, h3⟩ := hf.joint hf' e
  exact Submodule.sum_mem _ fun p _ => defectTerm_mem hq hq' hd _ _ _ _ h1 h2 h3 p

include hc

include hG hA in
/-- **The contribution of a tuple does not depend on the order of the words.** -/
theorem tupleTerm_perm {n : ℕ} (e : Fin (n + 1) → f.Index ⊕ f'.Index) (π : Equiv.Perm (Fin (n + 1))) :
    tupleTerm G A f f' (e ∘ π) = tupleTerm G A f f' e := by
  refine sub_eq_zero.mp (eq_zero_of_values (sub_mem (tupleTerm_mem hf hf' hd hq hq' (e ∘ π))
    (tupleTerm_mem hf hf' hd hq hq' e)) fun I _ τ =>
      ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ _ => ?_⟩)
  let Q := P.atNumber ħ
  rw [map_sub, sub_eq_zero, value_tupleTerm hq hq' (P.atNumber ħ) hc, value_tupleTerm hq hq' (P.atNumber ħ) hc]
  let S (v : Fin (n + 1)) := Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (e v)).label)
  refine Fintype.sum_equiv (Equiv.piCongrLeft S π) _ _ fun y => ?_
  have h1 := (TraceFamily.Good.expand (P := Q) (free := fun _ => False) (d := h+r+(t+s)) (G.matrices q τ)
    (Names.self G) hf).1
  have h2 := (TraceFamily.Good.expand (P := Q) (free := fun l : Label ι κ r => l.isLeft = true) (d := h+t)
    (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) hf').1
  have h3 := Finite.etaTuple_perm (master_counted h t r s) (matrices_compatible q τ hG) (matrices_compatible q' τ hA)
    hd hc h1 h2 Q.hbar (fun v => jointIndex G A f f' Q ⟨e v, Equiv.piCongrLeft S π y v⟩) π.symm
  refine Eq.trans (congrArg _ (funext fun v => ?_)) h3
  change jointIndex G A f f' Q ⟨e (π v), y v⟩ = jointIndex G A f f' Q ⟨e (π v), Equiv.piCongrLeft S π y (π v)⟩
  exact congrArg (fun z : S (π v) => jointIndex G A f f' Q ⟨e (π v), z⟩)
    (Equiv.piCongrLeft_apply_apply S π y v).symm

/-- Tuples of many words do not contribute. -/
theorem tupleTerm_eq_zero {n : ℕ} (e : Fin (n + 1) → f.Index ⊕ f'.Index) (hn : f.vertexBound P ≤ n + 1) :
    tupleTerm G A f f' e = 0 := by
  refine eq_zero_of_values (tupleTerm_mem hf hf' hd hq hq' e) fun I _ τ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ _ => ?_⟩
  let Q := P.atNumber ħ
  rw [value_tupleTerm hq hq' (P.atNumber ħ) hc]
  exact Finset.sum_eq_zero fun y _ => Finite.etaTuple_eq_zero Q.hbar _ (TraceFamily.Good.small_expand (P := Q) hf τ)
    (TraceFamily.Good.presents (P := Q) (A := A) hf' τ).small _
      ((f.vertexBound_expand (P := Q) τ (Names.self G)).trans hn) hc

include hG hA

/-- **The sum over the graphs with vertices of both kinds in the order of section 7**: first the vertices in the bulk,
then those on the defect, with the factor `1/(a! b!)`. -/
theorem TraceFamily.Good.mixedEta_ordered {N : ℕ} (hN : f.vertexBound P ≤ N) : f.mixedEta G A f' N =
    ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, ((Nat.factorial (b + 1) : ℂ) * Nat.factorial (a + 1))⁻¹ •
      ∑ x : Fin (b + 1) → f.Index, ∑ y : Fin (a + 1) → f'.Index,
        tupleTerm G A f f' (n := b + 1 + a) (Fin.append (n := a + 1) (Sum.inl ∘ x) (Sum.inr ∘ y)) := by
  refine sum_ordered (T := fun n e => tupleTerm G A f f' (n := n) e)
    (fun n e π => tupleTerm_perm hf hf' hd hc hG hA hq hq' e π) (fun n e he => ?_)
    fun n e hn => tupleTerm_eq_zero hf hf' hd hc hq hq' e (hN.trans hn)
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold defectTerm
  exact dite_eq_right fun hh => he ⟨hh.2.2.1, hh.2.2.2.1⟩

/-- **M6: the vector field on the defect as in section 7.** For every presentation of `g` and `δ` by products of closed
words it is the vector field of the theory on the defect plus the sum over the graphs with `b + 1` vertices in the bulk
and then `a + 1` vertices on the defect. -/
theorem defectEta_eq_ordered (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) (hg : f.sum G.odd = g.val)
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    (defectEta hd hc hA hq hq' g δ).val = f'.eta (theory G.odd A r) (loopSign (h+t)) N + (-1 : ℂ) ^ (h+t) •
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, ((Nat.factorial (b + 1) : ℂ) * Nat.factorial (a + 1))⁻¹ •
        ∑ x : Fin (b + 1) → f.Index, ∑ y : Fin (a + 1) → f'.Index,
          tupleTerm G A f f' (n := b + 1 + a) (Fin.append (n := a + 1) (Sum.inl ∘ x) (Sum.inr ∘ y)) := by
  rw [defectEta_eq hd hc hA hq hq' g δ hf hg hf' hδ hN, TraceFamily.defectEta,
    TraceFamily.Good.mixedEta_ordered hf hf' hd hc hG hA hq hq' hN]

end HTProof.Uniform
end
