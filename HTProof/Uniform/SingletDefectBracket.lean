module

public import HTProof.Uniform.DefectBracket
public import HTProof.Uniform.SingletCouplings

/-!
# Fields without indices in the graphs with a defect

Layer F, for statements M6 and M8 of `SPEC.md`, section 8. Let `o` be the type of the fields without indices, for the
fields `φ_i` of the bulk and the fields `ψ_k` of the defect. The letters on the defect which are normal derivatives of a
singlet are singlets, too (`singletType_defect`). Products of words of the bulk and on the defect have the same exponent
`2b + n` in the letters of both kinds (`defectTrace_exponent`).

* `singletValue_defectTerm`: if there is one index of the type `o`, the sum over all indices of the contributions of a
  matching with vertices of both kinds, with the loop parameter `κ²`, is the value of its contribution for the words
  without indices.
* `atOne_defectTerm_mem`: at `ν_o = 1` this contribution is a combination of products of singlets and closed words in
  the other letters. If there is only one word, a singlet, the coefficient has no constant term.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect (width)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ι' C I : Type} {h t r s n : ℕ} {q : Types ι C} {q' : Types ι' C} {τ : I → C} {R : Type} [Ring R]
  [Algebra ℂ R] {o : C}

/-! ## The singlets among the letters of both kinds -/

section Letters

theorem singletType_sum (hs : SingletType q o) (hs' : SingletType q' o) : SingletType (q.sum q') o :=
  Sum.rec hs hs'

/-- The normal derivatives of a singlet are singlets. -/
theorem singletType_defect (hs : SingletType q o) (hs' : SingletType q' o) : SingletType (defectTypes q q' r) o :=
  Sum.rec (fun j => hs j.1) hs'

/-- The letters of a product of words on the defect have the same types in the letters of both kinds. -/
theorem defectTrace_types (X : TraceWord (defectTypes q q' r) h) :
    (q.sum q').src ∘ (defectTrace X).label = (defectTypes q q' r).src ∘ X.label :=
  funext fun s => (asJet_types (X.label s)).1

theorem defectTrace_exponent (X : TraceWord (defectTypes q q' r) h) : (defectTrace X).exponent o = X.exponent o :=
  congrArg (fun c => exponent o c X.next) (defectTrace_types X)

theorem defectTrace_alone {X : TraceWord (defectTypes q q' r) h} (hX : X.Alone o) : (defectTrace X).Alone o :=
  (congrArg (fun c => Alone o c X.next) (defectTrace_types X)).mpr hX

/-- The products of words of both kinds together. -/
theorem jointTraces_singlet {f : TraceFamily q (h+r) (Coeff C R)}
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)} (hf : f.Singlet o) (hf' : f'.Singlet o) :
    (jointTraces f f').Singlet o := by
  rintro (i | i)
  · exact hf i
  · refine ⟨defectTrace_alone (hf' i).1, ?_⟩
    change Allowed o ((defectTrace (f'.word i)).exponent o) (f'.coeff i)
    rw [defectTrace_exponent]
    exact (hf' i).2

end Letters

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t}

/-! ## The value for one matching -/

section Value

variable [Fintype I] (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o) (hs' : SingletType q' o)
  (hτ : sizes τ o = 1) (κ : Subalgebra.center ℂ R)

variable (o) in
/-- The value of the words of a polynomial is the sum over the indices of the interactions of the entries. -/
theorem singletValue_traceOperator (N : C → ℕ) {k : ℕ} {x : Fin k → ι ⊕ ι'} {π : Perm (Fin k)} (hk : 0 < k)
    (hπ : (q.sum q').Closed x π) (Q : Graph.Defect.Momenta k h r) (c : Coeff C R) :
    singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) κ N
      (traceOperator A x π hk G.odd Q ⊗ₜ[ℂ] c) = traceSum x π fun y =>
        letterOperator (A.matrices q' τ) (splitEntry ∘ y) hk (G.matrices q τ).odd Q ⊗ₜ[ℂ]
          singletWeight κ N o (exponent o ((q.sum q').src ∘ x) π) c := by
  refine map_traceOperator hk hπ ((singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r)
    (Names.defect G A) κ N).comp ((TensorProduct.mk ℂ _ (Coeff C R)).flip c)) ((TensorProduct.mk ℂ _ R).flip
      (singletWeight κ N o (exponent o ((q.sum q').src ∘ x) π) c)) (fun i h1 hi K => ?_) Q
  have h2 : (defectTypes q q' r).src ∘ i = (q.sum q').src ∘ x := funext h1
  rw [← h2]
  exact singletValue_traceClass _ (Names.defect G A) κ N hi K c

include hq hq' hs hs' hτ

/-- **The value for one matching with singlets.** Let every singlet at the vertices be a word of its own, let there be
one index of the type `o`, and let the coefficients be allowed. The sum over all indices of the contributions of a
matching for the words in the entries of the matrices, with the loop parameter `κ²`, is the value of its contribution
for the words without indices. -/
theorem singletValue_defectTerm (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r))
    (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R) (hx : ∀ v, (x v).Alone o)
    (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), weightTerm D (G.matrices q τ) (A.matrices q' τ)
      (masterOrientation h t r s) ((κ : R) ^ 2) (fun v => (x v).entry (Names.joint G A) (y v)) u
        (fun v => singletWeight κ (sizes τ) o ((x v).exponent o) (c v)) p =
      singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) κ (sizes τ)
        (defectTerm G A D x u c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s
  swap
  · rw [sum_weightTerm_zero ((κ : R) ^ 2) D x u _ p hp, show defectTerm G A D x u c p = 0 from dite_eq_right hp,
      map_zero]
  rw [sum_weightTerm hq hq' ((κ : R) ^ 2) D x u _ p hp, show defectTerm G A D x u c p = _ from dite_eq_left hp,
    map_smul]
  by_cases hz : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x)))
    (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x))) p = 0
  · rw [hz, mul_zero, zero_smul, zero_smul]
  have ho (d) (hd : d ∈ p.val) := opposite_jointPair hq hq' _ _ _
    (by rw [← pair_eq D (owner (lists x)) (labels (lists x)) (p.prop.ordered d hd).ne]
        exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) d hd)
  refine congrArg (_ • ·) (Eq.trans ?_ (singletValue_traceOperator o κ (sizes τ) hp.2.1
    (closed_newWords (closed_nextAll x) ho) _ _).symm)
  refine congrArg (traceSum _ _) (funext fun y => congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  exact weight_singlets p hx (singletType_sum hs hs') ho hτ hp.1 κ _ u hc

end Value

/-! ## The contribution at `ν_o = 1` -/

section Closure

variable {P : Parameters R}

/-- The words of a polynomial along a permutation which fixes the singlets. -/
theorem singlet_traceOperator_mem {k m d : ℕ} (hk : 0 < k) {a : Fin k → ι ⊕ ι'} {π : Perm (Fin k)}
    (hπ : (q.sum q').Closed a π) (ha : Alone o ((q.sum q').src ∘ a) π) (Q : Graph.Defect.Momenta k h r)
    {c : Coeff C R} (hc : c ∈ Coeff.ideal C P) (h1 : Coeff.parity C P c = (-1 : ℂ) ^ m • c)
    (h2 : (-1 : ℂ) ^ ((oddPlaces (Sum.elim G.odd A.odd) a).card + m) = (-1 : ℂ) ^ d) (h3 : Coeff.atOne o c = c)
    (h4 : exponent o ((q.sum q').src ∘ a) π = 1 → Coeff.constant c = 0) :
    traceOperator A a π hk G.odd Q ⊗ₜ[ℂ] c ∈
      singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P (fun _ => False) d := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial e z =>
    rw [show MvPolynomial.monomial e z = z • (MvPolynomial.monomial e (1 : ℂ) : Graph.Defect.Momenta k h r) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, ← smul_tmul', traceOperator_monomial]
    refine Submodule.smul_mem _ z ?_
    split_ifs
    · have h5 : (defectTypes q q' r).src ∘ (project ∘ (packed a hk e).label) = (q.sum q').src ∘ a :=
        funext fun s => (project_types ((packed a hk e).label s)).1
      refine singlet_traces_mem hk (fun s => (project_types _).2.trans ((hπ s).trans
        (project_types ((packed a hk e).label (π s))).1.symm)) (h5 ▸ ha) _ ?_ h1 (.inl hc) h3 fun h6 => h4 (h5 ▸ h6)
      rw [← h2]
      refine congrArg (fun n => (-1 : ℂ) ^ (Finset.card n + m)) (Finset.filter_congr fun s _ => ?_)
      change (theory G.odd A r).odd (project (a s, _)) = true ↔ _
      rcases a s with i | i <;> rfl
    · rw [zero_tmul]
      exact zero_mem _

/-- **The contribution of a matching at `ν_o = 1`** is a uniform coupling with singlets on the defect. -/
theorem atOne_defectTerm_mem (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o) (hs' : SingletType q' o)
    (hd : 0 < h+t) (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff C R) (h1 : Profile (degree (Sum.elim G.odd A.odd) ∘ lists x) u (width D h t r s))
    (h2 : ∀ v, Coeff.parity C P (c v) = (-1 : ℂ) ^ u v • c v) (h3 : Dᶜ.Nonempty → ∃ v, c v ∈ Coeff.ideal C P)
    (hx : ∀ v, (x v).Alone o) (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) (p : Matching (owner (lists x))) :
    (Coeff.atOne o).toLinearMap.lTensor _ (defectTerm G A D x u c p) ∈
      singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P (fun _ => False) (h+t+1) := by
  unfold defectTerm
  dsimp only
  split_ifs with hp
  swap
  · rw [map_zero]
    exact zero_mem _
  let a := labels (lists x)
  let w := owner (lists x)
  by_cases hw : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (Pairing.Defect.Intrinsic.pair G A D w a) p = 0
  · rw [hw, mul_zero, zero_smul, map_zero]
    exact zero_mem _
  have h4 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)
  have ho (e) (he : e ∈ p.val) := opposite_jointPair hq hq' _ _ _
    (by rw [← pair_eq D w a (p.prop.ordered e he).ne]; exact h4 e he)
  rw [map_smul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
  refine Submodule.smul_mem _ _ (singlet_traceOperator_mem (m := ∑ v, u v) hp.2.1
    (closed_newWords (closed_nextAll x) ho) (alone_newWords p (nextAll x) (alone_nextAll hx)) _
      (Coeff.atOne_mem_ideal P o ?_) ?_ ?_ (Coeff.atOne_atOne o _)
        fun h5 => constant_matching x p hx hc (singletType_sum hs hs') ho hp.1 _ _ h5)
  · exact Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ (h3 hp.2.2.2.1))
  · rw [Coeff.parity_atOne, map_mul, parity_surface, reflect_collect _ _ _ _ h2, mul_smul_comm, map_smul]
  · refine output_parity G A D a p hw hd hp.2.2.1 hp.2.2.2.2.1 u ?_
    rw [JetWord.count_owner]
    exact h1

end Closure

end HTProof.Uniform
end
