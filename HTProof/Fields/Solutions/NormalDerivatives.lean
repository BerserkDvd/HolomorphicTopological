module

public import HTProof.Fields.IntrinsicWeightEta
public import HTProof.Fields.MatchingPlaces
public import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Normal derivatives at the points of a defect

Layer F, for statement D21 of `SPEC.md`. Consider a graph with vertices in the bulk and on a defect,
and the interaction of the letters which remain. The momenta normal to the defect are defined
for the vertices in the bulk only. So a letter at a point of the defect which has no normal
derivative before the contraction has none after it (`contraction_supported`). Here `B` is a set of
letters at points of the defect.

The statement is formulated with the subalgebras `MvPolynomial.supported` of the polynomials in
given variables: the variable `(i, a)` is the derivative of the letter `i` in the direction `a`, and
the directions `a < h` are those along the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Graph.Defect
open scoped Classical

/-- A homomorphism which maps the variables from `s` to a subalgebra maps the polynomials in these
variables to this subalgebra. -/
theorem aeval_supported {σ A : Type} [CommRing A] [Algebra ℂ A] {s : Set σ} {f : σ → A}
    {S : Subalgebra ℂ A} (hf : ∀ i ∈ s, f i ∈ S) {p : MvPolynomial σ ℂ} (hp : p ∈ supported ℂ s) :
    aeval f p ∈ S := by
  rw [supported_eq_adjoin_X] at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [aeval_X]
    exact hf i hi
  | algebraMap z => rw [AlgHom.commutes]; exact S.algebraMap_mem z
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem X_supported {σ : Type} {s : Set σ} {i : σ} (hi : i ∈ s) :
    (X i : MvPolynomial σ ℂ) ∈ supported ℂ s := Algebra.subset_adjoin ⟨i, hi, rfl⟩

/-- A product of variables. -/
theorem variablesOf_supported {σ : Type} {s : Set σ} {l : List σ} (hl : ∀ i ∈ l, i ∈ s) :
    variablesOf l ∈ supported ℂ s := by
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact X_supported (hl i hi)

namespace Defect.Intrinsic

variable {h t r s n m k l : ℕ}

/-- The derivatives of the letters `i` in the directions `a`, where the letters from `B` have no
derivatives normal to the defect. -/
def tangentAt {I : Type} (h r : ℕ) (B : I → Prop) : Set (I × Fin (h+r)) :=
  {j | B j.1 → j.2.val < h}

/-- The weight of a graph does not contain normal momenta of the points on the defect. -/
theorem relativePoly_supported (D : Finset (Fin (n+1))) (Γ : Graph (n+1) m)
    (u : Fin k → Fin m × Fin (h+r)) (t s : ℕ) :
    Graph.Defect.Intrinsic.relativePoly D Γ u t s ∈ supported ℂ (tangentAt h r (· ∈ D)) := by
  have h1 : allowedSpan D h r ≤
      Subalgebra.toSubmodule (supported ℂ (tangentAt h r (· ∈ D))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    exact variablesOf_supported hq
  refine Subalgebra.smul_mem _ ?_ _
  unfold Graph.Defect.Intrinsic.integralPoly
  cases m with
  | zero => exact zero_mem _
  | succ m =>
    dsimp only
    split_ifs
    · exact Subalgebra.smul_mem _ (h1 (Graph.Defect.Intrinsic.mode_allowed D _)) _
    · exact zero_mem _

/-- **A contraction gives no normal derivatives to the letters at points of the defect.** Let the
letters from `B` be at points of the defect. If the polynomial `Q` contains no normal derivatives of
these letters, the same holds after the contraction. -/
theorem contraction_supported {D : Finset (Fin (n+1))} {w : Fin k → Fin (n+1)}
    {Γ : Graph (n+1) m} {B : Fin k → Prop} (hB : ∀ i, B i → w i ∈ D) {Q : EdgeJets m (Fin k) (h+r)}
    (hQ : Q ∈ supported ℂ (tangentAt h r (Sum.elim (fun _ => False) B))) :
    contraction D w Γ t s Q ∈ supported ℂ (tangentAt h r B) := by
  rw [mem_supported] at hQ
  refine sum_mem fun p hp => Subalgebra.smul_mem _ (mul_mem (variablesOf_supported ?_) ?_) _
  · rintro ⟨i, a⟩ hi
    have h1 : p (.inr i, a) ≠ 0 := by
      have h2 := Multiset.mem_toList.mp hi
      rw [Finsupp.mem_toMultiset] at h2
      simpa using h2
    exact hQ (Finset.mem_coe.mpr ((mem_vars_iff_mem_support _).mpr
      ⟨p, hp, Finsupp.mem_support_iff.mpr h1⟩))
  · refine aeval_supported (fun v hv => ?_) (relativePoly_supported D Γ _ t s)
    refine sum_mem fun i _ => ?_
    split_ifs with h1
    · exact X_supported fun hi => hv (h1 ▸ hB i hi)
    · exact zero_mem _

/-- The polynomial of a tuple of letters before the contraction. The letters from `B` have no normal
derivatives. -/
theorem jets_supported {w : Fin l → Fin (n+1)} (p : Matching w) {B : Fin l → Prop}
    {z : Fin l → MvPolynomial (Fin (h+r)) ℂ}
    (hz : ∀ i, B i → z i ∈ supported ℂ {a : Fin (h+r) | a.val < h}) :
    differences _ _ _ (arrange p (tensorJets z)) ∈
      supported ℂ (tangentAt h r (Sum.elim (fun _ => False) fun i => B (freeLabel p i))) := by
  have h1 : tensorJets z ∈ supported ℂ (tangentAt h r B) := by
    refine prod_mem fun i _ => ?_
    by_cases hi : B i
    · rw [rename_eq_aeval]
      exact aeval_supported (fun a ha => X_supported fun _ => ha) (hz i hi)
    · rw [rename_eq_aeval]
      refine aeval_supported (s := Set.univ) (fun a _ => X_supported fun h => (hi h).elim) ?_
      rw [supported_univ]
      exact Algebra.mem_top
  have h2 : arrange p (tensorJets z) ∈ supported ℂ
      (tangentAt h r (Sum.elim (fun _ => False) (Sum.elim (fun _ => False)
        fun i => B (freeLabel p i)))) := by
    rw [arrange, rename_eq_aeval]
    refine aeval_supported (s := tangentAt h r B) (fun j hj => X_supported fun hb => hj ?_) h1
    obtain ⟨i, a⟩ := j
    change Sum.elim _ _ (places p i) at hb
    rcases h3 : places p i with e | e | j <;> rw [h3] at hb
    · exact hb.elim
    · exact hb.elim
    · have h4 : i = freeLabel p j := (places p).injective (h3.trans (places_free p j).symm)
      exact h4 ▸ hb
  refine aeval_supported (fun j hj => ?_) h2
  obtain ⟨e | e | j, a⟩ := j
  · exact X_supported fun hb => hb.elim
  · exact neg_mem (X_supported fun hb => hb.elim)
  · exact X_supported fun hb => hj hb

end Defect.Intrinsic

end HTProof.Pairing
end
