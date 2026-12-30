module

public import HTProof.Strings.IndexLines
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums over indices with a weight for every closed index line

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. In `sum_lines` a closed index line gives the
number of the indices of its type. Here the index `i` of a closed line has the weight `g i` in a commutative ring, and
the closed line gives the sum of the weights of the indices of its type (`sum_lines_weighted`). For supertraces the
weight has the sign `-1` for an odd index.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings.Lines

open Equiv (Perm)
open Function
open scoped Classical

variable {X K : Type} [Fintype X] [Fintype K] (φ : Perm X) {f : K → X} (hf : Injective f) {I A M S : Type*} [Fintype I]

omit [Fintype X] [Fintype K] in
/-- The types along the closed lines. The type of the index is constant along the lines, so it can be read off at any
letter of the line. -/
theorem constant_out {Y : Type*} {c : X → Y} (hc : Constant φ f c) {l : Line φ f} {x : X} (h : Quot.mk _ x = l) :
    c l.out = c x := by
  have h1 : (Quot.mk _ l.out : Line φ f) = Quot.mk _ x := (Quot.out_eq l).trans h.symm
  exact congrArg (Quot.lift c fun x y h => by rw [h.2, hc x h.1]) h1

/-- **The sum over all indices with weights.** Let the type `c` of the index be constant along the lines. The sum is
over all functions `a` on the letters with values of these types, which are constant along the lines. The summand is a
function `F` of the values of `a` at the remaining letters, and it is additive in the product of the weights `g` of the
values of `a` on the closed lines. The result is the sum over the functions on the remaining letters, where every closed
line gives the sum of the weights of the indices of its type. -/
theorem sum_lines_weighted [AddCommMonoid M] [CommSemiring S] (τ : I → A) (c : X → A) (hc : Constant φ f c)
    (g : I → S) (F : Typed τ (c ∘ f) → S →+ M) :
    ∑ a : Typed τ c, (if Constant φ f a.1 then
      F ⟨a.1 ∘ f, fun k => a.2 (f k)⟩ (∏ l : Closed φ hf, g (a.1 l.1.out)) else 0) =
        ∑ b, F b (∏ l : Closed φ hf, ∑ i with τ i = c l.1.out, g i) := by
  let Z := ∀ l : Closed φ hf, {i // τ i = c l.1.out}
  let e : Typed τ (c ∘ f) × Z → Typed τ c := fun p =>
    ⟨fill φ hf p.1.1 fun l => (p.2 l).1, fun x => by
      obtain ⟨s, hs⟩ : ∃ s, lineEquiv φ hf (Quot.mk _ x) = s := ⟨_, rfl⟩
      have h1 := (lineEquiv φ hf).symm_apply_eq.mpr hs.symm
      rw [fill, hs]
      rcases s with k | l
      · rw [Sum.elim_inl, p.1.2 k]
        exact (constant_out φ hc rfl).symm.trans (constant_out φ hc h1.symm)
      · rw [Sum.elim_inr, (p.2 l).2]
        exact constant_out φ hc h1.symm⟩
  have hl (p : Typed τ (c ∘ f) × Z) (l : Closed φ hf) : (e p).1 l.1.out = (p.2 l).1 :=
    fill_closed φ hf _ _ l (Quot.out_eq _)
  have hr (p : Typed τ (c ∘ f) × Z) (k : K) : (e p).1 (f k) = p.1.1 k := fill_remaining φ hf _ _ k
  have he : Injective e := by
    rintro ⟨b, z⟩ ⟨b', z'⟩ h
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) (funext fun l => Subtype.ext ?_)
    · rw [← hr (b, z), ← hr (b', z'), h]
    · rw [← hl (b, z), ← hl (b', z'), h]
  have h0 : ∑ p : Typed τ (c ∘ f) × Z, F p.1 (∏ l, g (p.2 l).1) =
      ∑ b, F b (∏ l : Closed φ hf, ∑ i with τ i = c l.1.out, g i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => (map_sum (F b) _ _).symm.trans (congrArg (F b) ?_)
    have h1 : ∏ l : Closed φ hf, ∑ i with τ i = c l.1.out, g i =
        ∏ l : Closed φ hf, ∑ i : {i // τ i = c l.1.out}, g i.1 :=
      Finset.prod_congr rfl fun l _ => Finset.sum_subtype _ (by simp) g
    rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← h0]
  refine (Fintype.sum_of_injective e he _ _ (fun a ha => ite_eq_right fun h => ha ?_) fun p => ?_).symm
  · -- a function which is constant along the lines
    refine ⟨(⟨a.1 ∘ f, fun k => a.2 (f k)⟩, fun l => ⟨a.1 l.1.out, a.2 _⟩), Subtype.ext (funext fun x => ?_)⟩
    change Sum.elim (a.1 ∘ f) (fun l : Closed φ hf => a.1 l.1.out) (lineEquiv φ hf (Quot.mk _ x)) = a.1 x
    obtain ⟨s, hs⟩ : ∃ s, lineEquiv φ hf (Quot.mk _ x) = s := ⟨_, rfl⟩
    have h1 := (lineEquiv φ hf).symm_apply_eq.mpr hs.symm
    rw [hs]
    rcases s with k | l
    · exact (constant_out φ h rfl).symm.trans (constant_out φ h h1.symm)
    · exact constant_out φ h h1.symm
  · have h1 : Constant φ f (e p).1 := fun x hx => fill_step φ hf _ _ hx
    rw [ite_eq_left h1]
    refine congrArg₂ (fun b z => F b z) (Subtype.ext (funext fun k => (hr p k).symm)) ?_
    exact Finset.prod_congr rfl fun l _ => by rw [hl]

end HTProof.Strings.Lines
end
