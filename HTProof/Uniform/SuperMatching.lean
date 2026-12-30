module

public import HTProof.Strings.WeightedLines
public import HTProof.Uniform.SuperCouplings

/-!
# The sum over the blocks for one matching

Layer F, for statement M7 of `SPEC.md`, section 8. Place products of closed words at the vertices of a graph, and
replace each word by its supertrace, that is, by the sum of the words in the blocks with the signs of the supertrace.
By `sum_blocks` the terms of a matching `p` of the letters, summed over the types of all indices, are the term of `p`
for the letters, with the supertraces of the new words. Every closed index line of the type `a` gives the sum of the
`(-1)^(ϖ β) ν_β` over the types `β` with `r β = a`.

The term is given by a function `Φ` of the remaining letters and of the polynomial of the surface. It is arbitrary in
the letters and linear in the polynomial. So the same statement is used for the vector field, for the effective action
and for defects.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph
open Pairing.Operator.JetWord (owner labels place)
open Strings.Lines (Typed)
open scoped Classical

/-! ## The polynomial of a surface -/

section Polynomial

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) {ι A B : Type} (q : Types ι A)
  (a : Fin l → ι)

theorem superVariables_surface [Fintype B] (r : B → A) (ϖ : B → Bool) :
    superVariables r ϖ (surfacePolynomial p σ q a) = MvPolynomial.X none ^ genus p σ * ∏ c : ClosedLine p σ,
      ∑ β with r β = lineType p σ q a c, paritySign (parityBit (ϖ β)) • MvPolynomial.X (some β) := by
  rw [surfacePolynomial, map_mul, map_pow, map_prod, superVariables, MvPolynomial.aeval_X]
  simp only [MvPolynomial.aeval_X, Option.elim_none, Option.elim_some]

end Polynomial

/-! ## The signs for a tuple of words -/

variable {ι A B : Type} [Fintype B] {q : Types ι A} {r : B → A} {ϖ : B → Bool} {odd : ι → Bool} {H n : ℕ}
  (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x)))

omit [Fintype B] in
/-- **The signs of the supertraces at all vertices.** -/
theorem traceSign_nextAll (y : ∀ v, Typed r (q.src ∘ (x v).label)) :
    ∏ v, traceSign ϖ odd (x v).next (entries (x v).closed (y v)) =
      traceSign ϖ odd (nextAll x) (entries (closed_nextAll x) (joinIndices x y)) := by
  refine ((superSign_nextAll x _ _).trans (Finset.prod_congr rfl fun v _ => ?_)).symm
  refine congrArg₂ (fun y e => superSign y e (x v).next) (funext fun j => ?_) (funext fun j => ?_)
  · exact congrArg (fun i => parityBit (odd i)) (JetWord.labels_place (lists x) v j)
  · exact congrArg (fun β => parityBit (ϖ β)) (joinIndices_place x y v j)

/-- **M7: the sum over the blocks for one matching.** Let `u d` be the pairing of the two letters of the pair `d`, which
is zero unless their types are opposite, and let `U d` be the pairing of the blocks, with the sign `blockSign`. The
function `Φ` gives the term of the matching for the remaining letters, and it is linear in the polynomial of the
surface. -/
theorem sum_blocks (u : Edge (JetWord.size (lists x)) → ι → ι → ℂ)
    (U : Edge (JetWord.size (lists x)) → Entry q r → Entry q r → ℂ)
    (hU : ∀ d y z, U d y z = if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then blockSign ϖ odd y z * u d y.1.1 z.1.1 else 0)
    (hu : ∀ d i j, u d i j ≠ 0 → q.src i = q.tgt j ∧ q.tgt i = q.src j) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : (Fin (unused p).card → Entry q r) → MvPolynomial (Option B) ℂ →ₗ[ℂ] M) :
    ∑ y : ∀ v, Typed r (q.src ∘ (x v).label),
      (∏ v, traceSign ϖ odd (x v).next (entries (x v).closed (y v))) •
        (signs (oddPlaces (blockOdd ϖ odd) (entries (closed_nextAll x) (joinIndices x y))) (grouped (owner (lists x)))
            (grouped (rankOf p)) *
          ∏ d ∈ p.val, U d (entries (closed_nextAll x) (joinIndices x y) (ofLex d).1)
            (entries (closed_nextAll x) (joinIndices x y) (ofLex d).2)) •
          Φ (entries (closed_nextAll x) (joinIndices x y) ∘ freeLabel p)
            (surfacePolynomial p (nextAll x) (superTypes q r) (entries (closed_nextAll x) (joinIndices x y))) =
      (signs (oddPlaces odd (labels (lists x))) (grouped (owner (lists x))) (grouped (rankOf p)) *
          ∏ d ∈ p.val, u d (labels (lists x) (ofLex d).1) (labels (lists x) (ofLex d).2)) •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun z =>
          traceSign ϖ odd (newWords p (nextAll x)) z •
            Φ z (superVariables r ϖ (surfacePolynomial p (nextAll x) q (labels (lists x)))) := by
  let a := labels (lists x)
  let σ := nextAll x
  let hσ : q.Closed a σ := closed_nextAll x
  let w := owner (lists x)
  let sg (o : Finset (Fin (JetWord.size (lists x)))) : ℂ := signs o (grouped w) (grouped (rankOf p))
  let yb (t : Fin (JetWord.size (lists x))) : ZMod 2 := parityBit (odd (a t))
  let term (s : Typed r (q.src ∘ a)) : M := traceSign ϖ odd σ (entries hσ s) •
    (sg (oddPlaces (blockOdd ϖ odd) (entries hσ s)) * ∏ d ∈ p.val, U d (entries hσ s (ofLex d).1)
      (entries hσ s (ofLex d).2)) • Φ (entries hσ s ∘ freeLabel p)
        (surfacePolynomial p σ (superTypes q r) (entries hσ s))
  refine Eq.trans (b := ∑ s, term s) (((joinIndices x (τ := r)).sum_comp term).symm.trans ?_).symm ?_
  · exact Finset.sum_congr rfl fun y _ => congrArg (· • _) (traceSign_nextAll x y).symm
  by_cases hz : ∏ d ∈ p.val, u d (a (ofLex d).1) (a (ofLex d).2) = 0
  · refine Eq.trans (Finset.sum_eq_zero fun s _ => ?_)
      ((congrArg (fun z => (sg (oddPlaces odd a) * z) • _) hz).trans (by rw [mul_zero, zero_smul])).symm
    obtain ⟨d, hd, h1⟩ := Finset.prod_eq_zero_iff.mp hz
    have h2 : ∏ d ∈ p.val, U d (entries hσ s (ofLex d).1) (entries hσ s (ofLex d).2) = 0 := by
      refine Finset.prod_eq_zero hd ((hU _ _ _).trans ?_)
      split_ifs
      · exact mul_eq_zero_of_right _ h1
      · rfl
    simp only [term, h2, mul_zero, zero_smul, smul_zero]
  have ho (d) (hd : d ∈ p.val) := hu d _ _ (Finset.prod_ne_zero_iff.mp hz d hd)
  have hc' : q.Closed (a ∘ freeLabel p) (newWords p σ) := closed_newWords hσ ho
  let g (β : B) : MvPolynomial (Option B) ℂ := paritySign (parityBit (ϖ β)) • MvPolynomial.X (some β)
  let F (b : Typed r ((q.src ∘ a) ∘ Surface.rest (places p))) : MvPolynomial (Option B) ℂ →ₗ[ℂ] M :=
    (sg (oddPlaces odd a) * ∏ d ∈ p.val, u d (a (ofLex d).1) (a (ofLex d).2)) •
      traceSign ϖ odd (newWords p σ) (entries hc' b) •
        (Φ (entries hc' b)).comp (LinearMap.mulLeft ℂ (MvPolynomial.X none ^ genus p σ))
  have h1 (s : Typed r (q.src ∘ a)) : term s = if Lines.Constant (Surface.boundary (places p) σ)
      (Surface.rest (places p)) s.1 then (F ⟨s.1 ∘ Surface.rest (places p), fun k => s.2 _⟩).toAddMonoidHom
        (∏ c : ClosedLine p σ, g (s.1 c.1.out)) else 0 := by
    split_ifs with hs
    swap
    · -- one of the pairings is zero
      have h2 : ¬∀ d ∈ p.val, s.1 (ofLex d).1 = s.1 (σ (ofLex d).2) ∧ s.1 (σ (ofLex d).1) = s.1 (ofLex d).2 :=
        fun h => hs ((constant_iff s.1).mpr h)
      push Not at h2
      obtain ⟨d, hd, h2⟩ := h2
      have h3 : ∏ d ∈ p.val, U d (entries hσ s (ofLex d).1) (entries hσ s (ofLex d).2) = 0 :=
        Finset.prod_eq_zero hd ((hU _ _ _).trans (ite_eq_right fun h' => h2 h'.1 h'.2))
      simp only [term, h3, mul_zero, zero_smul, smul_zero]
    have hs' := (constant_iff s.1).mp hs
    let eb (t : Fin (JetWord.size (lists x))) : ZMod 2 := parityBit (ϖ (s.1 t))
    have h2 := superSign_matching (p := p) (σ := σ) (JetWord.monotone_owner (lists x)) yb (e := eb) fun d hd =>
      ⟨congrArg (fun β => parityBit (ϖ β)) (hs' d hd).1, congrArg (fun β => parityBit (ϖ β)) (hs' d hd).2⟩
    -- the pairings of the blocks
    have h3 : ∏ d ∈ p.val, U d (entries hσ s (ofLex d).1) (entries hσ s (ofLex d).2) =
        (∏ d ∈ p.val, paritySign ((yb (ofLex d).1 + yb (ofLex d).2) * eb (ofLex d).1 + eb (ofLex d).2)) *
          ∏ d ∈ p.val, u d (a (ofLex d).1) (a (ofLex d).2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => (hU _ _ _).trans ((ite_eq_left (hs' d hd)).trans ?_)
      refine congrArg (· * _) ?_
      change paritySign ((yb (ofLex d).1 + yb (ofLex d).2) * eb (ofLex d).1 + parityBit (ϖ (s.1 (σ (ofLex d).1)))) = _
      rw [(hs' d hd).2]
    have h4 : oddPlaces (blockOdd ϖ odd) (entries hσ s) = oddSet (entryBits yb eb σ) :=
      (SuperNames.blocks ϖ odd).oddPlaces a σ ⟨s.1, fun t => ⟨s.2 t, (s.2 (σ t)).trans (hσ t).symm⟩⟩
    have h5 : oddPlaces odd a = oddSet yb := (oddSet_bit odd a).symm
    have h6 : entries hσ s ∘ freeLabel p =
        entries hc' ⟨s.1 ∘ Surface.rest (places p), fun k => s.2 _⟩ := funext fun k => by
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      exact (congrArg s.1 (Surface.boundary_rest (places p) σ k).symm).trans (Lines.apply_next _ _ hs k)
    have h7 : ∏ c : ClosedLine p σ, g (s.1 c.1.out) = (∏ c : ClosedLine p σ, paritySign (eb c.1.out)) •
        ∏ c : ClosedLine p σ, MvPolynomial.X (some (s.1 c.1.out)) := Finset.prod_smul _ _ _
    dsimp only [term]
    rw [h6, h3, h4, LinearMap.toAddMonoidHom_coe, h7, map_smul]
    change _ = _ • (sg (oddPlaces odd a) * ∏ d ∈ p.val, u d (a (ofLex d).1) (a (ofLex d).2)) •
      superSign (yb ∘ freeLabel p) (eb ∘ freeLabel p) (newWords p σ) • Φ _ (surfacePolynomial p σ (superTypes q r)
        (entries hσ s))
    rw [smul_smul, smul_smul, smul_smul, h5]
    refine congrArg (· • _) ?_
    change superSign yb eb σ * (sg _ * _) = _
    linear_combination (∏ d ∈ p.val, u d (a (ofLex d).1) (a (ofLex d).2)) * h2
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  refine (Lines.sum_lines_weighted (Surface.boundary (places p) σ) (Surface.rest_injective (places p)) r (q.src ∘ a)
    (constant_types hσ ho) g fun b => (F b).toAddMonoidHom).trans ?_
  rw [traceSum_closed hc', Finset.smul_sum, superVariables_surface]
  rfl

end HTProof.Uniform
end
