module

public import HTProof.Uniform.Bracket
public import HTProof.Uniform.MesonValues

/-!
# The powers of `ħ` for one graph with mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. Products of
mesons and closed words are placed at the vertices of a graph, which is given by a matching `p` of the letters, and the
mesons at each vertex are joined to one closed word.

* `mesonOrder` is the power `k_p` of the variable `ħ` for the matching, twice the genus plus the number of the closed
  index lines of the type `f`, plus `b_f - 1` if `b_f ≥ 1` of the new words contain the type `f`.
* `mesonOrder_matching`: the powers of `ħ` fit together, as in `genus_eq` for closed words.
* `toMesons_bracketTerm`: the map `Φ` of `SPEC.md` replaces the new words of a graph by their mesons, and the
  coefficient gets the factor `ħ^(k_p)` and a factor `ν_a` for every closed index line of a type `a ≠ f`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {f : A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι H T}

/-! ## The powers of `ħ` -/

section Matching

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) (a : Fin l → ι)

variable (q f) in
/-- The closed index lines of other types than `f`. -/
abbrev OtherLines := {c : ClosedLine p σ // lineType p σ q a c ≠ f}

variable (q f) in
/-- **The power `k_p` of `ħ` for a matching** `p`: twice the genus, plus the number of the closed index lines of the
type `f`, plus the number of the new words with letters with rows of the type `f` minus one, if there are such words. -/
def mesonOrder : ℕ := 2 * genus p σ + Fintype.card {c : ClosedLine p σ // lineType p σ q a c = f} +
  (withStop (rowsOf q f (a ∘ freeLabel p)) (newWords p σ) - 1)

/-- **The powers of `ħ` fit together.** Let `W v` be the numbers of the words at the vertices. The numbers `W v - 1` and
the number of the loops add up to `k_p`, the exponent for the new words, and the number of the closed index lines of
other types than `f`. If at most one word at the vertex `v` contains the type `f`, then `W v - 1` is the exponent of the
product of its mesons (`TraceWord.join_exponent`). -/
theorem mesonOrder_matching {W : Fin (n + 1) → ℕ} (hW : ∀ v, 0 < W v) (hs : cycleCount σ = ∑ v, W v)
    (hσ : ∀ s, w (σ s) = w s) (hw : Function.Surjective w) (hg : (graph p).Connected) (hu : 0 < (unused p).card) :
    loops (n + 1) p.val.card + ∑ v, (W v - 1) = mesonOrder q f p σ a +
      mesonExponent (cycleCount (cut (rowsOf q f (a ∘ freeLabel p)) (newWords p σ)))
        (stops (rowsOf q f (a ∘ freeLabel p))) + Fintype.card (OtherLines q f p σ a) := by
  have h1 := genus_eq hW hs hσ hw hg hu
  have h2 := mesonExponent_cut hu (rowsOf q f (a ∘ freeLabel p)) (newWords p σ)
  have h3 : Fintype.card (ClosedLine p σ) = Fintype.card {c : ClosedLine p σ // lineType p σ q a c = f} +
      Fintype.card (OtherLines q f p σ a) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun c : ClosedLine p σ => lineType p σ q a c = f).symm
  rw [mesonOrder]
  omega

variable (R) in
/-- **The weight of a surface with the variable `ħ`**: `ħ²` for every handle and `ħ` for every closed index line of the
type `f`. The other closed index lines give the factors `ν_a`. -/
theorem fold_surface : Coeff.fold f (surface p σ q a R) =
    Coeff.loop (2 * genus p σ + Fintype.card {c : ClosedLine p σ // lineType p σ q a c = f}) *
      ((∏ c : OtherLines q f p σ a, MvPolynomial.X (some (lineType p σ q a c.1))) ⊗ₜ[ℂ] 1) := by
  have h1 (c : ClosedLine p σ) : Coeff.folding f (MvPolynomial.X (some (lineType p σ q a c))) =
      if lineType p σ q a c = f then MvPolynomial.X none else MvPolynomial.X (some (lineType p σ q a c)) := by
    rw [Coeff.folding, MvPolynomial.aeval_X, Option.elim_some]
  rw [surface, Coeff.specialize_tmul, map_mul, map_pow, map_prod, Finset.prod_congr rfl fun c _ => h1 c,
    Coeff.folding, MvPolynomial.aeval_X, Option.elim_none, Finset.prod_ite, Finset.prod_const, ← pow_mul, ← mul_assoc,
    ← pow_add, ← Fintype.card_subtype, Coeff.loop, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  refine congrArg (fun y => (_ * y) ⊗ₜ[ℂ] (1 : R)) ?_
  exact (Finset.prod_subtype _ (fun c => by simp) fun c => MvPolynomial.X (some (lineType p σ q a c)))

end Matching

/-! ## The term of a graph -/

/-- For a product of mesons and closed words the number of the words, after the mesons are joined, is one more than the
exponent of the product. -/
theorem TraceWord.join_exponent (X : TraceWord q H) (hX : X.Mesonic f) :
    (X.join f).words - 1 = mesonExponent X.words (stops (rowsOf q f X.label)) := by
  have h := mesonExponent_cut X.pos (rowsOf q f X.label) (X.join f).next
  have h1 : Strings.cut (rowsOf q f X.label) (X.join f).next = X.next :=
    (SameUpToStops.symm (exists_join (rowsOf q f X.label) X.next).choose_spec.1).cut_eq hX
  have h2 : withStop (rowsOf q f X.label) (X.join f).next - 1 = 0 := X.join_flavourWords
  rw [h1, h2, add_zero] at h
  exact h.symm

/-- **The term of one graph.** The map `Φ` replaces the new words by their mesons. In place of `ħ^(loops)` there is the
power `mesonOrder` of the variable `ħ` and a factor `ν_a` for every closed index line of a type `a ≠ f`. -/
theorem toMesons_bracketTerm (ε : ℂ) {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) (hq : Opposite q G) :
    toMesons q f (bracketTerm G ε x t c p) = traceClass G.odd H (labels (lists x) ∘ freeLabel p)
      (cut (rowsOf q f (labels (lists x) ∘ freeLabel p)) (newWords p (nextAll x)))
        (G.output (labels (lists x)) ε p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ]
          (Coeff.loop (mesonOrder q f p (nextAll x) (labels (lists x))) *
            (((∏ z : OtherLines q f p (nextAll x) (labels (lists x)),
              MvPolynomial.X (some (lineType p (nextAll x) q (labels (lists x)) z.1))) ⊗ₜ[ℂ] 1) *
                collect (degree G.odd ∘ lists x) t (Coeff.fold f ∘ c) Finset.univ)) := by
  by_cases h0 : G.output (labels (lists x)) ε p (tensorJets (jets (lists x))) = 0
  · rw [bracketTerm, h0, map_zero, map_zero, zero_tmul, zero_tmul, map_zero]
  obtain ⟨⟨-, -, hk⟩, hcl⟩ := output_ne_zero hq x p h0
  rw [bracketTerm, toMesons_traceClass (Finset.card_pos.mpr hk) hcl, map_mul, fold_surface, collect_map, mesonOrder,
    mul_assoc, ← mul_assoc (Coeff.loop _), Coeff.loop_mul, add_comm (_ - 1)]

end HTProof.Uniform
end
