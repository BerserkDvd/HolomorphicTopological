module

public import HTProof.Fields.IntrinsicVertexSymmetry
public import HTProof.Fields.IntrinsicWeightEta
public import HTProof.Fields.SortedTuples

/-!
# The vector field on the coupling of a defect in the form of `SPEC.md`

Layer F, for statement D8 of `SPEC.md`, section 7. Let `p = h+t` and `d = h+r+t+s` be the dimensions
of the defect and of the bulk, with `0 < p < d`. `defectEta_eq_ordered`: the vector field on the
coupling of the defect is the eta function of the theory on the defect, with the loop parameter
multiplied by `loopSign p`, plus `(-1)^p` times

  `∑_(b, a ≥ 1) 1/(a! b!) ∑_q ħ^(b₁(Γ)) χ'(Γ) σ(Γ) ⟨q⟩ I_Γ(∂; z) ▷ (g, …, g, δ, …, δ)_q`

(`orderedEta`). The `b` terms of the bulk coupling come first and then the `a` terms of the coupling
on the defect. The sum runs over the matchings `q` of their letters for which the graph `Γ` is tight
and some letter remains. The signs are written out in `orderedTerm`: `χ'(Γ)` is `mixedMaster`, and
`σ(Γ) = (-1)^(p (1 + (d-1) x))` for `x` bulk edges, because the last vertex is on the defect
(`wholeSign_tight`). The Wick factor `⟨q⟩` and the contraction with the convergent integral `I_Γ`
are those of `IntrinsicWeightEta.lean`. In `SPEC.md` the eta function of the theory on the defect is
the part of the sum with `b = 0`. Here it is a separate term, with the weights of that theory.

The sum in `IntrinsicWeightEta.lean` runs over all orders of the vertices, with the factor `1/n!`.
The two sums agree because the term of a tuple does not depend on its order (`etaTuple_perm`). This
is proved for families of words whose coefficients need not be nilpotent (`Finite.sum_etaTuple`),
because it is used also for statement D12.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator JetWord Koszul Graph TensorProduct
open Operator.PairingData (loopSign)
open Graph.Defect.Intrinsic (mixedMaster wholeSign wholeSign_tight)
open HTProof.Pairing.Defect.Intrinsic.Momentum (Counted)
open scoped Classical

variable {ι κ : Type} {h t r s n : ℕ} {R : Type} [Ring R] [Algebra ℂ R]

/-- For graphs with a defect vertex the sign of the anomaly in Wick's theorem is `faceOrientation`
times a function of the numbers of bulk vertices, bulk edges and defect edges. -/
theorem master_counted (h t r s : ℕ) : Counted h t r s (masterOrientation h t r s) := by
  let f (c : ℂ) (b x y : ℕ) : ℂ :=
    couplingFactor h t r s c ^ b * (bulkFactor h t r s c ^ x * defectFactor h t c ^ y)
  exact ⟨fun b x y => -((1 + Complex.I) / 2) * f Complex.I b x y +
    -((1 - Complex.I) / 2) * f (-Complex.I) b x y, fun D B E hD =>
      (mixedMaster_characters E h t r s B hD).trans (mul_comm _ _)⟩

/-- **The sign `σ(Γ)`** of a connected tight graph with the last vertex on the defect. -/
theorem wholeSign_graph {m : ℕ} {D : Finset (Fin (n+1))} {Γ : Graph (n+1) m} {C : Finset (Fin m)}
    (hD : Fin.last n ∈ D) (hu : Dᶜ.Nonempty) (hg : Γ.Connected)
    (hl : Graph.Defect.Intrinsic.Laman D Γ C h t r s) :
    wholeSign D h t r s = (-1) ^ ((h+t) * (1 + (h+r+(t+s) - 1) * Cᶜ.card)) := by
  have hn : 0 < n := by
    obtain ⟨v, hv⟩ := hu
    have hne : v ≠ Fin.last n := by
      rintro rfl
      exact Finset.mem_compl.mp hv hD
    exact Nat.zero_lt_of_lt (Fin.val_lt_last hne)
  have hm := edge_bound _ hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain rfl := hl.2.1
  exact wholeSign_tight hD hl

section Term

variable (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (ℏ : R)
  (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The contribution of a matching with all signs written out**, for graphs with the last vertex
on the defect. -/
def orderedTerm (p : Matching (JetWord.owner x)) : Local G.odd A r ⊗[ℂ] R :=
  let y := JetWord.labels x
  let Γ := graph p
  let C := colors D (JetWord.owner x) y p
  if hp : Γ.Connected ∧ 0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D Γ C h t r s then
    (mixedMaster D C h t r s * (-1) ^ ((h+t) * (1 + (h+r+(t+s) - 1) * Cᶜ.card)) *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D (JetWord.owner x) y) p) •
      (letterOperator A (y ∘ freeLabel p) hp.2.1 G.odd
        (contraction D (freeOwner p) Γ t s
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ))
  else 0

variable {D}

/-- The contribution of a matching with the sign of the anomaly is `orderedTerm`, if the last vertex
is on the defect and another one is in the bulk. -/
theorem weightTerm_last (hD : Fin.last n ∈ D) (hu : Dᶜ.Nonempty)
    (p : Matching (JetWord.owner x)) :
    weightTerm D G A (masterOrientation h t r s) ℏ x u c p = orderedTerm D G A ℏ x u c p := by
  unfold weightTerm orderedTerm
  dsimp only
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D (graph p)
      (colors D (JetWord.owner x) (JetWord.labels x) p) h t r s
  · rw [dite_eq_left hp, dite_eq_left ⟨hp.1, hp.2.1, ⟨_, hD⟩, hu, hp.2.2⟩,
      wholeSign_graph hD hu hp.1 hp.2.2]
    rfl
  · rw [dite_eq_right hp, dite_eq_right fun hh => hp ⟨hh.1, hh.2.1, hh.2.2.2.2⟩]

end Term

namespace Finite

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R}

variable (G A) in
/-- **The mixed part of the vector field as in `SPEC.md`**, for families of words: the sum over the
numbers `i+1` of bulk and `j+1` of defect vertices, with the factor `1/((i+1)! (j+1)!)`. The bulk
terms `u` come first and then the terms `v` on the defect. The matchings are those with a tight
graph. -/
def orderedEta (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (N : ℕ) :
    Local G.odd A r ⊗[ℂ] R :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    ((Nat.factorial (i+1) : ℂ) * Nat.factorial (j+1))⁻¹ •
      ∑ u : Fin (i+1) → b.Index, ∑ v : Fin (j+1) → y.Index,
        let e : Fin (i+1+(j+1)) → b.Index ⊕ y.Index := Fin.append (Sum.inl ∘ u) (Sum.inr ∘ v)
        ∑ q, orderedTerm (marked e) G A ℏ
          (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
          (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) q

/-- The term of a tuple in which the words of the bulk come first, with all signs written out. -/
theorem etaTuple_sorted (ℏ : R) (hc : 0 < r+s) {i j : ℕ} (u : Fin (i+1) → b.Index)
    (v : Fin (j+1) → y.Index) :
    let e : Fin (i+1+j+1) → b.Index ⊕ y.Index :=
      Fin.append (n := j+1) (Sum.inl ∘ u) (Sum.inr ∘ v)
    etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc e =
      ∑ q, orderedTerm (marked e) G A ℏ
        (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
        (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) q := by
  intro e
  have h1 : Fin.last (i+1+j) ∈ marked e := by simp [marked, e, ← Fin.natAdd_last]
  have h2 : (marked e)ᶜ.Nonempty := ⟨Fin.castAdd (j+1) 0, by simp [marked, e]⟩
  refine (dite_eq_left ⟨⟨_, h1⟩, h2⟩).trans (Finset.sum_congr rfl fun q _ => ?_)
  rw [etaTerm_eq_weight, weightTerm_last G A ℏ _ _ _ h1 h2]

/-- **The order of the vertices.** The sum over all tuples with the factor `1/n!` is the sum over
the sorted ones with the factor `1/(a! b!)`, if the tuples with `N` or more entries do not
contribute. -/
theorem sum_etaTuple (h1 : b.Homogeneous G P (h+r+(t+s)))
    (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (ℏ : R) (hG : G.fields.Compatible)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {N : ℕ}
    (hN : ∀ n (e : Fin (n+1) → b.Index ⊕ y.Index), N ≤ n+1 →
      etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc e = 0) :
    ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → b.Index ⊕ y.Index,
      etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc e = orderedEta G A ℏ b y N :=
  (sum_ordered (T := fun _ e => etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc e)
    (fun _ e π => etaTuple_perm (master_counted h t r s) hG hA hd hc h1 h2 ℏ e π.symm)
    (fun _ _ he => dite_eq_right he) hN).trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg (_ • ·)
        (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => etaTuple_sorted ℏ hc u v))

end Finite

section Sum

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- **The mixed part of the vector field as in `SPEC.md`**: the sum over the numbers `b+1` of bulk
and `a+1` of defect vertices, with the factor `1/((b+1)! (a+1)!)`. The bulk terms come first and
then the terms on the defect. The matchings are those with a tight graph. The coefficients are
nilpotent, so the terms beyond the bound vanish. -/
def orderedEta : Local G.odd A r ⊗[ℂ] R :=
  Finite.orderedEta G A P.hbar (.ofPresentation B) (.ofPresentation Y) P.bound

variable (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)

include hc hG hA hd

/-- **The order of the vertices.** The sum over all tuples with the factor `1/n!` is the sum over
the sorted ones with the factor `1/(a! b!)`. -/
theorem weightEta_eq_ordered : weightEta B Y (masterOrientation h t r s) = orderedEta B Y :=
  (mixedEta_eq_weight B Y _ hc).symm.trans <|
    Finite.sum_etaTuple (Family.homogeneous_presentation B) (Family.homogeneous_presentation Y)
      P.hbar hG hA hd hc fun _ e hn => tuple_cutoff B Y _ hc e hn

/-- **The vector field of statement D8 on the coupling of the defect, as in `SPEC.md`.** -/
theorem defectEta_eq_ordered : (defectEta hA hd hc g δ).val =
    ((theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t))) δ).val +
      (-1 : ℂ) ^ (h+t) • orderedEta B Y := by
  rw [defectEta_eq_weight B Y hc hA hd, weightEta_eq_ordered B Y hc hG hA hd]

end Sum

end HTProof.Pairing.Defect.Intrinsic
end
