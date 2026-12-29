module

public import HTProof.Fields.DefectAmplitude

/-!
# The anomaly as a sum over contractions in two steps

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). At each positive scale the anomaly
is the sum of three parts: the variation of the action of the bulk theory, the integral of the
component of the vector field on the defect, and the terms in which a proper subset `C` of the
vertices comes together (`DefectCollisionWard.lean`). Here the last part is `twoStage`. It is a sum
over the sets `C`, over the words at the vertices outside `C` and in `C`, and over the matchings of
the letters in `C`. The contracted graphs enter by the amplitude of the letters which are left over
(`ward_twoStage`, and `after_mc_twoStage` if the two equations hold).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

open Koszul JetWord

variable {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index)

/-- The words at the vertices for the choice `e`, as words of bulk fields. -/
abbrev words := Sum.elim B.word (liftWord ∘ Y.word) ∘ e
/-- The parities of the coefficients of the words at the vertices. -/
abbrev parities := Sum.elim B.parity Y.parity ∘ e
/-- The coefficients of the words at the vertices. -/
abbrev coefficients := Sum.elim B.coeff Y.coeff ∘ e

/-- The coefficients of a tuple commute with signs, if each of them has a parity. -/
theorem _root_.HTProof.Pairing.Parameters.tuple_super (P : Parameters R) {β γ : Type} {n : ℕ}
    {u : β → ℕ} {c : β → R} {v : γ → ℕ} {d : γ → R}
    (hc : ∀ i, P.parity (c i) = (-1 : ℂ)^u i • c i) (hd : ∀ i, P.parity (d i) = (-1 : ℂ)^v i • d i)
    (e : Fin n → β ⊕ γ) : SuperCommutes (Sum.elim u v ∘ e) (Sum.elim c d ∘ e) :=
  have h : ∀ i, eigen P.parity (Sum.elim u v i) (Sum.elim c d i) := Sum.forall.mpr ⟨hc, hd⟩
  fun i j => P.graded (h (e i)) (h (e j))

/-- The coefficients of the words at the vertices commute up to the signs given by their
parities. -/
theorem super : SuperCommutes (parities B Y e) (coefficients B Y e) :=
  P.tuple_super B.homogeneous Y.homogeneous e

/-- The contribution of the set `C` for the words `e v` at the vertices `v`: the sum over the
matchings of letters at the vertices in `C` with a connected graph on `C` of the amplitudes of the
contracted graphs. -/
def innerSum (L : ℝ) (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Response σ R :=
  if (marked e).Nonempty then
    ∑ i : Inside (JetWord.owner (words B Y e)) C, if firstActive C i then
      Marked.remaining G φ P.hbar L (marked e) (JetWord.labels (words B Y e))
        (parities B Y e) (coefficients B Y e) hc i (tensorJets (jets (words B Y e)))
      else 0
  else 0

/-- **The part of the anomaly in which a proper subset of the vertices comes together**, at the
scale `L`: the sum over the subsets `C`, the words `x` at the vertices outside `C` and the words `z`
at the vertices in `C`, with the factor `1/n!` for `n` vertices. -/
def twoStage (L : ℝ) :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        innerSum φ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

variable {L : ℝ} (hL : 0 < L)
include hL

/-- The contribution of a proper subset `C` in `DefectContractions.lean` is `innerSum`. -/
theorem block_inner (C : Finset (Fin (n+1))) (hp : C ≠ Finset.univ) :
    block φ B Y hc L C e = innerSum φ B Y hc L C e := by
  by_cases hd : (marked e).Nonempty
  · rw [block,dite_eq_left hd,innerSum,ite_eq_left hd,
      show adjustment L (Graph.Defect.outerMarks (marked e) C) h t r s = 1 from rfl,one_mul]
    exact (Marked.signed_nested (marked e) C hc (parities B Y e) (coefficients B Y e)
      P.hbar G φ (words B Y e) hd hp hL (tuple_profile B Y e) (super B Y e) P.central).trans
        (Marked.surviving_block G φ P.hbar L (marked e) (JetWord.labels (words B Y e))
          (parities B Y e) (coefficients B Y e) hc C _)
  · simp [block,innerSum,hd]

/-- The terms in which a proper subset of the vertices comes together add up to `twoStage`. -/
theorem proper_twoStage : (faces φ B Y P.bound).proper L = twoStage φ B Y hc L := by
  rw [Graph.Defect.Series.proper_allCuts _ hc hL,regroup,regrouped,twoStage]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  exact block_inner φ B Y hc _ hL C (Finset.mem_erase.mp hC).1

/-- **The anomaly at the scale `L` has three parts**: the variation of the action of the bulk along
`η(g)`, the integral of `eta` over the defect, and `twoStage`. -/
theorem ward_twoStage : let hd := Nat.lt_of_lt_of_le hc (by omega : r+s ≤ h+r+(t+s))
    anomaly φ B Y hG hc L =
      G.actionVariation φ P g hG hd (G.eta hd hG P g) L +
        (integral G.odd h t r s φ).rTensor R (eta B Y hc) + twoStage φ B Y hc L := by
  rw [ward φ B Y hG hc hL,proper_twoStage φ B Y hc hL]

/-- If the two equations for the couplings hold, the anomaly at the scale `L` is `twoStage`. -/
theorem after_mc_twoStage (he : Equations B Y hG hc) :
    anomaly φ B Y hG hc L = twoStage φ B Y hc L := by
  rw [after_mc φ B Y hG hc hL he,proper_twoStage φ B Y hc hL]

end HTProof.Pairing.Defect.Oriented
end
