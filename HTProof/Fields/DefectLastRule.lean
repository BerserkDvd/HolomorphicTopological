module

public import HTProof.Fields.DefectLast

/-!
# The amplitude as a linear map on the interactions at the last vertex

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). The amplitude with given words at
the first `n` vertices defines a linear map on the interactions at the last vertex, because it is
graded symmetric in the letters and zero on total derivatives (`DefectLast.lean`).

* `defectMap` is this map on the interactions on the defect. A letter `(i, p)` on the defect is the
  bulk field `φ_i` with the normal derivative `∂^p` (`liftJets`). Its value on a word is
  `defectMap_word`.
* `bulkMap` is this map on the interactions in the bulk, if the last vertex is in the bulk. Its
  value on a word is `bulkMap_word`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect LoopPolynomial

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R)
  (a : Fin l → Jet ι r)

/-- The normal derivative `∂^p` of the letter `z = (i, p)`, as a monomial in the `h+r` holomorphic
derivatives of the bulk. -/
def normalMonomial (h : ℕ) (z : Jet ι r) : MvPolynomial (Fin (h+r)) ℂ :=
  ∏ i, MvPolynomial.X (Fin.natAdd h i) ^ z.2 i

/-- A polynomial in the derivatives along the defect of the letters `a i` of the defect, as a
polynomial in the derivatives of the bulk fields in these letters: it is multiplied by the normal
derivatives of the letters. -/
def liftJets (h : ℕ) (a : Fin l → Jet ι r) : Jets (Fin l) h →ₗ[ℂ] Jets (Fin l) (h+r) :=
  (LinearMap.mulRight ℂ (tensorJets (normalMonomial h ∘ a))).comp
    (rename (Prod.map id (Fin.castAdd r))).toLinearMap

/-- The value of `liftJets` on a product of polynomials `u i`, one for each letter, is a product of
the same kind. The polynomial of the letter `a i` is `u i`, times the normal derivative of this
letter. -/
theorem lift_tensor (u : Fin l → MvPolynomial (Fin h) ℂ) :
    liftJets h a (tensorJets u) =
      tensorJets (fun i => rename (Fin.castAdd r) (u i) * normalMonomial h (a i)) := by
  simp only [liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,tensorJets,map_prod,map_mul,Finset.prod_mul_distrib,rename_rename]
  rfl

/-- A total derivative along the defect becomes the total derivative of the bulk in this
direction. -/
theorem lift_total (j : Fin h) (P : Jets (Fin l) h) :
    liftJets h a (total j * P) = total (Fin.castAdd r j) * liftJets h a P := by
  simp only [liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,total,map_mul,map_sum,rename_X,mul_assoc]
  rfl


/-- The amplitude with letters of the defect at the last vertex is graded symmetric in these letters
and zero on total derivatives along the defect. -/
def defectRule (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) :
    SymbolRule (fun i : Jet ι r => G.odd i.1) h (Response σ R) where
  act := fun a => (last G φ ℏ L D x b (Prod.fst ∘ a)).comp (liftJets h a)
  swap := by
    intro m a u i j hij
    simp only [LinearMap.comp_apply,lift_tensor]
    exact last_swap G φ ℏ L D x b (Prod.fst ∘ a) hG (by omega)
      (fun i => rename (Fin.castAdd r) (u i) * normalMonomial h (a i)) i j hij
  total_zero := by
    intro m a p P
    rw [LinearMap.comp_apply,lift_total]
    exact last_total G φ ℏ L D x b _ hc hL hn hd (Fin.castAdd r p) (fun _ => p.isLt) _

variable (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)

/-- **The amplitude as a linear map on the interactions on the defect** at the last vertex, for the
words `x v` at the other vertices. -/
def defectMap (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) : Local G.odd h r →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := Pairing.Defect.labels G.odd h t r)
    (defectRule G φ ℏ L D x b hG hc hL hn hd)

/-- The value of `defectMap` on the class of a word `y` of letters on the defect: `y` is written as
a word of bulk fields. -/
theorem defectMap_word (y : JetWord (Jet ι r) h) :
    defectMap G φ ℏ L D x b hG hc hL hn hd ((Pairing.Defect.labels G.odd h t r).wordClass y) =
      last G φ ℏ L D x b (liftWord y).label (tensorJets (liftWord y).jet) := by
  refine (PairingData.descend_word (G := Pairing.Defect.labels G.odd h t r)
    (defectRule G φ ℏ L D x b hG hc hL hn hd) y).trans ?_
  change last G φ ℏ L D x b _ (liftJets h y.label (tensorJets y.jet)) = _
  rw [lift_tensor]
  rfl

/-- The value of `defectMap` on the interaction of a polynomial `P` in the momenta of the bulk
fields `z i` is the value of `last` on `P`. -/
theorem defectMap_pack (z : Fin l → ι) (hl : 0 < l) (P : Jets (Fin l) (h+r)) :
    defectMap G φ ℏ L D x b hG hc hL hn hd (pack G.odd h t r z hl P) =
      last G φ ℏ L D x b z P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,pack_monomial G z hl d]
    erw [defectMap_word,lift_packed]
    simp only [tensor_separate]

/-- **The amplitude as a linear map on the interactions in the bulk** at the last vertex, for the
words `x v` at the other vertices. The last vertex is in the bulk. -/
def bulkMap (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D) : In G.odd (h+r) →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := G) (bulkRule G φ ℏ L D x b hG hc hL hn hd hu)

/-- The value of `bulkMap` on the class of a word `y` of bulk fields is the value of `last` on this
word. -/
theorem bulkMap_word (hu : Fin.last _ ∉ D) (y : JetWord ι (h+r)) :
    bulkMap G φ ℏ L D x b hG hc hL hn hd hu (G.wordClass y) =
      last G φ ℏ L D x b y.label (tensorJets y.jet) := by
  rw [bulkMap,PairingData.descend_word]
  rfl

end HTProof.Pairing.Marked
end
