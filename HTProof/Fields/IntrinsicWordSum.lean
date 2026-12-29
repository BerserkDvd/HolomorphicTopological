module

public import HTProof.Analysis.TupleSums
public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.IntrinsicTarget

/-!
# The mixed part of the vector field as a function of the words

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part of the vector field on the
coupling of the defect is the sum over the tight graphs with bulk and defect vertices. It is a sum
over the tuples of words of the two couplings. The contribution of a tuple depends on the
coefficients `c_i` of the words only through their product `c_0 ⋯ c_n` in the order of the vertices.
It is a linear function `rule` of this product, which is determined by the words (`tuple`). The sign
for moving the coefficients past the letters is also determined by the words, because the total
parity of a word and its coefficient is fixed (`collect_eq`).

So the terms with `k+2` vertices have the general form `sumTuples` of a sum over tuples
of words with coefficients (`order`). In this form the sums for different presentations of the
couplings are compared.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph.Defect (width)
open scoped Classical
open Operator Koszul TensorProduct
namespace WordSum
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s n : ℕ}

/-- **The sign of the coefficients depends only on the words.** The number `f i` is the parity of
the word `i`, `u i` that of its coefficient, and `d i` that of both together. The product
`collect f u c` of the coefficients, with the sign for moving them past the words, is the product in
the order of the vertices times a sign which depends only on `f` and `d`. -/
theorem collect_eq (f u d : Fin n → ℕ) (hu : Profile f u d) (c : Fin n → R) :
    collect f u c Finset.univ =
      koszulPairs (fun i j => interchange (f i + d i) (f j)) (indices Finset.univ) •
        (List.ofFn c).prod := by
  have he : (fun i j => interchange (u i) (f j)) =
      (fun i j => interchange (f i + d i) (f j)) := by
    funext i j
    have hp : (-1 : ℂ)^(f i + d i) = (-1 : ℂ)^u i := by
      rw [pow_add,← hu i,pow_add,← mul_assoc,negOne_sq,one_mul]
    rw [interchange,interchange,pow_mul,pow_mul,hp]
  rw [collect,he,indices_univ,List.map_ofFn,Function.comp_id]

/-- The word at one vertex: a word of the bulk theory or a word on the defect. -/
abbrev Letter (ι κ : Type) (h r : ℕ) :=
  JetWord ι (h+r) ⊕ JetWord (Label ι κ r) h

/-- The word at a vertex, written in the fields of the bulk and of the defect. -/
def flatten : Letter ι κ h r → JetWord (ι ⊕ κ) (h+r) := Sum.elim (bulkWord κ) defectWord

section Rule
open JetWord
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (χ : Orientation) (hc : 0 < r+s) (ℏ : R)

/-- The contribution of a matching `p` of the letters of the words `x` to the vector field, as a
linear function of the product of the coefficients. -/
def kernel (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (p : Matching (JetWord.owner x)) :
    R →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let y := JetWord.labels x
    let C := colors D (JetWord.owner x) y p
    let z := realize A (y ∘ freeLabel p) hp.2 G.odd
      (outputSymbol D hd hu (freeOwner p) (graph p) hp.1 C (allowed D _ y p) hc t
        (differences _ _ _ (arrange p (tensorJets (jets x)))))
    (χ D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D (JetWord.owner x) y) p) •
      (TensorProduct.mk ℂ _ R z).comp (LinearMap.mulLeft ℂ (ℏ ^ loops (n+1) p.val.card))
  else 0

/-- The contribution of a matching is the value of `kernel` at the product of the coefficients, with
the sign for moving them past the letters. -/
theorem kernel_collect (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    etaTerm D hd hu hc G A χ ℏ x u c p =
      kernel G A χ hc ℏ D hd hu x p (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) := by
  unfold kernel etaTerm
  split <;> rfl

/-- **The contribution of the words `z`** at `n+1` vertices to the vector field, as a linear
function of the product of their coefficients: the sum of `kernel` over all matchings, with the sign
for moving the coefficients past the letters. It is zero if the vertices are all in the bulk or all
on the defect. -/
def rule (z : Fin (n+1) → Letter ι κ h r) : R →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  let x := flatten ∘ z
  let f := degree (Sum.elim G.odd A.odd) ∘ x
  let D := marked z
  if hp : D.Nonempty ∧ Dᶜ.Nonempty then
    let sign := koszulPairs (fun i j => interchange (f i + width D h t r s i) (f j))
      (indices Finset.univ)
    sign • ∑ p, kernel G A χ hc ℏ D hp.1 hp.2 x p
  else 0

end Rule

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (hc : 0 < r+s)

/-- The words of the presentations `B` of the bulk coupling and `Y` of the coupling on the
defect. -/
def letter : B.Index ⊕ Y.Index → Letter ι κ h r := Sum.map B.word Y.word

/-- The contribution of a tuple of terms is the value of `rule` at the product of the coefficients
in the order of the vertices. -/
theorem tuple (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    etaTuple B Y χ hc e = rule G A χ hc P.hbar (letter B Y ∘ e)
      (List.ofFn (Sum.elim B.coeff Y.coeff ∘ e)).prod := by
  have hm : marked (letter B Y ∘ e) = marked e := by
    ext i
    simp only [marked,Finset.mem_filter,Function.comp_apply]
    unfold letter
    cases e i <;> rfl
  have hw : flatten ∘ (letter B Y ∘ e) =
      Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> rfl
  unfold etaTuple rule
  dsimp only
  simp only [hm]
  rw [hw]
  split
  · rw [LinearMap.smul_apply,LinearMap.sum_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kernel_collect,collect_eq _ _ _ (tuple_profile B Y e),map_smul]
  · rfl

/-- The terms with `k+2` vertices of the mixed part of the vector field, as a sum over tuples of
words with coefficients. -/
theorem order (k : ℕ) :
    etaOrder B Y χ hc k =
      (Nat.factorial (k+2) : ℂ)⁻¹ • sumTuples (letter B Y)
        (Sum.elim B.coeff Y.coeff) (rule (n := k+1) G A χ hc P.hbar) := by
  simp only [etaOrder,sumTuples,tuple]

end WordSum
end HTProof.Pairing.Defect.Intrinsic
end
