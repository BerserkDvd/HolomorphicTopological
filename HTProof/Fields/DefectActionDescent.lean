module

public import HTProof.Fields.DefectFinalSlot

/-!
# The action depends only on the two couplings

Layer F, for statement D2 of `SPEC.md` with a defect (section 7), for the action of
`DefectOriented.lean`. It is defined for presentations of the couplings `g` in the bulk and `δ` on
the defect, that is, for finite sums of words. It does not depend on the presentations
(`action_congr`). The proof compares two pairs of presentations in their union (`combine`). There
the sum over the tuples of words is linear in each word, as an interaction (`value_slot`), so it
depends only on the sum of the words (`order_congr`). This also holds for the sums over the upper
faces.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {radius : Λ} (hradius : 0 < radius) {L : ℝ} (hL : 0 < L)

section
variable {A : Type} {H T d : ℕ} {F : PairingData A H T} {a b : F.SpaceAt P d}

/-- The presentation of the sum `a + b` of two couplings by the words of both. -/
def combine (X : Presentation F P d a) (Z : Presentation F P d b) :
    Presentation F P d (a+b) where
  Index := X.Index ⊕ Z.Index
  finite := inferInstance
  word := Sum.elim X.word Z.word
  parity := Sum.elim X.parity Z.parity
  coeff := Sum.elim X.coeff Z.coeff
  degree_eq i := by cases i with
    | inl j => exact X.degree_eq j
    | inr j => exact Z.degree_eq j
  mem i := by cases i with
    | inl j => exact X.mem j
    | inr j => exact Z.mem j
  homogeneous i := by cases i with
    | inl j => exact X.homogeneous j
    | inr j => exact Z.homogeneous j
  presents := by
    change F.present (Sum.elim X.word Z.word) (Sum.elim X.coeff Z.coeff) = a.val + b.val
    rw [PairingData.present,Fintype.sum_sum_type,← X.presents,← Z.presents]
    rfl
end

variable (B' : Presentation G P (h+r+(t+s)) g)
  (Y' : Presentation (labels G.odd h t r) P (h+t) δ)

/-- The words of the two couplings, as pairs of interactions, add up to the pair of the
couplings. -/
theorem element_sum :
    ∑ i, element B Y i = (g.val,δ.val) := by
  rw [Fintype.sum_sum_type,← B.presents,← Y.presents]
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,element,PairingData.present,PairingData.wordClass]
  rfl

/-- The set of the vertices on the defect does not change under maps which take words in the bulk to
words in the bulk and words on the defect to words on the defect. -/
theorem marked_map {α β γ ε : Type} (f : α → γ) (g : β → ε) (x : Fin n → α ⊕ β) :
    marked (Sum.map f g ∘ x) = marked x := by
  ext i
  rw [marked,marked,Finset.mem_filter,Finset.mem_filter,Function.comp_apply]
  cases x i <;> rfl

/-- The contribution of a tuple of words does not change if the words are taken from larger
presentations. -/
theorem value_map {g' : G.SpaceAt P (h+r+(t+s))} {δ' : Coupling G.odd P h t r}
    (X : Presentation G P (h+r+(t+s)) g')
    (Z : Presentation (labels G.odd h t r) P (h+t) δ')
    (f : B.Index → X.Index) (j : Y.Index → Z.Index)
    (hw : X.word ∘ f = B.word) (hu : X.parity ∘ f = B.parity) (hb : X.coeff ∘ f = B.coeff)
    (hz : Z.word ∘ j = Y.word) (hv : Z.parity ∘ j = Y.parity) (hc' : Z.coeff ∘ j = Y.coeff)
    (x : Fin (n+1) → B.Index ⊕ Y.Index) :
    value φ X Z (Sum.map f j ∘ x) radius = value φ B Y x radius := by
  have hm {Q : Type} (a : X.Index → Q) (b : Z.Index → Q) :
      Sum.elim a b ∘ (Sum.map f j ∘ x) = Sum.elim (a ∘ f) (b ∘ j) ∘ x := by
    funext i
    simp only [Function.comp_apply]
    cases x i <;> rfl
  rw [value,value,marked_map,words,words,parities,parities,coefficients,coefficients,
    hm,hm,hm,hw,hu,hb,Function.comp_assoc liftWord Z.word j,hz,hv,hc']

include hG hc hradius in
/-- **The sum over all tuples of `n+1` words does not depend on the presentations** of the two
couplings, for `n > 0`. -/
theorem order_congr (hn : 0 < n) :
    ∑ x : Fin (n+1) → B.Index ⊕ Y.Index, value φ B Y x radius =
      ∑ x : Fin (n+1) → B'.Index ⊕ Y'.Index, value φ B' Y' x radius := by
  let X := combine B B'
  let Z := combine Y Y'
  let f : B.Index ⊕ Y.Index → X.Index ⊕ Z.Index := Sum.map Sum.inl Sum.inl
  let j : B'.Index ⊕ Y'.Index → X.Index ⊕ Z.Index := Sum.map Sum.inr Sum.inr
  have hf (i) : element X Z (f i) = element B Y i := by cases i <;> rfl
  have hj (i) : element X Z (j i) = element B' Y' i := by cases i <;> rfl
  have he : ∑ i, element X Z (f i) = ∑ i, element X Z (j i) := by
    simp only [hf,hj,element_sum]
    rfl
  have hh := sum_tuples_eq (element X Z) f j he
    (fun e : Fin (n+1) → X.Index ⊕ Z.Index => value φ X Z e radius)
    (fun e => value_slot φ X Z hG hc hradius e hn)
  have ha (x : Fin (n+1) → B.Index ⊕ Y.Index) :
      value φ X Z (f ∘ x) radius = value φ B Y x radius :=
    value_map φ B Y X Z Sum.inl Sum.inl rfl rfl rfl rfl rfl rfl x
  have hb (x : Fin (n+1) → B'.Index ⊕ Y'.Index) :
      value φ X Z (j ∘ x) radius = value φ B' Y' x radius :=
    value_map φ B' Y' X Z Sum.inr Sum.inr rfl rfl rfl rfl rfl rfl x
  simpa only [ha,hb] using hh

include hG hc hL in
/-- The sum over the graphs in the action does not depend on the presentations of the couplings. -/
theorem volumes_congr (b : ℕ) :
    (volumes φ B Y b).effective L = (volumes φ B' Y' b).effective L := by
  rw [volumes_eq,volumes_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [order_congr φ B Y hG hc hL B' Y' (Nat.succ_pos k)]

include hL in
/-- **The action at the scale `L` does not depend on the presentations** of the couplings. -/
theorem action_congr :
    action φ B Y hG hc L = action φ B' Y' hG hc L := by
  rw [action,action,volumes_congr φ B Y hG hc hL B' Y']

end HTProof.Pairing.Defect.Oriented
end
