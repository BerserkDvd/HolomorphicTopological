module

public import HTProof.Analysis.TupleSums
public import HTProof.Fields.IntrinsicInputKernel
public import HTProof.Fields.IntrinsicWordSum

/-!
# Sums over all choices of words at the vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let `K` be a `JetKernel`, a function of the
letters at the vertices which is zero on total derivatives. The words `z` at the vertices have
coefficients in the algebra of the parameters.

* `phase` is the Koszul sign for moving the coefficients of the words to the right of all letters,
  and `signedValue` is the value of `K` for the words `z`, times this sign.
* `actions`: as a function of the word at one vertex, `signedValue` is given by two linear maps which
  are zero on total derivatives, one for the words of the bulk and one for the words on the defect.
  If `K.Exchanges` holds, both respect the exchange of letters.
* `rule`: this value times the ordered product of the coefficients.
* `ordered_congr`: **the sum of `rule` over all choices of the terms of two couplings does not depend
  on their presentations by words**, if `K.Exchanges` holds. Without this condition it depends only
  on the letters with their derivatives (`jetData`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic

namespace WordSum
open Operator JetWord Koszul TensorProduct Graph.Defect
open scoped Classical
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

/-- The multiplication of an element of `V ⊗ R` by `p b q` on the right, as a bilinear map of this
element and of `b`. -/
def weight (V : Type) [AddCommGroup V] [Module ℂ V] (p q : R) :
    (V ⊗[ℂ] R) →ₗ[ℂ] R →ₗ[ℂ] V ⊗[ℂ] R :=
  ((LinearMap.lTensorHom V).comp ((LinearMap.mul ℂ R).flip.comp
    ((LinearMap.mulRight ℂ q).comp (LinearMap.mulLeft ℂ p)))).flip

/-- The value on a simple tensor. -/
theorem weight_tmul {V : Type} [AddCommGroup V] [Module ℂ V] (p q : R) (x : V) (a b : R) :
    weight V p q (x ⊗ₜ[ℂ] a) b = x ⊗ₜ[ℂ] (a * (p * b * q)) := rfl

/-- The Koszul sign for moving the coefficients of all words to the right of all letters. There are
`f i` odd letters at the vertex `i`, and the parity of the coefficient there is `f i` plus the
dimension of the vertex, as for a coupling. -/
def phase (h t r s : ℕ) (D : Finset (Fin (n+1))) (f : Fin (n+1) → ℕ) :=
  koszulPairs (fun i j => interchange (f i + width D h t r s i) (f j)) (indices Finset.univ)

end WordSum

namespace JetKernel
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Koszul TensorProduct Lambda Function
variable {ι κ M : Type} [AddCommGroup M] [Module ℂ M] {n m k l h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (K : JetKernel G A n M)

open WordSum

/-- The value for the words `z`, times the Koszul sign for moving their coefficients to the right of
all letters. The set of the vertices on the defect is determined by the words. -/
def signedValue (z : Fin (n+1) → WordSum.Letter ι κ h r) :=
  let x := flatten ∘ z
  phase h t r s (marked z) (degree (Sum.elim G.odd A.odd) ∘ x) •
    K.value (marked z) x

variable (z : Fin (n+1) → WordSum.Letter ι κ h r) (v : Fin (n+1))

variable (G A) in
/-- The Koszul sign `phase` if there are `j` odd letters at the vertex `v` and the other words are
those of `z`. -/
def crossing (D : Finset (Fin (n+1))) (j : ℕ) :=
  phase h t r s D (update (degree (Sum.elim G.odd A.odd) ∘ (flatten ∘ z)) v j)

/-- The value with the word `y` of the bulk at the vertex `v`. -/
theorem signed_bulk (y : JetWord ι (h+r)) :
    signedValue K (update z v (.inl y)) =
    crossing G A z v ((marked z).erase v) (degree G.odd y) •
      value K ((marked z).erase v) (update (flatten ∘ z) v (bulkWord κ y)) := by
  have hm : marked (update z v (.inl y)) = (marked z).erase v := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update]
  rfl

/-- The value with the word `y` on the defect at the vertex `v`. -/
theorem signed_defect (y : JetWord (Label ι κ r) h) :
    signedValue K (update z v (.inr y)) =
    crossing G A z v (insert v (marked z)) (degree (theory G.odd A r).odd y) •
      value K (insert v (marked z)) (update (flatten ∘ z) v (defectWord y)) := by
  have hm : marked (update z v (.inr y)) = insert v (marked z) := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update,← defect_degree]
  rfl

/-- As a function of the word at the vertex `v` the value `signedValue` is given by a `JetAction`
for the words of the bulk and one for the words on the defect. If the condition `Exchanges` holds,
both respect the exchange of letters. -/
def HasActions : Prop :=
  ∃ (B : JetAction ι (h+r) M)
    (Y : JetAction (Label ι κ r) h M),
    (∀ y, signedValue K (update z v (.inl y)) = B.eval y) ∧
    (∀ y, signedValue K (update z v (.inr y)) = Y.eval y) ∧
    (K.Exchanges → B.Exchanges G.odd ∧ Y.Exchanges (theory G.odd A r).odd)

/-- The same if the vertices before `v` and the vertices after `v` are listed in order by `e` and
`d`. -/
theorem actions_split
    (e : Fin k ↪o Fin (n+1)) (d : Fin m ↪o Fin (n+1))
    (he : ∀ i, e i < v) (hd : ∀ i, v < d i)
    (se : ∀ i, i < v → ∃ j, e j = i) (sd : ∀ i, v < i → ∃ j, d j = i) :
    HasActions K z v := by
  let X := (flatten ∘ z) ∘ e
  let Z := (flatten ∘ z) ∘ d
  let u := e ∘ JetWord.owner X
  let w := d ∘ JetWord.owner Z
  have hu (i) : u i < v := he _
  have hw (i) : v < w i := hd _
  have hm := owners_mono hu hw (e.monotone.comp (monotone_owner X))
    (d.monotone.comp (monotone_owner Z))
  have hr (D : Finset (Fin (n+1))) (y : JetWord (ι ⊕ κ) (h+r)) :=
    (reads_unique _ _ _ _ (hm y.len) (reads_updated (flatten ∘ z) y e d he hd se sd)
      (fun {_} W a x _ => symbol K D W a (tensorJets x))).symm
  refine ⟨bulkAction K ((marked z).erase v) u v w (JetWord.labels X)
      (JetWord.labels Z) (jets X) (jets Z) (fun i => (hu i).ne) (fun i => (hw i).ne')
      (by simp) (crossing G A z v ((marked z).erase v)),
    defectAction K (insert v (marked z)) u v w (JetWord.labels X)
      (JetWord.labels Z) (jets X) (jets Z) (fun i => (hu i).ne) (fun i => (hw i).ne')
      (crossing G A z v (insert v (marked z))),?_,?_,?_⟩
  · intro y
    rw [signed_bulk]
    simp only [JetAction.eval,bulkAction,LinearMap.smul_apply,window,LinearMap.comp_apply,fill_tensor]
    exact congrArg (crossing G A z v ((marked z).erase v) (degree G.odd y) • ·)
      (hr _ (bulkWord κ y))
  · intro y
    rw [signed_defect]
    simp only [JetAction.eval,defectAction,LinearMap.smul_apply,window,LinearMap.comp_apply,
      Marked.lift_tensor,fill_tensor]
    exact congrArg (crossing G A z v (insert v (marked z)) (degree (theory G.odd A r).odd y) • ·)
      (hr _ (defectWord y))
  · exact fun he => ⟨bulk_exchange _ _ _ _ _ _ _ _ _ _ _ hm he _ _,
      defect_exchange _ _ _ _ _ _ _ _ _ _ _ hm he _⟩

/-- **The dependence of the value on the word at the vertex `v` is given by linear maps** which are
zero on total derivatives, for every vertex `v`. -/
theorem actions : HasActions K z v := by
  let e := (Finset.Iio v).orderEmbOfFin rfl
  let d := (Finset.Ioi v).orderEmbOfFin rfl
  have he (i) : e i < v := Finset.mem_Iio.mp ((Finset.Iio v).orderEmbOfFin_mem rfl i)
  have hd (i) : v < d i := Finset.mem_Ioi.mp ((Finset.Ioi v).orderEmbOfFin_mem rfl i)
  have se (i) (hi : i < v) : ∃ j, e j = i := by
    change i ∈ Set.range e
    rw [show Set.range e = ↑(Finset.Iio v) from Finset.range_orderEmbOfFin _ _]
    exact Finset.mem_Iio.mpr hi
  have sd (i) (hi : v < i) : ∃ j, d j = i := by
    change i ∈ Set.range d
    rw [show Set.range d = ↑(Finset.Ioi v) from Finset.range_orderEmbOfFin _ _]
    exact Finset.mem_Ioi.mpr hi
  exact actions_split K z v e d he hd se sd



section
variable {V R : Type} [AddCommGroup V] [Module ℂ V] [Ring R] [Algebra ℂ R]
  (F : JetKernel G A n (V ⊗[ℂ] R)) {P : Parameters R}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B B' : Presentation G P (h+r+(t+s)) g)
  (Y Y' : Presentation (theory G.odd A r) P (h+t) δ)

/-- The value for the words `z`, multiplied on the right by the ordered product of their
coefficients. -/
def rule (z : Fin (n+1) → WordSum.Letter ι κ h r) : R →ₗ[ℂ] V ⊗[ℂ] R :=
  weight V 1 1 (F.signedValue z)

/-- The value for the words `z` if the product of their coefficients is `p b q`, as a function of
the coefficient `b` of one of them. -/
theorem rule_apply (z : Fin (n+1) → WordSum.Letter ι κ h r) (p b q : R) :
    F.rule z (p*b*q) = weight V p q (F.signedValue z) b := by
  rw [rule]
  generalize F.signedValue z = a
  induction a using TensorProduct.inductionOn
  · rw [weight_tmul,weight_tmul,one_mul,mul_one]
  · rename_i x y hx hy
    simp only [map_add,LinearMap.add_apply,hx,hy]

/-- **The sum over all choices of words does not depend on the presentations** `B`, `Y` and `B'`,
`Y'` of the couplings `g` and `δ`, if the condition `Exchanges` holds, or if the presentations have
the same letters with their derivatives. -/
theorem ordered_congr
    (he : (B.jetData = B'.jetData ∧ Y.jetData = Y'.jetData) ∨ F.Exchanges) :
    sumTuples (letter B Y) (Sum.elim B.coeff Y.coeff) F.rule =
      sumTuples (letter B' Y') (Sum.elim B'.coeff Y'.coeff) F.rule := by
  apply sumTuples_congr_slots
  intro z v p q
  obtain ⟨X,T,hX,hT,hs⟩ := F.actions z v
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [JetKernel.rule_apply,WordSum.letter,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr,hX,hT]
  rcases he with ⟨hb,hy⟩ | he
  · exact congrArg₂ (· + ·) (X.sum_eq _ hb) (T.sum_eq _ hy)
  · exact congrArg₂ (· + ·) (X.sum_eq_of_exchange _ (hs he).1 B B')
      (T.sum_eq_of_exchange _ (hs he).2 Y Y')

end
end HTProof.Pairing.Defect.Intrinsic.JetKernel
end
