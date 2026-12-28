module

public import HTProof.Fields.IntrinsicInputKernel
public import HTProof.Fields.DeformationSlots

/-!
# Both kinds of input descend for an arbitrary jet kernel
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.JetKernel
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Koszul TensorProduct Lambda Function
variable {ι κ M : Type} [AddCommGroup M] [Module ℂ M] {n m k l h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (K : JetKernel G A n M)
open HTProof.Pairing.Defect.Intrinsic.WordSum

def signedValue (z : Fin (n+1) → WordSum.Letter ι κ h r) :=
  let x := flatten ∘ z
  phase h t r s (marked z) (degree (Sum.elim G.odd A.odd) ∘ x) •
    K.value (marked z) x

variable (z : Fin (n+1) → WordSum.Letter ι κ h r) (v : Fin (n+1))

theorem signed_bulk (y : JetWord ι (h+r)) :
    signedValue K (update z v (.inl y)) =
    WordSum.crossing G A z v ((marked z).erase v) (degree G.odd y) •
      value K ((marked z).erase v) (update (flatten ∘ z) v (bulkWord κ y)) := by
  have hm : marked (update z v (.inl y)) = (marked z).erase v := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update]
  rfl

theorem signed_defect (y : JetWord (Label ι κ r) h) :
    signedValue K (update z v (.inr y)) =
    WordSum.crossing G A z v (insert v (marked z)) (degree (theory G.odd A r).odd y) •
      value K (insert v (marked z)) (update (flatten ∘ z) v (defectWord y)) := by
  have hm : marked (update z v (.inr y)) = insert v (marked z) := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update,← defect_degree]
  rfl

def HasActions : Prop :=
  ∃ (B : JetAction ι (h+r) M)
    (Y : JetAction (Label ι κ r) h M),
    (∀ y, signedValue K (update z v (.inl y)) = B.eval y) ∧
    (∀ y, signedValue K (update z v (.inr y)) = Y.eval y) ∧
    (B.Exchanges G.odd ∧ Y.Exchanges (theory G.odd A r).odd)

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
      (by simp) (WordSum.crossing G A z v ((marked z).erase v)),
    defectAction K (insert v (marked z)) u v w (JetWord.labels X)
      (JetWord.labels Z) (jets X) (jets Z) (fun i => (hu i).ne) (fun i => (hw i).ne')
      (WordSum.crossing G A z v (insert v (marked z))),?_,?_,?_⟩
  · intro y
    rw [signed_bulk]
    simp only [JetAction.eval,bulkAction,LinearMap.smul_apply,window,LinearMap.comp_apply,fill_tensor]
    exact congrArg (WordSum.crossing G A z v ((marked z).erase v) (degree G.odd y) • ·)
      (hr _ (bulkWord κ y))
  · intro y
    rw [signed_defect]
    simp only [JetAction.eval,defectAction,LinearMap.smul_apply,window,LinearMap.comp_apply,
      Marked.lift_tensor,fill_tensor]
    exact congrArg (WordSum.crossing G A z v (insert v (marked z)) (degree (theory G.odd A r).odd y) • ·)
      (hr _ (defectWord y))
  · exact ⟨bulk_exchange _ _ _ _ _ _ _ _ _ _ _ hm _ _,
      defect_exchange _ _ _ _ _ _ _ _ _ _ _ hm _⟩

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

def rule (z : Fin (n+1) → WordSum.Letter ι κ h r) : R →ₗ[ℂ] V ⊗[ℂ] R :=
  weight V 1 1 (F.signedValue z)

theorem rule_apply (z : Fin (n+1) → WordSum.Letter ι κ h r) (p b q : R) :
    F.rule z (p*b*q) = weight V p q (F.signedValue z) b := by
  rw [rule]
  generalize F.signedValue z = a
  induction a using TensorProduct.inductionOn
  · rw [weight_tmul,weight_tmul,one_mul,mul_one]
  · rename_i x y hx hy
    simp only [map_add,LinearMap.add_apply,hx,hy]

theorem ordered_congr :
    Defect.WordSum.ordered (letter B Y) (Sum.elim B.coeff Y.coeff) F.rule =
      Defect.WordSum.ordered (letter B' Y') (Sum.elim B'.coeff Y'.coeff) F.rule := by
  apply Defect.WordSum.congr_slots
  intro z v p q
  obtain ⟨X,T,hX,hT,hx,ht⟩ := F.actions z v
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [JetKernel.rule_apply,WordSum.letter,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr,hX,hT]
  exact congrArg₂ (· + ·) (X.sum_eq_of_exchange _ hx B B') (T.sum_eq_of_exchange _ ht Y Y')

end
end HTProof.Pairing.Defect.Intrinsic.JetKernel
end
