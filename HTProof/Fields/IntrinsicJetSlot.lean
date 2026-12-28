module

public import HTProof.Fields.IntrinsicJetRule
public import HTProof.Fields.IntrinsicJetExchange

/-!
# Partial evaluation in either type of vertex

The two actions use the same surrounding letters. The selected owner is
unmarked for the bulk summand and marked for the defect summand.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Koszul TensorProduct Lambda Function
set_option maxHeartbeats 1200000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s k m : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R) (z : Fin (n+1) → Letter ι κ h r) (v : Fin (n+1))

def crossing (D : Finset (Fin (n+1))) (j : ℕ) :=
  phase h t r s D (update (degree (Sum.elim G.odd A.odd) ∘ (flatten ∘ z)) v j)

theorem signed_bulk (y : JetWord ι (h+r)) :
    signedValue G A χ hc ℏ (update z v (.inl y)) =
    crossing G A z v ((marked z).erase v) (degree G.odd y) •
      value G A χ hc ℏ ((marked z).erase v) (update (flatten ∘ z) v (bulkWord κ y)) := by
  have hm : marked (update z v (.inl y)) = (marked z).erase v := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update]
  rfl

theorem signed_defect (y : JetWord (Label ι κ r) h) :
    signedValue G A χ hc ℏ (update z v (.inr y)) =
    crossing G A z v (insert v (marked z)) (degree (theory G.odd A r).odd y) •
      value G A χ hc ℏ (insert v (marked z)) (update (flatten ∘ z) v (defectWord y)) := by
  have hm : marked (update z v (.inr y)) = insert v (marked z) := by
    ext i
    by_cases hi : i = v <;> simp [marked,hi]
  rw [signedValue]
  rw [hm,comp_update,comp_update,← defect_degree]
  rfl

def HasActions : Prop :=
  ∃ (B : JetAction ι (h+r) (Local G.odd A r ⊗[ℂ] R))
    (Y : JetAction (Label ι κ r) h (Local G.odd A r ⊗[ℂ] R)),
    (∀ y, signedValue G A χ hc ℏ (update z v (.inl y)) = B.eval y) ∧
    (∀ y, signedValue G A χ hc ℏ (update z v (.inr y)) = Y.eval y) ∧
    (Adjacent G A χ hc ℏ n → B.Exchanges G.odd ∧ Y.Exchanges (theory G.odd A r).odd)

theorem actions_split
    (e : Fin k ↪o Fin (n+1)) (d : Fin m ↪o Fin (n+1))
    (he : ∀ i, e i < v) (hd : ∀ i, v < d i)
    (se : ∀ i, i < v → ∃ j, e j = i) (sd : ∀ i, v < i → ∃ j, d j = i) :
    HasActions G A χ hc ℏ z v := by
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
      (fun {_} W a x _ => symbol G A χ hc ℏ D W a (tensorJets x))).symm
  refine ⟨bulkAction G A χ hc ℏ ((marked z).erase v) u v w (JetWord.labels X)
      (JetWord.labels Z) (jets X) (jets Z) (fun i => (hu i).ne) (fun i => (hw i).ne')
      (by simp) (crossing G A z v ((marked z).erase v)),
    defectAction G A χ hc ℏ (insert v (marked z)) u v w (JetWord.labels X)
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
  · intro H
    exact ⟨bulk_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm H _ _,
      defect_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm H _⟩

theorem actions : HasActions G A χ hc ℏ z v := by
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
  exact actions_split G A χ hc ℏ z v e d he hd se sd

end HTProof.Pairing.Defect.Intrinsic.WordSum
end
