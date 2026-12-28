module

public import HTProof.Fields.IntrinsicVector
public import HTProof.Fields.QuantumFlow

/-!
# The intrinsic mixed vector under base change

We compare finite homogeneous presentations by an injection of the
target indices into the source indices. Deleted terms must have zero
coefficient after the change of parameters. This covers both padding
and shrinking the support of a point in word coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator Koszul TensorProduct Quantum

variable {ι κ R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {h t r s H T d n : ℕ} {P : Parameters R} {Q : Parameters S}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  {g' : G.SpaceAt Q (h+r+(t+s))} {δ' : Coupling G.odd A Q r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (B' : Presentation G Q (h+r+(t+s)) g')
  (Y' : Presentation (theory G.odd A r) Q (h+t) δ')
  (χ : Orientation) (hc : 0 < r+s)

/-- A tuple with at least `P.bound` entries does not contribute. -/
theorem tuple_cutoff (e : Fin (n+1) → B.Index ⊕ Y.Index) (hn : P.bound ≤ n+1) :
    etaTuple B Y χ hc e = 0 := by
  have hm (i) : (Sum.elim B.coeff Y.coeff ∘ e) i ∈ P.ideal := by
    rw [Function.comp_apply]
    cases e i with
    | inl j => exact B.mem j
    | inr j => exact Y.mem j
  unfold etaTuple
  split
  · refine Finset.sum_eq_zero fun p _ => ?_
    unfold etaTerm
    split
    · dsimp only
      rw [collect_cutoff _ _ _ P.nil hm hn,mul_zero,tmul_zero,smul_zero]
    · rfl
  · rfl

theorem mixed_bound {b : ℕ} (hb : P.bound ≤ b) :
    mixedEta B Y χ hc = ∑ k ∈ Finset.range (b-2), etaOrder B Y χ hc k := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hb 2)) ?_
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [etaOrder,Finset.sum_eq_zero fun e _ => tuple_cutoff B Y χ hc e (by omega),smul_zero]

variable (f : Change P Q)

structure Restricts {F : PairingData ι H T} {x : F.SpaceAt P d} {y : F.SpaceAt Q d}
    (U : Presentation F P d x) (V : Presentation F Q d y) where
  index : V.Index ↪ U.Index
  word : ∀ i, U.word (index i) = V.word i
  parity : ∀ i, U.parity (index i) = V.parity i
  coeff : ∀ i, f.alg (U.coeff (index i)) = V.coeff i
  omitted : ∀ i ∉ Set.range index, f.alg (U.coeff i) = 0

theorem tuple_killed (e : Fin (n+1) → B.Index ⊕ Y.Index) (i : Fin (n+1))
    (hz : f.alg (Sum.elim B.coeff Y.coeff (e i)) = 0) :
    f.alg.toLinearMap.lTensor _ (etaTuple B Y χ hc e) = 0 := by
  have h0 (a b : Fin (n+1) → ℕ) :
      f.alg (collect a b (Sum.elim B.coeff Y.coeff ∘ e) Finset.univ) = 0 := by
    rw [collect_map,collect,List.prod_eq_zero,smul_zero]
    exact List.mem_map.mpr ⟨i,(mem_indices _ i).mpr (Finset.mem_univ i),hz⟩
  unfold etaTuple
  split
  · rw [map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold etaTerm
    split
    · rw [map_smul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,map_mul,h0,
        mul_zero,tmul_zero,smul_zero]
    · rw [map_zero]
  · rw [map_zero]

variable {B Y B' Y' f} (u : Restricts f B B') (v : Restricts f Y Y')

set_option maxHeartbeats 600000 in
theorem tuple_restricts (e : Fin (n+1) → B'.Index ⊕ Y'.Index) :
    f.alg.toLinearMap.lTensor _
      (etaTuple B Y χ hc (Sum.map u.index v.index ∘ e)) = etaTuple B' Y' χ hc e := by
  have hm : marked (Sum.map u.index v.index ∘ e) = marked e := by
    ext i
    simp only [marked,Finset.mem_filter,Function.comp_apply]
    cases e i <;> rfl
  have hw : Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘
      (Sum.map u.index v.index ∘ e) =
      Sum.elim (bulkWord κ ∘ B'.word) (defectWord ∘ Y'.word) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> simp [u.word,v.word]
  have hp : Sum.elim B.parity Y.parity ∘ (Sum.map u.index v.index ∘ e) =
      Sum.elim B'.parity Y'.parity ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> simp [u.parity,v.parity]
  have ha : f.alg ∘ (Sum.elim B.coeff Y.coeff ∘ (Sum.map u.index v.index ∘ e)) =
      Sum.elim B'.coeff Y'.coeff ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> simp [u.coeff,v.coeff]
  unfold etaTuple
  simp only [hm,hp]
  rw [hw]
  split
  · rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold etaTerm
    split
    · dsimp only
      rw [map_smul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,map_mul,map_pow,
        f.hbar,collect_map,ha]
    · rw [map_zero]
  · rw [map_zero]

include u v in
theorem mixed_restricts :
    f.alg.toLinearMap.lTensor _ (mixedEta B Y χ hc) = mixedEta B' Y' χ hc := by
  rw [mixed_bound B Y χ hc (le_max_left P.bound Q.bound),
    mixed_bound B' Y' χ hc (le_max_right P.bound Q.bound),map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [etaOrder,etaOrder,map_smul,map_sum]
  congr 1
  let j := u.index.sumMap v.index
  symm
  refine Fintype.sum_of_injective (fun e => j ∘ e)
    (fun _ _ h => funext fun i => j.injective (congrFun h i)) _ _ ?_
    (fun e => (tuple_restricts χ hc u v e).symm)
  intro e he
  by_cases h : ∀ i, e i ∈ Set.range j
  · choose a ha using h
    exact (he ⟨a,funext ha⟩).elim
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply tuple_killed B Y χ hc f e i
  cases heq : e i with
  | inl b =>
    apply u.omitted
    rintro ⟨l,rfl⟩
    exact hi ⟨.inl l,heq.symm⟩
  | inr b =>
    apply v.omitted
    rintro ⟨l,rfl⟩
    exact hi ⟨.inr l,heq.symm⟩

end HTProof.Pairing.Defect.Intrinsic
end
