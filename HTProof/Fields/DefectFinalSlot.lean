module

public import HTProof.Fields.DefectEvaluateTuple
public import HTProof.Fields.DefectExteriorMaps

/-!
# A linear slot of the coupled action

Section 7, D2. The two last-slot maps used in the Ward identity also
evaluate the action on the two summands of a general input.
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
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : Λ} (hL : 0 < L)

variable (x : Fin n → B.Index ⊕ Y.Index) (e : Fin (n+1) → B.Index ⊕ Y.Index)

def value (L : Λ) : Response σ R :=
  if (marked e).Nonempty then
    weightSign L (marked e) h t r s •
      Marked.evaluate G φ P.hbar L (marked e) (words B Y e) (parities B Y e) (coefficients B Y e)
  else 0

section
variable {L : ℝ}

theorem effective_value (hn : 0 < n) :
    volumeSign (marked e) h t r s • (tuple φ B Y e).effective L = value φ B Y e L := by
  rw [tuple,value]
  change _ = if (marked e).Nonempty then volumeSign (marked e) h t r s •
    Marked.evaluate G φ P.hbar L (marked e) (words B Y e) (parities B Y e) (coefficients B Y e) else 0
  split
  · rw [Marked.effective_evaluate _ _ _ _ _ _ _ _ hn]
  · rw [Graph.Defect.Series.effective,map_zero,smul_zero]

theorem volumes_eq (b : ℕ) :
    (volumes φ B Y b).effective L =
      ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
        ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, value φ B Y e L := by
  simp only [volumes,weighted,Graph.Defect.Series.effective,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun z _ => ?_)
  exact effective_value φ B Y z (Nat.succ_pos _)

end

theorem marks_last {α β : Type} (z : Fin n → α ⊕ β) (a : α ⊕ β) :
    marked (finalWord z a) = extended z a.isRight := by
  ext i
  rw [marked,Finset.mem_filter,extended,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finalWord,marked]

include hG hc in
theorem value_perm (π : Equiv.Perm (Fin (n+1))) :
    value φ B Y (e ∘ π.symm) L = value φ B Y e L := by
  have hm (i) : π i ∈ marked (e ∘ π.symm) ↔ i ∈ marked e := by simp [marked]
  have he : marked (e ∘ π.symm) = (marked e).map π.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := π.surjective i
    simp [hm]
  have hp := Marked.permute G φ P.hbar L _ _ π hm hG hc _ _ _ (tuple_profile B Y e)
    (super B Y e)
  rw [value,value]
  simp only [words,parities,coefficients,Function.comp_assoc] at hp ⊢
  rw [hp,he,weightSign,weightSign,faceSign,faceSign,volumeSign,volumeSign,Finset.card_map]
  simp only [Finset.map_nonempty]

abbrev ClassPair (G : PairingData ι (h+r) (t+s)) (R : Type) [Ring R] [Algebra ℂ R] :=
  (In G.odd (h+r) ⊗[ℂ] R) × (Local G.odd h r ⊗[ℂ] R)

def element : B.Index ⊕ Y.Index → ClassPair G R :=
  Sum.elim (fun i => (G.wordClass (B.word i) ⊗ₜ[ℂ] B.coeff i,0))
    (fun i => (0,(labels G.odd h t r).wordClass (Y.word i) ⊗ₜ[ℂ] Y.coeff i))

def applyPair : ClassPair G R →ₗ[ℂ] Response σ R :=
  LinearMap.coprod (applyBulk φ B Y hG hc hL x) (applyDefect φ B Y hG hc hL x)

theorem final_value (hn : 0 < n) (a : B.Index ⊕ Y.Index) :
    value φ B Y (finalWord x a) L = applyPair φ B Y hG hc hL x (element B Y a) := by
  simp only [value,words,parities,coefficients,marks_last,final_comp,
    applyPair,LinearMap.coprod_apply,element]
  cases a with
  | inl i =>
    simp only [Sum.elim_inl,map_zero,add_zero,Sum.isRight_inl,Bool.false_eq_true,
      applyBulk,dite_eq_left hn]
    split
    · rename_i hd
      rw [LinearMap.smul_apply,LoopPolynomial.carry_tmul,Marked.bulkMap_word,
        lastParam,scalarProduct,Marked.last_word _ _ _ L _ hG hc _ _ _ _ (B.parity i)]
    · rw [LinearMap.zero_apply]
  | inr i =>
    simp only [Sum.elim_inr,map_zero,zero_add,Sum.isRight_inr,eq_self,
      applyDefect,dite_eq_left hn]
    rw [ite_eq_left (show (extended x True).Nonempty from ⟨Fin.last _,by simp⟩),
      LinearMap.smul_apply]
    erw [LoopPolynomial.carry_tmul,Marked.defectMap_word]
    rw [lastParam,scalarProduct,Marked.last_word _ _ _ L _ hG hc _ _ _ _ (Y.parity i)]
    rfl

include hG hc hL in
theorem value_slot (hn : 0 < n) (i : Fin (n+1)) :
    ∃ A : ClassPair G R →ₗ[ℂ] Response σ R, ∀ a,
      value φ B Y (update e i a) L = A (element B Y a) := by
  let π := Equiv.swap i (Fin.last n)
  refine ⟨applyPair φ B Y hG hc hL (Fin.init (e ∘ π.symm)),fun a => ?_⟩
  rw [← value_perm φ B Y hG hc _ π,PairingData.swap_last_update,final_value φ B Y hG hc hL _ hn]

end HTProof.Pairing.Defect.Oriented
end
