module

public import HTProof.Fields.MatchingAmplitude
public import HTProof.Fields.SlotAmplitude

/-!
# Permutation symmetry of the connected effective amplitude

Layer D, for D3. First relabel the graph without moving the letters,
then sort them stably to read the new tuple. The sign is the field
permutation sign times the vertex sign. It cancels the two signs
in the collected coefficient of a marked input.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct MvPolynomial
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T n k l : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (L : ℝ) (b : R)

def letterAmplitude (w : Fin l → Fin (n+1)) (a : Fin l → ι) :
    Jets (Fin l) H →ₗ[ℂ] Response σ R :=
  ∑ p : Matching w, G.matchingAmplitude φ h a L b p

variable (w : Fin l → Fin (n+1)) (a : Fin l → ι) (U : Jets (Fin l) H)

theorem matchingAmplitude_relabel (π : Equiv.Perm (Fin (n+1))) (p : Matching w) :
    G.matchingAmplitude φ h a L b (relabel π w p) U =
      (fieldMove (count (oddPlaces G.odd a) w) π * permSign π (H+T)) •
        G.matchingAmplitude φ h a L b p U := by
  have hc : (graph (relabel π w p)).Connected ↔ (graph p).Connected := by
    rw [graph_relabel]
    refine ⟨fun hh => ?_,fun hh => hh.permVertices π⟩
    have he := hh.permVertices π⁻¹
    erw [← permVertices_mul (graph p) π⁻¹ π,inv_mul_cancel,permVertices_one] at he
    exact he
  rw [matchingAmplitude_eq,matchingAmplitude_eq,hc]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hp' : (graph p).Connected ∧ 0 < (unused (relabel π w p)).card := hp
    rw [ite_eq_left hp',ite_eq_left hp,wickFactor_mixed]
    change (fieldMove (count (oddPlaces G.odd a) w) π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) •
      (φ.exteriorValue (a ∘ freeLabel p) (π ∘ freeOwner p) ((graph p).permVertices π)
        L (arrange p U) ⊗ₜ[ℂ] (h ^ loops (n+1) p.val.card * b)) = _
    rw [TestField.exterior_vertices,← TensorProduct.smul_tmul',smul_smul,smul_smul,
      mul_right_comm]
  · have hp' : ¬ ((graph p).Connected ∧ 0 < (unused (relabel π w p)).card) := hp
    rw [ite_eq_right hp',ite_eq_right hp,smul_zero]

variable (hG : G.fields.Compatible) (hd : 0 < H+T)
include hG hd

theorem letterAmplitude_sort :
    G.letterAmplitude φ h L b (w ∘ Tuple.sort w) (a ∘ Tuple.sort w)
      (rename (Prod.map (Tuple.sort w).symm id) U) = G.letterAmplitude φ h L b w a U := by
  have u : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  rw [letterAmplitude,letterAmplitude,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Equiv.sum_comp u.equiv]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he := G.matchingAmplitude_move φ h a L b hG hd u p U
  rw [withinSign_stable _ (sort_stable w),one_smul] at he
  exact he

theorem letterAmplitude_words (x : Fin (k+2) → JetWord ι H) (v : Fin l → Fin (k+2))
    (z : Fin l → MvPolynomial (Fin H) ℂ) (hr : ∀ i, Reads v a z i (x i)) :
    G.letterAmplitude φ h L b v a (tensorJets z) = G.connectedAmplitude φ h x L b := by
  rw [← G.letterAmplitude_sort φ h L b v a _ hG hd,rename_tensorJets]
  have he := reads_unique _ _ _ x (Tuple.monotone_sort v) (fun i => reads_sort _ _ _ (hr i))
    (fun {_} w' a' z' _ => G.letterAmplitude φ h L b w' a' (tensorJets z'))
  refine he.trans ?_
  rw [letterAmplitude,LinearMap.sum_apply,connectedAmplitude,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matchingAmplitude_eq,graphAmplitude]
  split <;> rfl

theorem connectedAmplitude_permute (x : Fin (k+2) → JetWord ι H) (π : Equiv.Perm (Fin (k+2))) :
    G.connectedAmplitude φ h (x ∘ π.symm) L b =
      (fieldMove (degree G.odd ∘ x) π * permSign π (H+T)) • G.connectedAmplitude φ h x L b := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (labels x) (jets x) i ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i),place_strict x _,?_,labels_place x _,jets_place x _,?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  rw [← G.letterAmplitude_words φ h L b _ hG hd _ _ _ ha,
    ← G.letterAmplitude_words φ h L b _ hG hd _ _ _ (reads_owner x),
    letterAmplitude,letterAmplitude,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Equiv.sum_comp (relabel π (JetWord.owner x)),Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [G.matchingAmplitude_relabel,count_owner]

theorem slotAmplitude_eq (x : Fin (k+1) → JetWord ι H) (y : JetWord ι H) (i : Fin (k+2)) :
    G.slotAmplitude φ h L x y i b = G.connectedAmplitude φ h (finalWord x y) L b := by
  let π := Equiv.swap i (Fin.last (k+1))
  have he := G.connectedAmplitude_permute φ h L b hG hd (finalWord x y ∘ π) π
  rw [show (finalWord x y ∘ π) ∘ π.symm = finalWord x y by funext j; simp] at he
  rw [slotAmplitude,LinearMap.smul_apply,slotSign]
  exact he.symm

theorem slotAverage_eq (x : Fin (k+1) → JetWord ι H) (y : JetWord ι H) :
    G.slotAverage φ h L x y b = G.connectedAmplitude φ h (finalWord x y) L b :=
  G.slotAverage_of_constant φ h L x y b (G.slotAmplitude_eq φ h L b hG hd x y)

end HTProof.Pairing.Operator.PairingData
end
