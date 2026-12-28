module

public import HTProof.Fields.ChangeRoot
public import HTProof.Fields.WickWeights

/-!
# Permuting inputs in the Wick factor

Layer F, statement F1. Moving the input blocks multiplies the Wick
factor by the same sign as renaming the graph vertices. Edge order
and free letter order are intrinsic to the labels and stay fixed.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul

variable {n l d : ℕ}

noncomputable def inversion {m : ℕ} (π : Fin n ≃ Fin m) (i j : Fin n) : ℂ :=
  if j < i then (if π j < π i then 1 else -1) else 1

theorem sign_inversions (π : Equiv.Perm (Fin n)) (d : ℕ) :
    permSign π d = ∏ i, ∏ j, inversion π i j ^ d := by
  let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
  change (φ (Equiv.Perm.sign π)) ^ d = _
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, ← Finset.prod_pow]
  have he : Finset.Iio i = Finset.univ.filter (fun j => j < i) := by ext; simp
  rw [he, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j < i <;> by_cases k : π j < π i <;> simp [φ,inversion,h,k]

theorem signs_grouped_inversions (s : Finset (Fin l)) (w : Fin l → Fin n)
    (π : Equiv.Perm (Fin n)) :
    signs s (grouped w) (grouped (π ∘ w)) =
      ∏ i, ∏ j, inversion π i j ^ (count s w i * count s w j) := by
  have h : signs s (grouped w) (grouped (π ∘ w)) =
      ∏ i ∈ s, ∏ j ∈ s, inversion π (w i) (w j) := by
    rw [← triangles s (fun i j => inversion π (w i) (w j)) (by simp [inversion])]
    unfold signs
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rcases lt_trichotomy (w i) (w j) with he|he|he
      · simp [inversion,Koszul.flip,grouped,he,he.not_gt,hij,he.ne]
      · simp [inversion,Koszul.flip,grouped,he,hij]
      · have hu := π.injective.ne he.ne
        rcases lt_or_gt_of_ne hu with hp | hp <;>
          simp [inversion,Koszul.flip,grouped,he,he.not_gt,he.ne',hij,hp,hp.not_gt]
    · simp [hij]
  rw [h,fibres]

theorem signs_grouped_perm {s : Finset (Fin l)} {w : Fin l → Fin n}
    (hw : Parity s w d) (π : Equiv.Perm (Fin n)) :
    signs s (grouped w) (grouped (π ∘ w)) = permSign π d := by
  rw [signs_grouped_inversions,sign_inversions]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold inversion
  split_ifs <;> try simp
  rw [parity_mul (hw i) (hw j)]
  simpa using square_sign d 1

variable {w : Fin l → Fin (n+1)} (π : Equiv.Perm (Fin (n+1)))

def relabel (w : Fin l → Fin (n+1)) : Matching w ≃ Matching (π ∘ w) where
  toFun p := ⟨p.val, p.prop.ordered, fun e h => π.injective.ne (p.prop.separate e h),
    p.prop.unique⟩
  invFun p := ⟨p.val, p.prop.ordered, fun e h he => p.prop.separate e h (congrArg π he),
    p.prop.unique⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem graph_relabel (p : Matching w) : graph (relabel π w p) = (graph p).permVertices π := rfl

theorem wickFactor_relabel {s : Finset (Fin l)} (hw : Parity s w d)
    (η : Edge l → ℂ) (p : Matching w) :
    wickFactor s η (relabel π w p) = permSign π d * wickFactor s η p := by
  have hs : signs s (grouped (π ∘ w)) (grouped w) = permSign π d := by
    rw [signs_symm, signs_grouped_perm hw]
  rw [wickFactor, wickFactor, ← hs, ← mul_assoc, signs_trans]
  rfl

end HTProof.Pairing
