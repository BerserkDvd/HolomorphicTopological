module

public import HTProof.Universal.IntrinsicGain
public import HTProof.Universal.IntrinsicTest

/-!
# Mixed excess and the count of time differentials

Section 7, U8(d). A normal time differential belongs to the
corresponding bulk edge. Together the two sets of time
differentials use at most the times selected by the output.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m b h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n (m+1))
open Grassmann

def rate (E : Finset (Fin (m+1))) (h t r s : ℕ) (K : Finset (Fin (m+1))) :=
  (tau D G E Finset.univ h t r s + (m+1 : ℤ) - K.card).toNat

theorem tau_full (hd : D.Nonempty) (h t r s : ℕ) :
    tau D G (G.edgeSet D) Finset.univ h t r s =
      ((h : ℤ)+t) * (n-1 : ℤ) + ((r : ℤ)+s)*Dᶜ.card -
        ((h : ℤ)+t)*(m+1) - ((r : ℤ)+s)*(G.edgeSet D)ᶜ.card + m := by
  have hu : G.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeList]
  have hc := Finset.card_add_card_compl (G.edgeSet D)
  rw [Fintype.card_fin] at hc
  rw [tau,Defect.tau_full hd,hu,Finset.univ_inter]
  zify at hc
  linear_combination (r+s : ℤ) * hc

theorem time_subset (j : Fin b ↪ Fin (m+1)) (K : Finset (Fin (m+1)))
    (M : Finset (GraphDir n (m+1) h t)) (N : Finset (GraphDir Dᶜ.card b r s))
    (hn : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
      (normalDir D j h t r s) M N ≠ 0) :
    Defect.clocks M ∪ (Defect.clocks N).map j ⊆ K := by
  intro e hx
  let i := leftDir D (m+1) h t r s (GraphDir.time e)
  have hm := multiplicity (left_inj D) (normal_injective D j) M N hn i
  have hi : i ∈ output D h t r s K := by
    by_contra hno
    simp only [hno,↓reduceIte] at hm
    let _ : DecidableEq (Dir D (m+1) h t r s) := LinearOrder.toDecidableEq
    rcases Finset.mem_union.mp hx with ha|ha
    · have hp : i ∈ M.image (leftDir D (m+1) h t r s) :=
        Finset.mem_image_of_mem _ ((clock_mem M e).mp ha)
      simp only [hp,↓reduceIte] at hm
      split at hm <;> norm_num at hm
    · obtain ⟨a,hb,rfl⟩ := Finset.mem_map.mp ha
      have hp : i ∈ N.image (normalDir D j h t r s) :=
        Finset.mem_image_of_mem _ ((clock_mem N a).mp hb)
      simp only [hp,↓reduceIte] at hm
      split at hm <;> norm_num at hm
  exact (Finset.mem_filter.mp hi).2 e rfl

theorem time_card (j : Fin b ↪ Fin (m+1)) (K : Finset (Fin (m+1)))
    (M : Finset (GraphDir n (m+1) h t)) (N : Finset (GraphDir Dᶜ.card b r s))
    (hn : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
      (normalDir D j h t r s) M N ≠ 0) :
    Disjoint (Defect.clocks M) ((Defect.clocks N).map j) ∧
      (Defect.clocks M).card + (Defect.clocks N).card ≤ K.card := by
  have he := (admissible (j := j) (left_inj D) (normal_injective D j) M N (output_left D K)
    (fun v i => output_right D K v i) (fun v i k => left_pos D v i (includeTimes j k))
    (right_pos D) (fun _ => rfl) hn).2.2
  refine ⟨he,?_⟩
  rw [← Finset.card_map (f := j) (s := Defect.clocks N),← Finset.card_union_of_disjoint he]
  apply Finset.card_le_card
  exact time_subset D j K M N hn

variable {G D} {j : Fin (b+1) ↪ Fin (m+1)} {B : Graph (Dᶜ.card+1) (b+1)}

theorem extra_of_card (hg : G.Connected) (hb : B.Connected)
    (hr : Rank G.lift B j (h+t) (r+s)) (v : Fin n)
    {K V : Finset (Fin (m+1))} {U : Finset (Fin (b+1))} (hcard : K.card + U.card ≤ V.card)
    (σ : Equiv.Perm (Fin (m+1))) :
    Extra (G.lift.permEdges σ) (B.permEdges (order j σ)) (h+t) (r+s)
      ((((h : ℤ)+t) * (n-1 : ℤ) + ((r : ℤ)+s)*Dᶜ.card -
        ((h : ℤ)+t)*(m+1) - ((r : ℤ)+s)*(b+1) + m + (m+1) - V.card).toNat) K U := by
  have hV : V.card ≤ m+1 := by simpa using Finset.card_le_univ V
  have hx := hr σ (order j σ) (m+1) (b+1) (by omega) le_rfl le_rfl
    (fun i => iff_of_true (Fin.isLt _) i.isLt)
  unfold Extra
  have ht := (G.lift.permEdges σ).le_card_tree_add_one (pin v)
    ((hg.lift_append_pin v).permEdges_append σ)
  have ht' : (n : ℤ) ≤ ((G.lift.permEdges σ).tree.card : ℤ) + 1 := by exact_mod_cast ht
  have hy := card_tree _ (hb.permEdges (order j σ))
  by_cases he : 0 ≤ ((h : ℤ)+t) * (n-1 : ℤ) + ((r : ℤ)+s)*Dᶜ.card -
      ((h : ℤ)+t)*(m+1) - ((r : ℤ)+s)*(b+1) + m + (m+1) - V.card
  · rw [rk_full,rk_full,hy]
    zify
    rw [Int.toNat_of_nonneg he]
    zify at hcard
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (h : ℤ) + t by omega)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge he)]
    omega

end HTProof.Graph.Defect.Intrinsic
end
