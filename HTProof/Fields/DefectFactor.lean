module

public import HTProof.Fields.DefectDegree
public import HTProof.Fields.ExteriorSigns

/-!
# Coefficients of a mixed Wick insertion

Section 7, F1 and D3. The exterior coefficients cross the output of
the inner contraction, whose degree depends on the location of its
root. The position and edge shuffles are kept explicit.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul
open scoped Classical

variable {n m l d h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (D C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ)

def insideFactor := firstSign σ C x * ∏ e ∈ x.val.val, η e

theorem pairs_split :
    (∏ e ∈ x.val.val, η e) * (∏ e ∈ y.val, freePair η x.val e) =
      ∏ e ∈ (joined C x y).val, η e := by
  let b := expand C x.val y
  have hd : Disjoint x.val.val b.val.val :=
    Finset.disjoint_left.mpr fun e hi ho => not_internal C b.val ho (x.prop e hi)
  have he : ∏ e ∈ b.val.val, η e = ∏ e ∈ y.val, freePair η x.val e := Finset.prod_map _ _ _
  rw [← he]
  exact (Finset.prod_union hd).symm

theorem wick_split (hw : Monotone w) (he : PairParity σ η d) :
    let E := (graph (joined C x y)).edgeSet C
    vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) * Pairing.shuffleSign (d-1) E Eᶜ =
      insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        interchange (∑ i ∈ Cᶜ, count σ w i) ((d-1)*E.card) := by
  dsimp only
  rw [insideFactor,wickFactor,wickFactor,
    mul_mul_mul_comm (firstSign σ C x),pairs_split C x y η,← survivor_signs σ C x y hw]
  by_cases hz : (∏ e ∈ (joined C x y).val, η e) = 0
  · simp [hz]
  have hh := wick_cross C _ (rank_parity σ η _ he hz) (rank_inside _ C)
  rw [mul_right_comm (nestedSigns _ _ _ _ _),hh]
  ring

variable (f u : Fin (n+1) → ℕ)

def geometricSign (G : Graph (n+1) m) (h t r s : ℕ) :=
  vertexShuffle (profile D h t r s) Cᶜ *
    Pairing.shuffleSign (h+r+(t+s)-1) (G.edgeSet C) (G.edgeSet C)ᶜ *
    interchange (∑ i ∈ Cᶜ, profile D h t r s i) ((h+r+(t+s)-1)*(G.edgeSet C).card)

theorem crossing (G : Graph (n+1) m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0)
    (hp : Profile f u (profile D h t r s)) :
    let M := (h+r+(t+s)-1)*(G.edgeSet C).card
    interchange (∑ i ∈ Cᶜ, f i) M * interchange (∑ i ∈ Cᶜ, profile D h t r s i) M *
      interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, f i) = exteriorCrossing C u (rootDegree D C h t r s) := by
  intro M
  have hp' : interchange (∑ i ∈ Cᶜ, profile D h t r s i) M =
      interchange (∑ i ∈ Cᶜ, f i) M * interchange (∑ i ∈ Cᶜ, u i) M := by
    unfold interchange
    rw [parity_mul (profile_sum f u _ Cᶜ hp).symm rfl,add_mul,pow_add]
  have hm : interchange (∑ i ∈ Cᶜ, u i) M =
      interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, f i) * exteriorCrossing C u (rootDegree D C h t r s) := by
    rw [exteriorCrossing,← interchange_add]
    exact parity_mul rfl (output_sign D C G hd ht hp).symm
  rw [hp',← mul_assoc,interchange_sq,one_mul,hm,mul_right_comm,interchange_sq,one_mul]

variable {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

theorem factor (hw : Monotone w) (hp : Profile (count σ w) u (profile D h t r s))
    (hr : SuperCommutes u c) (he : PairParity σ η (h+r+(t+s))) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D (graph (joined C x y)) C h t r s = 0) :
    (geometricSign D C (graph (joined C x y)) h t r s * wickFactor σ η (joined C x y)) •
      collect (count σ w) u c Finset.univ =
    (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
      exteriorCrossing C u (rootDegree D C h t r s)) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  rw [collect_profile _ _ _ _ C hp hr,smul_smul,geometricSign]
  congr 1
  let E := (graph (joined C x y)).edgeSet C
  let M := (h+r+(t+s)-1)*E.card
  let V := vertexShuffle (profile D h t r s) Cᶜ
  calc
    _ = (V * V) * (vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) *
          Pairing.shuffleSign (h+r+(t+s)-1) E Eᶜ) *
        (interchange (∑ i ∈ Cᶜ, profile D h t r s i) M *
          interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, count σ w i)) := by unfold V M E; ring
    _ = _ := by
      rw [vertexShuffle_sq,one_mul,wick_split C x y σ η hw he,
        mul_assoc (_ * wickFactor _ _ y),← mul_assoc (interchange _ M),crossing D C _ u _ hd ht hp]

end HTProof.Pairing.Defect
end
