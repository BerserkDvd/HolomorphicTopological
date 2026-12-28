module

public import HTProof.Fields.IntrinsicCutParity

/-!
# Field coefficients of a two-species insertion

Section 7, F1 and D3. Factor the signed Wick coefficient on a
joined matching, allowing different propagator degrees. The last
interchange moves the odd output through the spectator coefficients.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator
open Graph.Defect.Intrinsic
open scoped Classical
variable {n m l d h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (D C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ)

variable (f u : Fin (n+1) → ℕ)

def geometricSign (G : Graph (n+1) m) (F : Finset (Fin m)) (h t r s : ℕ) :=
  vertexShuffle (profile D h t r s) Cᶜ *
    wickShuffle G F C h t r s *
    interchange (∑ i ∈ Cᶜ, profile D h t r s i) (∑ i ∈ G.edgeSet C, suspended F h t r s i)

theorem crossing (G : Graph (n+1) m) (F : Finset (Fin m))
    (ht : Graph.Defect.Intrinsic.tau D G F C h t r s = 0)
    (hp : Profile f u (profile D h t r s)) :
    let M := ∑ i ∈ G.edgeSet C, suspended F h t r s i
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
    exact parity_mul rfl (output_sign D C G F ht hp).symm
  rw [hp',← mul_assoc,interchange_sq,one_mul,hm,mul_right_comm,interchange_sq,one_mul]

variable {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

theorem factor (F : Finset (Fin (joined C x y).val.card)) (hw : Monotone w) (hp : Profile (count σ w) u (profile D h t r s))
    (hr : SuperCommutes u c)
    (he : (∏ e ∈ (joined C x y).val, η e) ≠ 0 → ∀ i : Fin (joined C x y).val.card,
      (-1 : ℂ)^(count σ (rankOf (joined C x y)) i.castSucc) = (-1 : ℂ)^(suspended F h t r s i))
    (ht : Graph.Defect.Intrinsic.tau D (graph (joined C x y)) F C h t r s = 0) :
    (geometricSign D C (graph (joined C x y)) F h t r s * wickFactor σ η (joined C x y)) •
      collect (count σ w) u c Finset.univ =
    (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
      exteriorCrossing C u (rootDegree D C h t r s)) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  rw [collect_profile _ _ _ _ C hp hr,smul_smul,geometricSign]
  congr 1
  let E := (graph (joined C x y)).edgeSet C
  let M := ∑ i ∈ E, suspended F h t r s i
  let V := vertexShuffle (profile D h t r s) Cᶜ
  calc
    _ = (V * V) * (vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) *
          (-1 : ℂ)^Graph.Defect.Intrinsic.crossings E (suspended F h t r s) (List.finRange _)) *
        (interchange (∑ i ∈ Cᶜ, profile D h t r s i) M *
          interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, count σ w i)) := by unfold V M E wickShuffle suspended; ring
    _ = _ := by
      rw [vertexShuffle_sq,one_mul,wick_split C x y σ η hw he,
        mul_assoc (_ * wickFactor _ _ y),← mul_assoc (interchange _ M),crossing D C _ u _ F ht hp]

end HTProof.Pairing.Defect.Intrinsic
end
