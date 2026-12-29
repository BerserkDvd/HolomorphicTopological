module

public import HTProof.Fields.MixedParity
public import HTProof.Fields.WickWeights

/-!
# The insertion sign for mixed field parities

Layers F and D, statements F1 and D1. Compare the actual field
signs with the signs of the combined field and parameter words.
The marked vertex is last. The factor for moving the exterior
coefficients changes when the inner fields are contracted.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n l H T : ℕ} {w : Fin l → Fin (n+1)} (s : Finset (Fin l))
  (t : Fin (n+1) → ℕ) (B : Finset (Fin (n+1)))

def coefficientSign (w : Fin l → Fin (n+1)) (d : ℕ) :=
  let f := count s w
  interchange (∑ i ∈ Bᶜ, t i) ((∑ i ∈ B, f i) + (d+1 + ∑ i ∈ B, t i)) *
    vertexShuffle f Bᶜ * shuffleSign d Bᶜ B *
    (thetaSign s w B * diagonal d (Bᶜ.card + 1))

private theorem remove_signs (x y v e a b k g : ℂ)
    (h : x*y = v*a*e) (hv : v*v = 1) (hb : b*b = 1) :
    y*v*k*b * (b*g*x) = g*k*e*a := by
  calc
    _ = b*b * g*k*v * (x*y) := by ring
    _ = g*k*e*a := by rw [h,hb]; linear_combination g*k*e*a*hv

theorem mixedFactor (η : Edge l → ℂ) (a : Inside w B) (b : Outside B a.val)
    (hd : 0 < H+T) (hw : TotalParity (count s w) t (H+T)) (hp : PairParity s η (H+T))
    (hl : (insideGraph B a).Laman H T) :
    coefficientSign s t B w (H+T) * nestedFactor s η B a b (H+T) =
      blockSign (graph (glue B ⟨a,b⟩)) B (H+T) * wickFactor s η (glue B ⟨a,b⟩) := by
  let p := glue B ⟨a,b⟩
  have hL : ((graph p).induced B).Laman H T := by
    rw [graph_inner B p (fun _ F => F.Laman H T)]
    unfold p
    rw [cut_glue]
    exact hl
  have hdis : Disjoint a.val.val b.val.val :=
    Finset.disjoint_left.mpr fun e hi ho => not_internal B b.val ho (a.prop e hi)
  have he : (∏ e ∈ a.val.val, η e) * (∏ e ∈ b.val.val, η e) = ∏ e ∈ p.val, η e :=
    (Finset.prod_union hdis).symm
  unfold nestedFactor wickFactor
  dsimp only
  rw [mul_assoc _ (∏ e ∈ a.val.val, η e),he]
  by_cases hz : ∏ e ∈ p.val, η e = 0
  · simp [p] at hz
    simp [p,hz]
  have hs := wick_mixed B ((graph p).edgeSet B) hw (rank_parity s η p hp hz) (rank_inside p B)
  have hout := parity_mul (rfl : (-1 : ℂ)^(∑ i ∈ Bᶜ, t i) = _)
    (output_degree B (graph p) hd hL hw)
  have hb : (thetaSign s w B * diagonal (H+T) (Bᶜ.card+1)) *
      (thetaSign s w B * diagonal (H+T) (Bᶜ.card+1)) = 1 := by
    rw [mul_mul_mul_comm,thetaSign,diagonal,negOne_sq,negOne_sq,one_mul]
  have ht := remove_signs _ _ _ _ _ _ (shuffleSign (H+T) Bᶜ B) (diagonal (H+T) B.card)
    hs (vertexShuffle_sq _ _) hb
  unfold coefficientSign
  dsimp only
  unfold interchange at ht ⊢
  rw [hout,← mul_assoc,ht,blockSign,diagonal,← mul_assoc (H+T) (H+T),square_sign]
  unfold p
  ring

end HTProof.Pairing
end
