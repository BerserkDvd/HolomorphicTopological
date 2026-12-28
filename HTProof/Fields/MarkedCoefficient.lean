module

public import HTProof.Fields.CoefficientOrder
public import HTProof.Fields.MixedWick

/-!
# Coefficients at a marked input

Layers F and D, statements F1 and D1. In the exterior word,
θ stands just before the inner result. It crosses all exterior
symbols on the way to the front. To collect coefficients on the
right, the exterior coefficients then pass the output fields.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {l n d : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (s : Finset (Fin l))
  (w : Fin l → Fin (n+1)) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  (B : Finset (Fin (n+1)))

def markedCoefficientSign (d : ℕ) :=
  (-1 : ℂ)^(d * Bᶜ.card) * interchange (∑ i ∈ Bᶜ, t i) (d+1 + ∑ i ∈ B, t i)

private theorem cancel_pairs (x y z u v b : ℂ)
    (hx : x*x = 1) (hy : y*y = 1) (hz : z*z = 1) :
    x*u*y*z*(v*b)*(x*y*z) = v*(b*u) := by
  calc
    _ = x*x*(y*y)*(z*z)*(v*(b*u)) := by ring
    _ = _ := by rw [hx,hy,hz,one_mul,one_mul,one_mul]

theorem collect_marked (hp : TotalParity (count s w) t d) (hr : SuperCommutes t r) :
    coefficientSign s t B w d • collect (count s w) t r Finset.univ =
      (thetaSign s w B * markedCoefficientSign t B d) •
        (collect (count s w) t r Bᶜ * collect (count s w) t r B) := by
  rw [collect_split _ _ _ B hp hr,smul_smul]
  congr 1
  unfold coefficientSign markedCoefficientSign
  dsimp only
  rw [interchange_add,diagonal,Nat.add_sub_cancel,← mul_assoc d d,square_sign]
  exact cancel_pairs _ _ _ _ _ _ (interchange_sq _ _) (vertexShuffle_sq _ _) (negOne_sq _)

end HTProof.Pairing
end
