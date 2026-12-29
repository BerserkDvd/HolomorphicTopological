module

public import HTProof.Fields.OddExtension
public import HTProof.Fields.ThetaSquare

/-!
# Extracting the right coefficient of θ

Layer D, statement D1 on labelled products of jets. Work over the
odd extension by base change. Extract the coefficient of θ from
the two actual brackets with the marked input last. Identification
with the polarized sum is independent of its vanishing.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial OddExtension
open scoped Classical

variable {n l H T : ℕ} {ι R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

theorem Koszul.SuperCommutes.map {t : Fin n → ℕ} {r : Fin n → R} (hr : SuperCommutes t r)
    (φ : R →ₐ[ℂ] S) : SuperCommutes t (φ ∘ r) := by
  intro i j
  rw [Function.comp_apply,Function.comp_apply,← map_mul,hr,map_smul,map_mul]

namespace Operator.PairingData

variable (G : PairingData ι H T) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) (hd : 0 < H+T)
  (u : Fin l → MvPolynomial (Fin H) ℂ)

theorem mixedSquare_map (φ : R →ₐ[ℂ] S) :
    φ.toLinearMap.lTensor _ (G.mixedSquare w t a hd u h) =
      G.mixedSquare w t a hd u (φ h) := by
  rw [mixedSquare,mixedSquare,map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · rw [map_smul,loopBlock_map]
  · rw [map_zero]

theorem gradedSquare_map (φ : R →ₐ[ℂ] S)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) (hc : ∀ y, Commute (φ h) y) :
    φ.toLinearMap.lTensor _ (G.gradedSquare w a t r h hd u) =
      G.gradedSquare w a t (φ ∘ r) (φ h) hd u := by
  rw [gradedSquare_eq _ _ _ _ _ _ _ _ hp hr hh,
    gradedSquare_eq _ _ _ _ _ _ _ _ hp (hr.map φ) hc,times_map,collect_map,mixedSquare_map]

variable (σ : R →ₐ[ℂ] R)

def thetaCoefficient : In G.odd H ⊗[ℂ] R :=
  (rightCoeff R).lTensor _ (G.thetaSquare w a t (includeBase σ ∘ r)
    (includeBase σ h) (theta R) hd u)

theorem thetaCoefficient_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) (he : σ h = h)
    (ht : ∀ i, σ (r i) = (-1 : ℂ)^t i • r i) :
    G.thetaCoefficient w a t r h hd u σ =
      thetaRightSign (H+T) (n+1) • G.gradedSquare w a t r h hd u := by
  have hc := central σ he hh
  rw [thetaCoefficient,thetaSquare_eq _ _ _ _ _ _ _ _ _ hp (oddAgainst σ t r ht) (hc _),
    ← G.gradedSquare_map w a t r h hd u (includeBase σ) hp hr hh hc,map_smul,tensor_coeff]

theorem thetaCoefficient_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) (he : σ h = h)
    (ht : ∀ i, σ (r i) = (-1 : ℂ)^t i • r i) :
    G.thetaCoefficient w a t r h hd u σ = 0 := by
  rw [thetaCoefficient_eq _ _ _ _ _ _ _ _ _ hp hr hh he ht,
    gradedSquare_zero _ _ _ _ _ _ _ _ hG hm hp hr hh,smul_zero]

end Operator.PairingData
end HTProof.Pairing
end
