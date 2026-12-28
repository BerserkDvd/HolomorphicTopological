module

public import HTProof.Universal.IntrinsicPlaneWord

/-!
# Intrinsic collision polynomial

Section 7, U8(d). Compute the tangential operator in the same momentum
ring as mixed insertions. The sign and vertex factor convert the bulk
diagonal convention in dimension (h,t) to the marked scalar convention.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory MvPolynomial
variable {n m h t r s : ℕ}

theorem plane_whole (G : Graph (n+1) (m+1)) (w : List (Fin (m+1) × Fin h))
    (a : Probe (n+1) h t r s) (v : Fin (n+1)) :
    G.wholeTerm (planeTest (a.scalarize v)) w.get =
      bulkMass (fullVolume v h t) * bulkAction (a.scalar ∘ includePlane (n+1) h t r s)
        (bulkPoly G t w) := by
  let g := a.scalar ∘ includePlane (n+1) h t r s
  have hf : BoundedDerivs g := a.bounded.comp_linear _
  rw [wholeTerm,bulkPoly]
  split
  case isFalse => rw [map_zero,mul_zero]
  have hr : aeval (R := ℂ) (fun i : Fin n × Fin h => MvPolynomial.X (nonroot i)) =
      rename nonroot := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,rename_X]
  rw [substituteI]
  change _ = bulkMass (fullVolume v h t) * bulkAction g
    (aeval (fun i : Fin n × Fin h => MvPolynomial.X (nonroot i)) _)
  rw [hr,diagonalAction,LinearMap.sum_apply,bulkMass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I _
  have hx : Form.coeff I (planeTest (a.scalarize v)) =
      fun x => g x * Grassmann.coeff I (fullVolume v h t) := by
    funext x
    simp only [Form.coeff,planeTest,Probe.scalarize,map_smul,restrict_volume,smul_eq_mul]
    rfl
  rw [LinearMap.smul_apply,smul_eq_mul,hx,diagonalJet_bulk hf,mul_assoc]

def planePoly (G : Graph n m) (t r : ℕ) (w : List (Fin m × Fin h)) :
    Momenta n h r :=
  ((-1 : ℂ)^((h+t)*(n-1)) * vertexFactor h) • rename (extendIndex r) (bulkPoly G t w)

theorem local_plane {D : Finset (Fin n)} {G : Graph n m}
    (w : List (Fin m × Fin h)) (hg : G.Connected) (hd : D = Finset.univ)
    (hv : D.Nonempty) (had : Finset.univ ⊆ G.edgeSet D)
    (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau D G Finset.univ Finset.univ h t r s = 0)
    (a : Probe n h t r s) :
    localValue D G Finset.univ (w.map (extendIndex r)).get a = action a (planePoly G t r w) := by
  cases m with
  | zero =>
    have hz : bulkPoly G t w = 0 := by
      unfold bulkPoly
      split
      · cases n <;> rfl
      · rfl
    rw [planePoly,hz,map_zero,smul_zero,map_zero]
    exact (tendsto_const_nhds (x := (0 : ℂ)) (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))).limUnder_eq
  | succ m =>
    cases n with
    | zero => exact Fin.elim0 (G.src 0)
    | succ n =>
      obtain ⟨v,hv⟩ := hv
      rw [tight_scalar _ hg hv had hp₀ hc ht,localValue,
        (pure_limit _ w.get (a.scalarize v) hg hp₀ hd (plane_zFactor D G w)).limUnder_eq,
        plane_whole,Defect.Diagram.bulk_mass_at,planePoly,map_smul,smul_eq_mul,plane_action]

end HTProof.Graph.Defect.Intrinsic
end
