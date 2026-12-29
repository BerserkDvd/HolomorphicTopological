module

public import HTProof.Universal.DefectCutAction
public import HTProof.Universal.IntrinsicPlaneWord

/-!
# The polynomial of a graph with all vertices on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

For a graph in `ℂ^h × ℝ^t` without a defect, the contribution of the whole graph to the limit of the
boundary terms is given by a polynomial in the momenta (`bulkPoly`), which is zero unless the graph
is Laman. If such a graph is considered as a graph on a defect in the bulk, this polynomial has to
be written in the momenta and the conventions of the graphs with a defect. This is `planePoly`: the
same polynomial in the tangential momenta, with the sign `(-1)^((h+t)(n-1))` and the factor
`vertexFactor h = π^(-h)`.

`local_plane` shows for a connected graph with `τ(Γ) = 0`, all vertices and edges on the defect and
tangential derivatives in the shifts, that the limit `localValue` of the boundary terms is the
action of `planePoly` on the test form. The dimension and the codimension of the defect are
positive.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory MvPolynomial
variable {n m h t r s : ℕ}

/-- The contribution of the whole graph in `ℂ^h × ℝ^t` for the restriction of the test form
`Probe.scalarize`, which is the scalar part of a test form `a` of the bulk times the volume of the
defect at the vertex `v`. It is the action of the polynomial `bulkPoly` on the restricted scalar
part, times a constant. -/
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

/-- The polynomial in the momenta of a graph with all vertices and edges on the defect: the
polynomial `bulkPoly` of the graph in `ℂ^h × ℝ^t`, in the tangential momenta, times
`(-1)^((h+t)(n-1)) π^(-h)`. -/
def planePoly (G : Graph n m) (t r : ℕ) (w : List (Fin m × Fin h)) :
    Momenta n h r :=
  ((-1 : ℂ)^((h+t)*(n-1)) * vertexFactor h) • rename (extendIndex r) (bulkPoly G t w)

/-- **The contribution of a whole graph on the defect.** Let the graph be connected with `τ(Γ) = 0`,
let all vertices and edges be on the defect, and let the derivatives in the shifts be tangential.
Then the limit of the boundary terms is the action of `planePoly` on the test form. -/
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
