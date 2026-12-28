module

public import HTProof.Analysis.GaussProduct
public import HTProof.Universal.GraphBoxWord

/-!
# Absolute convergence on the regulated box

Layer U, for D2(a). Before integration over the positions, any
coefficient of any shift word is absolutely integrable jointly in
the positions and times. The lower time bound is positive here.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory

variable {n m H T k : ℕ} (G : Graph n m) {a : Form (Fin n → Space H T) (PosDir n H T)}
  (q : Fin k → Fin m × Fin H) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ)

/-- Apply any component functional to the form under the fibre integral in wD. -/
def boxIntegrand (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ)
    (p : GraphSpace n m H T) : ℂ :=
  l ((∏ i, -yCoord (q i).2 (G.edgeMap (q i).1 p)) • G.testForm a 0 p)

variable (hG : G.Connected) (ha : IsTestData a)
include hG ha

theorem gauss1_boxIntegrand : Gauss1 (posTimes m) (G.boxIntegrand a q l) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  have h := G.lift.gauss1_test (pin v) (hG.lift_append_pin v) (fun _ => one_pos) hv l q
  unfold boxIntegrand
  simpa only [map_smul,smul_eq_mul,G.testForm_eq_lift,zFactor,
    G.lift_anchoredEdgeMap] using h

theorem box_absolute {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    IntegrableOn (G.boxIntegrand a q l) (Set.univ ×ˢ timeBox m ε L)
      (volume.prod volume) :=
  (G.gauss1_boxIntegrand q l hG ha).integrable_product isCompact_Icc
    (fun _ ht i => hε.trans_le (ht.1 i)) volume volume

theorem fibre_absolute {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    Integrable (fun x => G.boxIntegrand a q l (x,t)) :=
  (G.gauss1_boxIntegrand q l hG ha).integrable_fibre ht

end HTProof.Graph
end
