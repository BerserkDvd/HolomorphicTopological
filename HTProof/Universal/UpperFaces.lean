module

public import HTProof.Universal.IntrinsicLaman
public import HTProof.Universal.IntegralSum

/-!
# The upper faces and the kinetic term of a graph

Layer U, for D1 in section 7 of `SPEC.md`. The anomaly of a graph at the scale `L` is the sum of the
faces on which the time of one edge is `L`, minus the term with the differential of the test form
(`TestIntegral.insertion_split`, `Diagram.anomaly_split`). `Compact` says that the test form has
compact support in the positions of all vertices. In general the support is compact only in the
position of one vertex.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology

namespace TestIntegral
variable {H T : ℕ}

/-- The test form has compact support in the positions of all vertices. -/
def Compact : TestIntegral H T → Prop
  | vertex a _ => ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → a x = 0
  | edges _ _ a _ _ => ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → a x = 0

/-- The term with the differential of the test form, with its sign. -/
def kinetic (L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => (-1 : ℂ)^(H+T) * vertexIntegral (Form.d (posFrame 1 H T) a)
  | @edges _ _ n _ _ G _ a _ q =>
      (-1 : ℂ)^((H+T)*(n+1)) * G.WL (Form.d (posFrame _ H T) a) q L

/-- The sum of the upper faces. -/
def upperSum (L : ℝ) : TestIntegral H T → ℂ
  | vertex .. => 0
  | edges G _ a _ q => ∑ e, G.upperFace a q L e

/-- The anomaly of a graph is the sum of its upper faces minus the kinetic term. -/
theorem insertion_split (hd : 0 < H+T) (D : TestIntegral H T) {L : ℝ} (hL : 0 < L) :
    D.insertion L = D.upperSum L - D.kinetic L := by
  cases D with
  | vertex a ha => simp [insertion, upperSum, kinetic, vertexIntegral_d ha]
  | edges G hg a ha q =>
    rw [insertion, upperSum, kinetic]
    exact (G.ward_insertion hg hd ha q hL).symm

end TestIntegral

namespace Graph.Defect.Intrinsic
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s)

/-- The test form has compact support in the positions of all vertices. -/
def Compact : Prop := ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → d.a x = 0

/-- The sum of the upper faces. -/
def upperSum (L : ℝ) : ℂ := ∑ e, d.upper e L

/-- The term with the differential of the test form, with its sign. -/
def kineticSum (L : ℝ) : ℂ := (-1 : ℂ)^d.positionDegree * value d.kinetic L

/-- The anomaly of a graph is the sum of its upper faces minus the kinetic term. -/
theorem anomaly_split (L : ℝ) : d.anomaly L = d.upperSum L - d.kineticSum L := rfl

end Diagram

end Graph.Defect.Intrinsic
end HTProof
end
