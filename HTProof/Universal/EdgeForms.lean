module

public import HTProof.Analysis.HomogeneousElements
public import HTProof.Universal.GaugeFixing
public import HTProof.Universal.GraphTestCount
public import HTProof.Universal.GraphTestLift

/-!
# Forms on the relative position of an edge

Layer U, for statements U8 (section 3) and D8 (section 7) of `SPEC.md`. A form on the space
`ℂ^H × ℝ^T` gives a form on the positions of the vertices of a graph, by the difference of the
positions of the two ends of an edge (`Graph.parametrixPull`). With `Graph.jetPull` one first takes
the holomorphic derivatives of the coefficients along a word of directions (`holWord`). The
coefficients of the result are given by `Graph.jetPull_coeff`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open Filter Topology MeasureTheory Grassmann
open scoped Classical

variable {n r H T : ℕ} (A : Graph n r)

/-- The pullback of the differential `j` along the difference of the positions of the two ends of
the edge `e`: the sum over the vertices with the signs of the incidence matrix. The differential of
the time is mapped to zero. -/
def parametrixVector (e : Fin r) (j : Dir H T) : PosDir n H T → ℂ :=
  match ofLex j with
  | Sum.inl i => ∑ v : Fin n, (A.lift.incidence e v : ℂ) • Pi.single (toLex (v,i)) 1
  | Sum.inr _ => 0

/-- **The pullback of forms along the difference of the positions of the two ends of `e`**, as a map
of Grassmann algebras. The differential of the time is mapped to zero. -/
def parametrixPull (e : Fin r) : Grassmann (Dir H T) →ₐ[ℂ] Grassmann (PosDir n H T) :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (Dir H T)).constr ℂ (A.parametrixVector e))

end HTProof.Graph

namespace HTProof

open Filter Topology Set Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The holomorphic derivative `∂f/∂x_a`. -/
def holDir (a : Fin H) (f : Space H T → ℂ) : Space H T → ℂ :=
  (gaugeFrame H T).deriv (Sum.inl a) f

/-- The holomorphic derivatives of `f` along the word `q` of directions. -/
def holWord (q : List (Fin H)) (f : Space H T → ℂ) : Space H T → ℂ :=
  q.foldr holDir f

/-- The derivative of a function which is zero near `x` is zero near `x`. -/
theorem holDir_locally_zero {f : Space H T → ℂ} {x : Space H T}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) (a : Fin H) :
    holDir a f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hf.eventually_nhds] with y hy
  have hz : f =ᶠ[𝓝 y] fun _ => 0 := hy
  simp [holDir,Frame.deriv,hz.fderiv_eq]

/-- The form `ω` with the derivatives along the word `q` of its coefficients. -/
def holJetForm (q : List (Fin H)) (ω : Form (Space H T) (Dir H T)) :
    Form (Space H T) (Dir H T) :=
  Form.mapCoeff (holWord q) ω

/-- The coefficients of `holJetForm q ω` are the derivatives of those of `ω`. -/
theorem holJetForm_coeff (q : List (Fin H)) (ω : Form (Space H T) (Dir H T))
    (I : Finset (Dir H T)) : Form.coeff I (holJetForm q ω) = holWord q (Form.coeff I ω) := by
  rw [holJetForm,Form.mapCoeff,Form.coeff_ofCoeff]

namespace Graph

variable {n r : ℕ} (A : Graph n r)

/-- **The pullback along the edge `e` of the derivatives of `ω`**: a form in the differentials of
the positions of all vertices. It is a function of the difference of the positions of the two ends
of `e`. -/
def jetPull (e : Fin r) (q : List (Fin H)) (ω : Form (Space H T) (Dir H T)) :
    Form (Space H T) (PosDir n H T) :=
  fun x => A.parametrixPull e (holJetForm q ω x)

/-- The coefficients of `jetPull` are linear combinations of the derivatives of the coefficients of
`ω`. -/
theorem jetPull_coeff (e : Fin r) (q : List (Fin H)) (ω : Form (Space H T) (Dir H T))
    (I : Finset (PosDir n H T)) :
    Form.coeff I (A.jetPull e q ω) = fun x =>
      ∑ J : Finset (Dir H T), Grassmann.coeff I (A.parametrixPull e (monomial J)) *
        holWord q (Form.coeff J ω) x := by
  funext x
  simp only [jetPull,holJetForm,Form.mapCoeff,Form.ofCoeff,Form.coeff,map_sum,
    map_smul,smul_eq_mul,mul_comm]

end Graph

end HTProof

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical
open Grassmann GraphDir

variable {n m H T : ℕ}

/-- The factors of the generators which remove the differential of the time of the edge `e`: zero
for this differential and one for all others. -/
def eraseTime (e : Fin m) : GraphDir n m H T → ℂ :=
  fun j => if j = time e then 0 else 1

/-- Forms in the differentials of the positions do not change if the differential of a time is
removed. -/
theorem erase_pos (e : Fin m) (X : Grassmann (PosDir n H T)) :
    scale (eraseTime e) (posEmbed X) = posEmbed X :=
  scale_posEmbed _ (fun i => by simp [eraseTime,time,Sum.inlₗ,Sum.inrₗ]) _

end HTProof.Graph

namespace HTProof

open Grassmann Filter Topology Set MeasureTheory
open scoped Classical

variable {H T : ℕ}

/-- The holomorphic derivative of a smooth function is smooth. -/
theorem holDir_smooth (a : Fin H) {f : Space H T → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (holDir a f) :=
  hf.fderiv_right (by simp) |>.clm_apply contDiff_const |>.add
    (contDiff_const.mul (hf.fderiv_right (by simp) |>.clm_apply contDiff_const))

/-- The derivatives of a smooth function along a word are smooth. -/
theorem holWord_smooth (q : List (Fin H)) {f : Space H T → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (holWord q f) := by
  induction q with
  | nil => exact hf
  | cons a q ih => exact holDir_smooth a ih

end HTProof

namespace HTProof.Graph

open Grassmann GraphDir
open scoped Classical

variable {n m H T : ℕ}

/-- The inclusion of the forms in the differentials of the positions commutes with the grade
involution. -/
theorem posEmbed_involute (X : Grassmann (PosDir n H T)) :
    involute (posEmbed (m := m) X) = posEmbed (involute X) := by
  simp only [involute_eq_dilate]
  unfold posEmbed
  exact dilate_map_comm _ _ _

end HTProof.Graph

end
