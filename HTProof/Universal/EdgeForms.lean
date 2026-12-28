module

public import HTProof.Analysis.HomogeneousElements
public import HTProof.Universal.GaugeFixing
public import HTProof.Universal.GraphTestLift

/-!
# Forms on the relative position of an edge

Layer U. A form on the space `ℂ^H × ℝ^T` gives a form on the positions of the vertices of a graph,
by the difference of the positions of the two ends of an edge (`Graph.parametrixPull`). With it come
words of holomorphic derivatives of such forms (`holWord`, `Graph.jetPull`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open Filter Topology MeasureTheory Grassmann
open scoped Classical

variable {n r H T : ℕ} (A : Graph n r)

/-- Pullback on one-forms for the difference of the two incident
vertices, with Schwinger-time directions killed. -/
def parametrixVector (e : Fin r) (j : Dir H T) : PosDir n H T → ℂ :=
  match ofLex j with
  | Sum.inl i => ∑ v : Fin n, (A.lift.incidence e v : ℂ) • Pi.single (toLex (v,i)) 1
  | Sum.inr _ => 0

def parametrixPull (e : Fin r) : Grassmann (Dir H T) →ₐ[ℂ] Grassmann (PosDir n H T) :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (Dir H T)).constr ℂ (A.parametrixVector e))

end HTProof.Graph

namespace HTProof

open Filter Topology Set Grassmann
open scoped Classical

variable {H T : ℕ}

def holDir (a : Fin H) (f : Space H T → ℂ) : Space H T → ℂ :=
  (gaugeFrame H T).deriv (Sum.inl a) f

def holWord (q : List (Fin H)) (f : Space H T → ℂ) : Space H T → ℂ :=
  q.foldr holDir f

theorem holDir_locally_zero {f : Space H T → ℂ} {x : Space H T}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) (a : Fin H) :
    holDir a f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hf.eventually_nhds] with y hy
  have hz : f =ᶠ[𝓝 y] fun _ => 0 := hy
  simp [holDir,Frame.deriv,hz.fderiv_eq]

def holJetForm (q : List (Fin H)) (ω : Form (Space H T) (Dir H T)) :
    Form (Space H T) (Dir H T) :=
  Form.mapCoeff (holWord q) ω

theorem holJetForm_coeff (q : List (Fin H)) (ω : Form (Space H T) (Dir H T))
    (I : Finset (Dir H T)) : Form.coeff I (holJetForm q ω) = holWord q (Form.coeff I ω) := by
  rw [holJetForm,Form.mapCoeff,Form.coeff_ofCoeff]

namespace Graph

variable {n r : ℕ} (A : Graph n r)

/-- A single edge with its relative holomorphic derivatives, pulled
back to the position exterior frame of the full graph. -/
def jetPull (e : Fin r) (q : List (Fin H)) (ω : Form (Space H T) (Dir H T)) :
    Form (Space H T) (PosDir n H T) :=
  fun x => A.parametrixPull e (holJetForm q ω x)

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

def eraseTime (e : Fin m) : GraphDir n m H T → ℂ :=
  fun j => if j = time e then 0 else 1

theorem erase_pos (e : Fin m) (X : Grassmann (PosDir n H T)) :
    scale (eraseTime e) (posEmbed X) = posEmbed X :=
  scale_posEmbed _ (fun i => by simp [eraseTime,time,Sum.inlₗ,Sum.inrₗ]) _

end HTProof.Graph

namespace HTProof

open Grassmann Filter Topology Set MeasureTheory
open scoped Classical

variable {H T : ℕ}

theorem holDir_smooth (a : Fin H) {f : Space H T → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (holDir a f) :=
  hf.fderiv_right (by simp) |>.clm_apply contDiff_const |>.add
    (contDiff_const.mul (hf.fderiv_right (by simp) |>.clm_apply contDiff_const))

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

theorem posEmbed_involute (X : Grassmann (PosDir n H T)) :
    involute (posEmbed (m := m) X) = posEmbed (involute X) := by
  simp only [involute_eq_dilate]
  unfold posEmbed
  exact dilate_map_comm _ _ _

end HTProof.Graph

end
