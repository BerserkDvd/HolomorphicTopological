module

public import HTProof.Defect

/-!
# A particle with a projective symmetry on a line

A complete example for `HTProof.Defect.Background`. The bulk is abelian BF theory with two ghosts
`c₀` and `c₁` on `ℂ^r × ℝ^(1+s)`, `r+s ≥ 1`. On the line `ℝ` there is a particle with the fields `q`
and `p` and the coupling `E = ± p c₀ + c₁ q`. So `c₀` and `c₁` are the ghosts of the symmetries
`q ↦ q + a` and `p ↦ p + b`. These commute only up to a constant. This is an anomaly on the line:
`𝒬 E = c₀ c₁` (`charge_E`), and without a source the couplings are not a solution for all parameters
(`no_solution`). The anomaly is cancelled by the term `e c₀ c₁` of the bulk with the source `-f` on
the line (`solution`). In the graphs `e` stands for a function or form of the position normal to the
line, for example for `½ sign u` if the bulk is a plane.

That a projective action of a symmetry on a quantum mechanics is an anomaly, which a term in a
two-dimensional bulk can cancel, is explained in Gaiotto–Kapustin–Komargodski–Seiberg
(arXiv:1703.00501, appendix D.1).
-/

@[expose] public section
noncomputable section
namespace DefectExamples.ProjectiveLine

open HTProof HTProof.Pairing Operator
open Defect.Intrinsic (DefectData line defectBase_bulk defectBase_field fieldVariation_density
  restrictOp restrictOp_jet)
open Defect.Background (theory bulk defect plainSources multiples multiples_even
  solution_iff_density sum_plainSources)

variable {r s : ℕ}

/-- The free theory of the bulk `ℂ^r × ℝ^(1+s)`: two ghosts `c₀`, `c₁` and their momenta. -/
abbrev BF (r s : ℕ) : PairingData (Fin 2 ⊕ Fin 2) (0+r) (1+s) := cotangent (0+r) (1+s) fun _ => true

/-- The ghost `c_i`. -/
def c (i : Fin 2) : Alg (BF r s).odd (0+r) := jet _ (.inl i) 0

theorem c_odd (i : Fin 2) : Homogeneous (BF r s).odd 1 (c i) :=
  homogeneous_jet (BF r s).odd (.inl i) 0

/-- The density `F = 0`: abelian BF theory has only its kinetic term. -/
def D : MomentumData (0+r) (1+s) (fun _ : Fin 2 => true) where
  Q _ := 0
  W := 0
  baseQ _ := zero_mem _
  baseW := zero_mem _
  parityQ _ := Homogeneous.zero
  parityW := Homogeneous.zero

theorem D_consistent : (BF r s).Consistent D.density :=
  D.consistent (by omega) (fun _ => map_zero _)
    ((congrArg (BF r s).localClass (map_zero D.charge)).trans (map_zero _))

/-- The closed operator `O = c₀ c₁`. -/
def X : Unit → (D (r := r) (s := s)).Descent := fun _ =>
  .ofClosed (O := c 0 * c 1) (mul_mem (baseJets_jet _ _) (baseJets_jet _ _))
    ((c_odd 0).mul (c_odd 1)) (by
      have h (i : Fin 2) : D.charge (c (r := r) (s := s) i) = 0 :=
        (D.charge_jet i 0).trans (map_zero _)
      rw [MomentumData.charge_mul, h, h, zero_mul, mul_zero, add_zero])

/-- The line, with a free particle `q`, `p`. -/
abbrev Line (r s : ℕ) := line (t := 1) (BF r s) fun _ : Unit => false

/-- The restriction of the ghost `c_i` to the line. -/
def ghost (i : Fin 2) : Alg (Line r s).odd 0 := jet _ (.inl (.inl i, 0)) 0

/-- The field `q` on the line. -/
def q : Alg (Line r s).odd 0 := jet _ (.inr (.inl ())) 0

theorem ghost_odd (i : Fin 2) : Homogeneous (Line r s).odd 1 (ghost i) :=
  homogeneous_jet (Line r s).odd (.inl (.inl i, 0)) 0

/-- The restriction of `O = c₀ c₁` to the line. -/
theorem restrict_operator : restrictOp (BF r s) (cotangent 0 1 fun _ : Unit => false)
    ((X (r := r) (s := s) default).operator ∅) = ghost 0 * ghost 1 := by
  rw [X, MomentumData.Descent.ofClosed_empty, map_mul, c, c, restrictOp_jet, restrictOp_jet]
  rfl

/-- The density `E = ± p c₀ + c₁ q` on the line. -/
def E : DefectData (t := 1) (BF r s) (fun _ : Unit => false) (Set.range Sum.inl) where
  R _ := ghost 0
  U := ghost 1 * q
  baseR _ := defectBase_bulk (B := Set.range Sum.inl) (Sum.inl 0, 0) ⟨0, rfl⟩ 0
  baseU := mul_mem (defectBase_bulk (B := Set.range Sum.inl) (Sum.inl 1, 0) ⟨1, rfl⟩ 0)
    (defectBase_field _ _)
  parityR _ := ghost_odd 0
  parityU := (ghost_odd 1).mul (homogeneous_jet (Line r s).odd (.inr (.inl ())) 0)

/-- **The anomaly**: `𝒬 E = c₀ c₁`. -/
theorem charge_E (hc : 0 < r+s) :
    E.charge hc D_consistent.homogeneous E.density = ghost (r := r) (s := s) 0 * ghost 1 := by
  have h1 (i : Fin 2) : E.charge hc D_consistent.homogeneous (ghost (r := r) (s := s) i) = 0 :=
    (E.charge_letter hc _ _).trans ((congrArg _ (fieldVariation_density D i)).trans (map_zero _))
  have h2 : E.charge hc D_consistent.homogeneous (q (r := r) (s := s)) = ghost 0 :=
    (E.charge_field hc _ () 0).trans (iterD_zero _ _)
  have h3 : E.charge hc D_consistent.homogeneous E.density =
      E.charge hc D_consistent.homogeneous (E (r := r) (s := s)).U := by
    rw [E.charge_density, Finset.sum_eq_zero fun a _ => ?_, zero_add]
    exact (congrArg (fun y => _ * _ • y) (h1 0)).trans (by rw [smul_zero, mul_zero])
  rw [h3]
  change E.charge hc _ (ghost 1 * q) = _
  rw [E.charge_mul, h1, h2, zero_mul, zero_add, twist_homogeneous 1 (ghost_odd 1), smul_mul_assoc,
    homogeneous_commute (ghost_odd 1) (ghost_odd 0)]
  norm_num

/-- The coupling on the line, `E ⊗ x` with the source `z f ⊗ x`. -/
abbrev lineCoupling (z : ℂ) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :=
  defect (X (r := r) (s := s)) (.ofSmall ((Line r s).coupling P (E.density_parity one_pos) hx hx'))
    (multiples (plainSources fun _ => z) x) (multiples_even hx' _)

/-- The couplings of the bulk, with the term `e c₀ c₁`, and of the line are a solution. -/
abbrev IsSolution (z : ℂ) (hc : 0 < r+s) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) : Prop :=
  Defect.Solution (theory (X (r := r) (s := s))) (cotangent 0 1 fun _ : Unit => false) one_pos hc
    (Defect.Background.consistent X D_consistent).compatible P (bulk X D_consistent hx hx')
      (lineCoupling z P hx hx')

section Solution

variable (hc : 0 < r+s) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x)

/-- **The term `e c₀ c₁` of the bulk with the source `-f` cancels the anomaly of the particle.** -/
theorem solution : IsSolution (r := r) (s := s) (-1) hc P hx hx' := by
  refine (solution_iff_density X D_consistent one_pos hc E (.inl le_rfl) _).mpr ?_ R P x hx hx'
  rw [charge_E, sum_plainSources, Fintype.sum_unique, neg_one_smul, restrict_operator,
    add_neg_cancel, map_zero]

include hc in
/-- The master equation at every scale. -/
theorem solution_master (L : ℝ) (hL : 0 < L) : Defect.Master (theory (X (r := r) (s := s)))
    (cotangent 0 1 fun _ : Unit => false) P (bulk X D_consistent hx hx')
      (lineCoupling (-1) P hx hx') L :=
  (solution hc P hx hx').master (cotangent_compatible _ _ _) L hL

/-- The differential on the interactions of the line squares to zero. -/
theorem differential_square (Y) :
    ((solution (r := r) (s := s) hc P hx hx').operations (cotangent_compatible _ _ _)).differential
      (((solution hc P hx hx').operations (cotangent_compatible _ _ _)).differential Y) = 0 :=
  HomologicalField.differential_square _ Y

end Solution

/-- **Without the source the couplings are not a solution for all parameters.** -/
theorem no_solution (hc : 0 < r+s) : ¬∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x), IsSolution (r := r) (s := s) 0 hc P hx hx' := by
  intro H
  have h1 := (solution_iff_density X D_consistent one_pos hc E (.inl le_rfl) _).mp H
  rw [charge_E, sum_plainSources, Fintype.sum_unique, zero_smul, add_zero (_ : Alg _ _)] at h1
  have h2 := (Line r s).euler_class (.inl (.inl 0, 0)) h1
  have h3 : euler (Line r s).odd (.inl (.inl 0, 0)) (ghost 0 * ghost 1) = ghost 1 :=
    euler_front _ _ (Algebra.subset_adjoin ⟨.inl (.inl 1, 0), fun h => by simp at h, 0, rfl⟩)
  have h4 : Operator.partialJet (Line r s).odd (.inl (.inl 1, 0)) 0 (ghost 1) = 1 :=
    (partialJet_jet _ _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  have h5 := congrArg (constant (Line r s).odd 0) h4
  rw [h3.symm.trans h2, map_zero, map_zero, map_one] at h5
  exact zero_ne_one h5

end DefectExamples.ProjectiveLine
end
