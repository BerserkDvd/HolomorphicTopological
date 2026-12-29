module

public import HTProof.Fields.DefectMomentum
public import HTProof.Fields.OrientedWickExistence
public import HTProof.Examples.Consistency

/-!
# Densities which define theories with a linear defect

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, the defect is
`ℂ^h × ℝ^t`. A density `F` in the bulk and a density `E` on the defect define a theory with a defect
(`Intrinsic.Consistent`) if over every parameter algebra, for every even parameter `x` of its ideal,
the couplings `F ⊗ x` and `E ⊗ x` define a perturbative theory (`IsTheory`). By the existence
theorem this is so if and only if `F` defines a theory in the bulk (`PairingData.Consistent`) and
the vector field on the defect vanishes at `F ⊗ x`, `E ⊗ x` (`Intrinsic.consistent_iff_eta`).

Let the defect have fields `Y^α` with momenta `b_α`. Let `E = (-1)^(r+s) ∑_α b_α R^α + U`, where
`R^α` and `U` contain no momenta of the defect, and let `𝒬` be the total charge, both as in
`HTProof/Fields/DefectMomentum.lean`. Assume that `F` defines a theory in the bulk, and one of two
conditions (`Intrinsic.TreeCoupled`): `s ≥ 2`, or the fields of the bulk are of two types which are
paired only with each other, no term of `F` has two fields of the first type, and `E` has none. Then
only graphs with a single edge join the bulk to the defect in the vector field. If there is a
topological direction along the defect, or if the `R^α` lower a height of the fields `Y`, for
example if they contain only bulk fields or are zero (`Intrinsic.DefectData.Lowering`), then `F` and
`E` define a theory if and only if

  `𝒬 R^α = 0` for all `α`, and `𝒬 U` is a total derivative along the defect, up to a constant

(`Intrinsic.DefectData.consistent_iff`). For any defect of dimension at least one this condition is
necessary (`Intrinsic.DefectData.classical`). In the remaining cases graphs with a loop can
contribute, and nothing is said here about sufficient conditions.

A defect without fields of its own can be a point. Then `F ⊗ x` and `E ⊗ y` are taken with
independent even parameters (`Oriented.Consistent`), and again `F` and `E` define a theory if and
only if `F` defines a theory in the bulk and the vector field on the defect vanishes
(`Oriented.consistent_iff_eta`).

As in `HTProof/Examples/Consistency.lean`, the theories are perturbative, on flat space, around zero
fields, and constants in the couplings and in the vector field are dropped.

**Sources.** The structure is due to Gaiotto–Kulp–Wu, see `Defect/Theory.lean`. For theories on
`ℂ × ℝ` which are linear in the momenta Dimofte–Niu–Py (arXiv:2508.11749, sections 4.2 and 4.3)
count edges in the same way.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect

open Koszul TensorProduct Operator
open scoped Classical

/-- A density in the bulk defines a theory if and only if its couplings are zeros of the vector
field on the bulk coupling, which has the sign of Wick's theorem in the loop parameter. -/
theorem consistent_iff_bulkEta {ι : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
    {F : Alg G.odd (h+r)} (hd : 0 < h+r+(t+s)) (hG : G.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) : G.Consistent F ↔
      ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
        (hx' : P.parity x = x), Intrinsic.bulkEta hG hd (G.coupling P hF hx hx') = 0 := by
  refine ⟨fun he R _ _ P x hx hx' => he.eta_loop P hx hx' _, fun he => ⟨hd, hG, hF, ?_⟩⟩
  refine fun R _ _ P x hx hx' => Subtype.ext ?_
  let c := PairingData.loopSign (h+r+(t+s))
  have h1 : c * c = 1 := by
    unfold c PairingData.loopSign
    split_ifs
    · rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    · exact one_mul 1
  have h2 (Q : Parameters R) (hQ : Q = P) (hq : x ∈ Q.ideal) (hq' : Q.parity x = x) :
      (G.eta hd hG Q (G.coupling Q hF hq hq')).val =
        (G.eta hd hG P (G.coupling P hF hx hx')).val := by
    subst hQ
    rfl
  have h3 := G.eta_withLoop_mul hd hG (G.coupling P hF hx hx') c c
  rw [h1] at h3
  exact ((h2 _ P.withLoop_one hx hx').symm.trans h3.symm).trans
    (congrArg Subtype.val (he R (P.withLoop c) x hx hx'))

namespace Intrinsic

variable {ι κ : Type} {h t r s : ℕ}

/-- **The densities `F` in the bulk and `E` on the defect define a perturbative theory.** Over
every parameter algebra and for every even `x` in its ideal the couplings `F ⊗ x` and `E ⊗ x`
satisfy `IsTheory`. -/
def Consistent (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (F : Alg G.odd (h+r))
    (E : Alg (theory G.odd A r).odd h) : Prop :=
  ∃ (_ : 0 < h+t) (_ : 0 < r+s) (_ : G.fields.Compatible) (_ : A.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (theory G.odd A r).odd (h+t) E),
    ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x), IsTheory (P := P) (G.coupling P hF hx hx')
        ((theory G.odd A r).coupling P hE hx hx')

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {F : Alg G.odd (h+r)}
  {E : Alg (theory G.odd A r).odd h}

/-- Two densities define a theory with a defect if and only if the bulk density defines a theory and
the couplings on the defect are zeros of the vector field. -/
theorem consistent_iff_eta (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible)
    (hA : A.fields.Compatible) (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (hE : Homogeneous (theory G.odd A r).odd (h+t) E) :
    Consistent G A F E ↔ G.Consistent F ∧ ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R)
      (x : R) (hx : x ∈ P.ideal) (hx' : P.parity x = x),
        defectEta hA hd hc (G.coupling P hF hx hx')
          ((theory G.odd A r).coupling P hE hx hx') = 0 := by
  rw [consistent_iff_bulkEta (dim_pos hc) hG hF]
  constructor
  · rintro ⟨_, _, _, _, _, _, he⟩
    exact ⟨fun R _ _ P x hx hx' => ((isTheory_iff hG hA hd hc).mp (he R P x hx hx')).1,
      fun R _ _ P x hx hx' => ((isTheory_iff hG hA hd hc).mp (he R P x hx hx')).2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hd, hc, hG, hA, hF, hE, fun R _ _ P x hx hx' =>
      (isTheory_iff hG hA hd hc).mpr ⟨h2 R P x hx hx', h3 R P x hx hx'⟩⟩

/-- The bulk of a theory with a defect is a theory. -/
theorem Consistent.bulk (he : Consistent G A F E) : G.Consistent F := by
  obtain ⟨hd, hc, hG, hA, hF, hE, -⟩ := id he
  exact ((consistent_iff_eta hd hc hG hA hF hE).mp he).1

section Momentum

variable [Fintype ι] [Fintype κ] {o : κ → Bool} {B : Set ι} (D : DefectData G o B)

section Necessary

variable (he : Consistent G (cotangent h t o) F D.density) (hc : 0 < r+s) (hm : TreeCoupled G F B)

include hm

/-- Let `TreeCoupled` hold, so that only graphs with a single edge join the bulk to the defect in
the vector field. If `F` and `E = (-1)^(r+s) ∑ b_α R^α + U` define a theory with a defect, then `𝒬
E` is a total derivative along the defect, up to a constant. This is the case of the loop parameter
zero. -/
theorem DefectData.class_zero :
    (line G o).localClass (D.charge hc he.bulk.homogeneous D.density) = 0 := by
  obtain ⟨hd, -, hG, hA, hF, hE, -⟩ := id he
  let P := (Parameters.truncated 3).withLoop 0
  have h1 := ((consistent_iff_eta hd hc hG hA hF hE).mp he).2 _ P _ (Parameters.coupling_mem 3) rfl
  exact (line G o).class_zero_of_tmul (pow_ne_zero (h+r+(t+s)) (by norm_num : (-1 : ℂ) ≠ 0))
    ((D.eta_momentum_limit P (Parameters.coupling_mem 3) rfl hd hc hF hG hm
      (zero_smul _ _)).symm.trans (congrArg Subtype.val h1))

/-- **The classical condition is necessary for every defect of dimension at least one.** Let
`TreeCoupled` hold, so that only graphs with a single edge join the bulk to the defect in the vector
field. If `F` and `E = (-1)^(r+s) ∑ b_α R^α + U` define a theory with a defect, then `𝒬 R^α = 0` for
all `α` and `𝒬 U` is a total derivative along the defect, up to a constant. -/
theorem DefectData.classical : (∀ a, D.charge hc he.bulk.homogeneous (D.R a) = 0) ∧
    (line G o).localClass (D.charge hc he.bulk.homogeneous D.U) = 0 :=
  (D.class_zero_iff hc he.bulk.homogeneous).mp (D.class_zero he hc hm)

end Necessary

variable (hB : G.Consistent F) (hd : 0 < h+t) (hc : 0 < r+s) (hm : TreeCoupled G F B)
  (ht : 1 ≤ t ∨ D.Lowering)

include hd hm ht

/-- Let `F` define a theory in the bulk, and let `TreeCoupled` hold, so that only graphs with a
single edge join the bulk to the defect in the vector field. Let there be a topological direction
along the defect, or let the `R^α` lower a height. Then `F` and `E = (-1)^(r+s) ∑ b_α R^α + U`
define a theory with a defect if and only if `𝒬 E` is a total derivative along the defect, up to a
constant. -/
theorem DefectData.consistent_iff_class : Consistent G (cotangent h t o) F D.density ↔
    (line G o).localClass (D.charge hc hB.homogeneous D.density) = 0 := by
  refine ⟨fun he => D.class_zero he hc hm, fun h0 => ?_⟩
  refine (consistent_iff_eta hd hc hB.compatible (cotangent_compatible h t o) hB.homogeneous
    (D.density_parity hd)).mpr ⟨hB, fun R _ _ P x hx hx' => Subtype.ext ?_⟩
  refine (D.eta_momentum P hx hx' hd hc hB.homogeneous hB.compatible hm ht).trans ?_
  rw [h0, zero_tmul, smul_zero]
  rfl

/-- **The criterion for a theory with a defect which is linear in the momenta.** Let `F` define a
theory in the bulk, and let `TreeCoupled` hold, so that only graphs with a single edge join the bulk
to the defect in the vector field. Let there be a topological direction along the defect, or let the
`R^α` lower a height, for example let them be zero. Then `F` and `E = (-1)^(r+s) ∑ b_α R^α + U`
define a theory with a defect if and only if `𝒬 R^α = 0` for all `α` and `𝒬 U` is a total derivative
along the defect, up to a constant. -/
theorem DefectData.consistent_iff : Consistent G (cotangent h t o) F D.density ↔
    (∀ a, D.charge hc hB.homogeneous (D.R a) = 0) ∧
      (line G o).localClass (D.charge hc hB.homogeneous D.U) = 0 :=
  (D.consistent_iff_class hB hd hc hm ht).trans (D.class_zero_iff hc hB.homogeneous)

end Momentum

end Intrinsic

namespace Oriented

variable {ι : Type} {h t r s : ℕ}

/-- **The densities `F` in the bulk and `E` on a defect without fields of its own define a
perturbative theory.** Over every parameter algebra and for all even `x` and `y` in its ideal the
couplings `F ⊗ x` and `E ⊗ y` satisfy `IsTheory`. -/
def Consistent (G : PairingData ι (h+r) (t+s)) (F : Alg G.odd (h+r))
    (E : Alg (labels G.odd h t r).odd h) : Prop :=
  ∃ (_ : 0 < r+s) (_ : G.fields.Compatible) (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (hE : Homogeneous (labels G.odd h t r).odd (h+t) E),
    ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x y : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y),
      IsTheory (P := P) (G.coupling P hF hx hx') ((labels G.odd h t r).coupling P hE hy hy')

variable {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)}
  {E : Alg (labels G.odd h t r).odd h}

/-- Two densities define a theory with a defect if and only if the bulk density defines a theory and
the couplings on the defect are zeros of the vector field. -/
theorem consistent_iff_eta (hc : 0 < r+s) (hG : G.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (labels G.odd h t r).odd (h+t) E) :
    Consistent G F E ↔ G.Consistent F ∧ ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R)
      (x y : R) (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal)
      (hy' : P.parity y = y), defectEta hc (G.coupling P hF hx hx')
        ((labels G.odd h t r).coupling P hE hy hy') = 0 := by
  rw [consistent_iff_bulkEta (dim_pos hc) hG hF]
  constructor
  · rintro ⟨_, _, _, _, he⟩
    exact ⟨fun R _ _ P x hx hx' => ((isTheory_iff hG hc).mp (he R P x x hx hx' hx hx')).1,
      fun R _ _ P x y hx hx' hy hy' => ((isTheory_iff hG hc).mp (he R P x y hx hx' hy hy')).2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hc, hG, hF, hE, fun R _ _ P x y hx hx' hy hy' =>
      (isTheory_iff hG hc).mpr ⟨h2 R P x hx hx', h3 R P x y hx hx' hy hy'⟩⟩

/-- The bulk of a theory with a defect is a theory. -/
theorem Consistent.bulk (he : Consistent G F E) : G.Consistent F := by
  obtain ⟨hc, hG, hF, hE, -⟩ := id he
  exact ((consistent_iff_eta hc hG hF hE).mp he).1

end Oriented

end HTProof.Pairing.Defect
end
