module

public import HTProof.Fields.IntrinsicOrient
public import HTProof.Fields.IntrinsicWickCharacters
public import HTProof.Fields.IntrinsicMixedClass
public import HTProof.Fields.IntrinsicVector

/-!
# The rescaled theories behind the signs of Wick's theorem

Layer F, for statement D8 of `SPEC.md`, section 7. For `c = i` and for `c = -i` this file defines a
rescaled theory: the bulk coupling, the bulk pairing and the pairing of the defect fields are
multiplied by `couplingFactor`, `bulkFactor` and `defectFactor`. The mixed sums, over the graphs
with both kinds of vertices, with the signs of Wick's theorem are combinations of the sums of the
two rescaled theories (`wick_expansion`, `master_expansion`).

The two components of the vector fields of both rescaled theories are multiples of those of one
vector field (`bulkEta_scaled`, `defectEta_scaled`):

  `bulkEta g = η(g)`,  `defectEtaOf B Y = η(δ) + (-1)^p M(g, δ)`.

The loop parameter is multiplied by `loopSign d` in the first one and by `loopSign p` in the first
term of the second one. `M` is the sum over the tight graphs with both kinds of vertices, with the
sign `mixedMaster`. The comparison uses that on these graphs the numbers of vertices and edges are
related (`tight_count`). The presentations `B` of `g` and `Y` of `δ` do not matter
(`defectEta_independent`).
-/

@[expose] public section
noncomputable section

/-- The dimension of the bulk is positive if the codimension `r+s` of the defect is. This proof has
a name because it occurs in the statements of this file and of others. -/
theorem HTProof.Pairing.Defect.dim_pos {h t r s : ℕ} (hc : 0 < r+s) : 0 < h+r+(t+s) := by omega

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Operator.PairingData Koszul
open Graph.Defect.Intrinsic (Diagram Series mixedOrder mixedMaster tau_full)
open Complex (I)
open scoped Classical

/-- The orientation of the action in Wick's theorem. -/
def wickOrientation (h t r s : ℕ) : Orientation := fun D _ F => mixedOrder D F h t r s

/-- The orientation of the anomaly in Wick's theorem. -/
def masterOrientation (h t r s : ℕ) : Orientation := fun D _ F => mixedMaster D F h t r s

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s : ℕ}
  {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- If the pairing of the defect fields is multiplied by `β`, so is the pairing of the theory on the
defect. -/
theorem theory_scale (odd : ι → Bool) (A : PairingData κ h t) (β : ℂ) :
    theory odd (A.scale β) r = (theory odd A r).scale β := by
  unfold theory PairingData.scale
  congr 1
  funext i j
  cases i <;> cases j <;> simp

section Data

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (c : ℂ)

/-- The rescaled bulk theory. -/
abbrev bulkAt : PairingData ι (h+r) (t+s) := G.scale (bulkFactor h t r s c)

/-- The rescaled theory of the defect fields. -/
abbrev defectAt : PairingData κ h t := A.scale (defectFactor h t c)

variable {G A} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}

/-- The rescaled bulk coupling. -/
abbrev couplingAt (g : G.SpaceAt P (h+r+(t+s))) : (bulkAt G c).SpaceAt P (h+r+(t+s)) :=
  couplingFactor h t r s c • g

/-- The coupling on the defect in the rescaled theory. -/
abbrev lineAt (δ : Coupling G.odd A P r) : Coupling (bulkAt G c).odd (defectAt A c) P r := δ

/-- A presentation of the bulk coupling in the rescaled theory. -/
def presentBulk (B : Presentation G P (h+r+(t+s)) g) :
    Presentation (bulkAt G c) P (h+r+(t+s)) (couplingAt c g) :=
  scaled (F := G) (F' := bulkAt G c) (couplingFactor h t r s c) rfl B
    ((G.present_smul _ _ _).trans (congrArg _ B.presents))

/-- A presentation of the coupling on the defect in the rescaled theory. -/
def presentLine (Y : Presentation (theory G.odd A r) P (h+t) δ) :
    Presentation (theory (bulkAt G c).odd (defectAt A c) r) P (h+t) (lineAt c δ) :=
  scaled (F := theory G.odd A r) (F' := theory G.odd (defectAt A c) r) 1 rfl Y
    ((congrArg ((theory G.odd A r).present Y.word) (funext fun i => one_smul ℂ (Y.coeff i))).trans
      Y.presents)

end Data

/-- The coefficients of the two rescaled theories in the anomaly. -/
def masterCoeff (h t : ℕ) (c : ℂ) : ℂ := if Even (h+t) then -((1 + c) / 2) else -((1 - c) / 2)

/-- The coefficient `masterCoeff` of a rescaled theory in the anomaly, times the factor
`defectFactor` of its vector field and a sign, is minus the coefficient `(1-c)/2` of this theory in
the action. -/
theorem masterCoeff_eq {c : ℂ} (hc : c ^ 2 = -1) :
    masterCoeff h t c * ((-1) ^ (h+t+1) * defectFactor h t c) = -((1 - c) / 2) := by
  unfold masterCoeff defectFactor
  by_cases hp : Even (h+t)
  · rw [ite_eq_left hp, ite_eq_left hp, hp.add_one.neg_one_pow]
    linear_combination (1 / 2) * hc
  · rw [ite_eq_right hp, ite_eq_right hp, (Nat.not_even_iff_odd.mp hp).add_one.neg_one_pow]
    ring

section Expansions

variable [Fintype σ] [Fintype J] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (b : ℕ)

/-- The sum over the graphs with both kinds of vertices in the rescaled theory for `c`. -/
def expansionAt (c : ℂ) : Mixed h t r s σ R :=
  expansion (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B) (presentLine c Y) χ b

/-- The sum over the graphs with both kinds of vertices in a rescaled theory is that of the original
one, if the sign of each graph is multiplied by a character of the numbers of its bulk vertices and
of its edges of both kinds. -/
theorem expansionAt_eq (c : ℂ) : expansionAt φ ψ B Y χ b c = expansion φ ψ B Y
    (weighted (couplingFactor h t r s c) (bulkFactor h t r s c) (defectFactor h t c) χ) b :=
  expansion_scale _ _ _ φ ψ B Y χ b _ _

/-- The sum over the graphs with both kinds of vertices with the signs of Wick's theorem, in terms
of the two rescaled theories. -/
theorem wick_expansion : expansion φ ψ B Y (wickOrientation h t r s) b =
    ((1 - I) / 2) • expansionAt φ ψ B Y (volumeOrientation h t r s) b I +
      ((1 + I) / 2) • expansionAt φ ψ B Y (volumeOrientation h t r s) b (-I) := by
  rw [expansionAt_eq, expansionAt_eq, expansion_combine]
  refine expansion_congr φ ψ B Y (fun d => ?_) b
  rw [wickOrientation, mixedOrder_characters d.E h t r s d.G d.marked]
  unfold weighted
  ring

/-- The sum over the graphs with both kinds of vertices for the anomaly, with the signs of Wick's
theorem, in terms of the two rescaled theories. -/
theorem master_expansion : expansion φ ψ B Y (masterOrientation h t r s) b =
    masterCoeff h t I • expansionAt φ ψ B Y (faceOrientation h t r s) b I +
      masterCoeff h t (-I) • expansionAt φ ψ B Y (faceOrientation h t r s) b (-I) := by
  rw [expansionAt_eq, expansionAt_eq, expansion_combine]
  refine expansion_congr φ ψ B Y (fun d => ?_) b
  rw [masterOrientation, mixedMaster_characters d.E h t r s d.G d.marked]
  unfold weighted masterCoeff
  by_cases hp : Even (h+t)
  · simp only [hp, ite_true]
    ring
  · simp only [hp, ite_false, couplingFactor, bulkFactor, defectFactor]
    ring

end Expansions

/-- The two values of `c` are the square roots of `-1`. -/
theorem square_root {c : ℂ} (h2 : c = I ∨ c = -I) : c ^ 2 = -1 :=
  (sq_eq_sq_iff_eq_or_eq_neg.mpr h2).trans Complex.I_sq

section Factors

variable (h t r s)

/-- The factor of the pairing of the defect fields is not zero. -/
theorem defectFactor_ne_zero {c : ℂ} (hc : c ≠ 0) : defectFactor h t c ≠ 0 := by
  unfold defectFactor
  split_ifs
  · exact hc
  · exact one_ne_zero

/-- The factor of the pairing of the defect fields, to the power of the dimension of the defect, is
the factor `loopSign` of the loop parameter. It is the same for both values of `c`. -/
theorem defectFactor_pow {c : ℂ} (hc : c ^ 2 = -1) :
    defectFactor h t c ^ (h+t) = loopSign (h+t) := by
  unfold defectFactor
  split_ifs with hp
  · exact loopSign_character hp hc
  · rw [one_pow, loopSign, ite_eq_right hp]

/-- In the rescaled bulk theory the loop parameter is multiplied by `loopSign d` for the dimension
`d` of the bulk. This is the same for both values of `c`. -/
theorem factor_loop {c : ℂ} (hc : c ^ 2 = -1) (hd : 0 < h+r+(t+s)) :
    couplingFactor h t r s c ^ (h+r+(t+s)-1) * bulkFactor h t r s c ^ (h+r+(t+s)) =
      loopSign (h+r+(t+s)) := by
  unfold couplingFactor bulkFactor
  generalize h+r+(t+s) = d at *
  by_cases h₁ : Even d <;> by_cases h₂ : Even (h+t) <;> simp only [h₁, h₂, ite_true, ite_false]
  · rw [one_pow, one_mul, loopSign_character h₁ hc]
  · have ho : Odd (d-1) := Nat.Even.sub_odd hd h₁ odd_one
    rw [← pow_mul, ← pow_mul, (h₁.mul_left _).neg_one_pow, mul_one, loopSign, ite_eq_left h₁,
      mul_comm, pow_mul, ho.neg_one_pow]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h₁
    rw [show (2*k+1) / 2 = k by omega, Nat.add_sub_cancel, loopSign, ite_eq_right h₁, mul_pow,
      pow_mul c, hc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨k * (2*k+1) + k, by ring⟩
  · rw [one_pow, one_pow, one_mul, loopSign, ite_eq_right h₁]

/-- The relation between the numbers of vertices and edges of a tight graph with both kinds of
vertices. For `b` bulk and `a` defect vertices, `x` bulk and `y` defect edges it is
`d b + p a = (d-1) x + (p-1) y + p + 1`, with the dimensions `d` of the bulk and `p` of the
defect. -/
theorem tight_count (d : Diagram h t r s) (ht : d.Tight) :
    ((h+r+(t+s) : ℕ) : ℤ) * d.Dᶜ.card + ((h+t : ℕ) : ℤ) * d.D.card =
      (((h+r+(t+s) : ℕ) : ℤ) - 1) * d.Eᶜ.card + (((h+t : ℕ) : ℤ) - 1) * d.E.card +
        ((h+t : ℕ) : ℤ) + 1 := by
  have h0 := ht.1
  rw [ht.2.1, tau_full d.D d.G d.marked, ← ht.2.1] at h0
  have hn : (d.D.card : ℤ) + d.Dᶜ.card = d.n := by
    exact_mod_cast (Finset.card_add_card_compl d.D).trans (Fintype.card_fin _)
  have hm : (d.E.card : ℤ) + d.Eᶜ.card = d.m + 1 := by
    exact_mod_cast (Finset.card_add_card_compl d.E).trans (Fintype.card_fin _)
  push_cast
  linear_combination h0 + (h + t : ℤ) * hn - (h + t - 1 : ℤ) * hm

omit h t r s in
/-- The parities in the relation of `tight_count`, if the dimension `p` of the defect is even:
`x + y` is odd if `d` is even, and `b + y` is odd if `d` is odd. -/
theorem count_parity {d p b a x y : ℕ} (hp : Even p)
    (hn : (d : ℤ) * b + (p : ℤ) * a = ((d : ℤ) - 1) * x + ((p : ℤ) - 1) * y + (p : ℤ) + 1) :
    (Even d → Odd (x + y)) ∧ (¬Even d → Odd (b + y)) := by
  obtain ⟨q, rfl⟩ := hp
  constructor
  · rintro ⟨j, rfl⟩
    refine (Int.odd_coe_nat _).mp ⟨j * x + q * y + q - j * b - q * a, ?_⟩
    push_cast at hn ⊢
    linear_combination hn
  · intro hd
    obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hd
    refine (Int.odd_coe_nat _).mp ⟨j * x + q * y + q - j * b - q * a, ?_⟩
    push_cast at hn ⊢
    linear_combination hn

omit h t r s in
/-- For an odd exponent `k` the character `c^k`, for `c = i` or `c = -i`, is `c` times the
combination of `i^k` and `(-i)^k` in the signs of the anomaly. -/
theorem odd_character {c : ℂ} (hc : c = I ∨ c = -I) {k : ℕ} (hk : Odd k) :
    c ^ k = c * (-((1 + I) / 2) * I ^ k + -((1 - I) / 2) * (-I) ^ k) := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_succ, pow_succ I, pow_succ (-I), pow_mul, pow_mul, pow_mul, square_root hc,
    square_root (.inl rfl), square_root (.inr rfl)]
  linear_combination c * (-1) ^ j * Complex.I_sq

/-- For a tight graph the character of the rescaled theory times the sign in the proof of existence
is the sign of Wick's theorem, up to a factor which does not depend on the graph. -/
theorem weighted_tight {c : ℂ} (hc : c = I ∨ c = -I) (d : Diagram h t r s) (ht : d.Tight) :
    weighted (couplingFactor h t r s c) (bulkFactor h t r s c) (defectFactor h t c)
        (faceOrientation h t r s) d.D d.G d.E =
      (-1) ^ (h+t) * defectFactor h t c * masterOrientation h t r s d.D d.G d.E := by
  have hn := tight_count h t r s d ht
  rw [weighted, masterOrientation, mixedMaster_characters d.E h t r s d.G d.marked]
  generalize faceOrientation h t r s d.D d.G d.E = z
  unfold couplingFactor bulkFactor defectFactor
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s)) <;>
    simp only [hp, hd, ite_true, ite_false, one_pow, one_mul, mul_one]
  · have ho : Odd (d.Eᶜ.card + d.E.card) := (count_parity hp hn).1 hd
    rw [hp.neg_one_pow, ← pow_add, ← pow_add, ← pow_add, odd_character hc ho]
    ring
  · have ho : Odd (d.Dᶜ.card + d.E.card) := (count_parity hp hn).2 hd
    have hx := odd_character hc ho
    rw [pow_add, pow_add, pow_add] at hx
    rw [hp.neg_one_pow, mul_pow, mul_pow, mul_pow]
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2 + 1)) ^ d.Dᶜ.card = u
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2)) ^ d.Eᶜ.card = v
    linear_combination z * u * v * hx
  · rw [(Nat.not_even_iff_odd.mp hp).neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp hp).neg_one_pow]
    ring

end Factors

section Congruence

variable {ν : Type} {H T : ℕ} {odd : ν → Bool} {p p' : ν → ν → ℂ}
  (h₁ : ∀ i j, p i j ≠ 0 → (-1 : ℂ) ^ ((odd i).toNat + (odd j).toNat) = (-1 : ℂ) ^ (H+T-1))
  (h₂ : ∀ i j, p' i j ≠ 0 → (-1 : ℂ) ^ ((odd i).toNat + (odd j).toNat) = (-1 : ℂ) ^ (H+T-1))
  (hp : p = p') (hd : 0 < H+T)

include hp

/-- Eta depends only on the pairing, and not on the proof that the pairing is compatible with the
parities. -/
theorem _root_.HTProof.Pairing.Operator.PairingData.eta_ext
    (hf : (PairingData.mk odd p h₁).fields.Compatible)
    (hf' : (PairingData.mk odd p' h₂).fields.Compatible)
    (g : (PairingData.mk odd p h₁ : PairingData ν H T).SpaceAt P (H+T)) :
    (PairingData.mk odd p h₁).eta hd hf P g = (PairingData.mk odd p' h₂).eta hd hf' P g := by
  subst hp
  rfl

variable [Fintype σ] [Fintype J] (φ : TestField odd H T σ J) (L : ℝ)

/-- The effective action depends only on the pairing, and not on the proof that the pairing is
compatible with the parities. -/
theorem _root_.HTProof.Pairing.Operator.PairingData.effectiveAction_ext
    (hf : (PairingData.mk odd p h₁).fields.Compatible)
    (hf' : (PairingData.mk odd p' h₂).fields.Compatible)
    (g : (PairingData.mk odd p h₁ : PairingData ν H T).SpaceAt P (H+T)) :
    (PairingData.mk odd p h₁).effectiveAction φ P g hf hd L =
      (PairingData.mk odd p' h₂).effectiveAction φ P g hf' hd L := by
  subst hp
  rfl

/-- The anomaly depends only on the pairing, and not on the proof that the pairing is compatible
with the parities. -/
theorem _root_.HTProof.Pairing.Operator.PairingData.quantumDefect_ext
    (hf : (PairingData.mk odd p h₁).fields.Compatible)
    (hf' : (PairingData.mk odd p' h₂).fields.Compatible)
    (g : (PairingData.mk odd p h₁ : PairingData ν H T).SpaceAt P (H+T)) :
    (PairingData.mk odd p h₁).quantumDefect φ P g hf hd L =
      (PairingData.mk odd p' h₂).quantumDefect φ P g hf' hd L := by
  subst hp
  rfl

end Congruence

section Equations

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The vector field on the bulk coupling, for the signs of Wick's theorem. -/
def bulkEta (hG : G.fields.Compatible) (hd : 0 < h+r+(t+s)) (g : G.SpaceAt P (h+r+(t+s))) :
    G.SpaceAt P (h+r+(t+s)+1) :=
  G.eta hd hG (P.withLoop (loopSign (h+r+(t+s)))) g

/-- The propagator of the rescaled bulk theory is graded symmetric. -/
theorem compatibleAt (c : ℂ) (hG : G.fields.Compatible) :
    (bulkAt G c).fields.Compatible := G.scale_compatible _ hG

/-- The propagator of the rescaled theory of the defect fields is graded symmetric. -/
theorem lineCompatibleAt (c : ℂ) (hA : A.fields.Compatible) :
    (defectAt A c).fields.Compatible := A.scale_compatible _ hA

/-- The vector field of the rescaled bulk theory is a multiple of `bulkEta`. -/
theorem bulkEta_scaled {c : ℂ} (h2 : c ^ 2 = -1) (hG : G.fields.Compatible)
    (hd : 0 < h+r+(t+s)) (g : G.SpaceAt P (h+r+(t+s))) :
    ((bulkAt G c).eta hd (compatibleAt c hG) P (couplingAt c g)).val =
      (bulkFactor h t r s c * couplingFactor h t r s c ^ 2) • (bulkEta hG hd g).val := by
  refine (G.eta_scale (bulkFactor h t r s c) hd hG P (couplingAt c g)).trans ?_
  refine (congrArg (bulkFactor h t r s c • ·) ((G.eta_smul (couplingFactor h t r s c) hd hG
    (P.withLoop (bulkFactor h t r s c ^ (h+r+(t+s)))) g).trans (congrArg (_ • ·)
      (G.eta_withLoop_mul hd hG g _ _)))).trans ?_
  dsimp only
  rw [factor_loop h t r s h2 hd, smul_smul]
  rfl

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

/-- The vector field on the coupling of the defect, for the signs of Wick's theorem: the
contribution of the defect fields alone and the sum over the tight graphs with both kinds of
vertices. -/
def defectEtaOf : (theory G.odd A r).SpaceAt P (h+t+1) :=
  (theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t))) δ +
    (-1 : ℂ) ^ (h+t) • mixedVector B Y (masterOrientation h t r s) hd hc

/-- The vector field of the rescaled theory on the coupling of the defect is a multiple of
`defectEtaOf`. -/
theorem defectEta_scaled {c : ℂ} (h2 : c = I ∨ c = -I) :
    (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
      (lineCompatibleAt c hA)).val = defectFactor h t c • (defectEtaOf B Y hA hd hc).val := by
  have h4 : ((theory (bulkAt G c).odd (defectAt A c) r).eta hd
      (compatible (bulkAt G c).odd (defectAt A c) (lineCompatibleAt c hA) r) P (lineAt c δ)).val =
        defectFactor h t c • ((theory G.odd A r).eta hd (compatible G.odd A hA r)
          (P.withLoop (loopSign (h+t))) δ).val := by
    have h5 := congrArg PairingData.pair (theory_scale (r := r) G.odd A (defectFactor h t c))
    refine (congrArg Subtype.val (eta_ext (theory G.odd (defectAt A c) r).parity
      ((theory G.odd A r).scale (defectFactor h t c)).parity h5 hd _
      ((theory G.odd A r).scale_compatible _ (compatible G.odd A hA r)) δ)).trans ?_
    refine ((theory G.odd A r).eta_scale (defectFactor h t c) hd (compatible G.odd A hA r) P
      δ).trans ?_
    rw [defectFactor_pow h t (square_root h2)]
  have h5 : mixedEta (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hc =
      (defectFactor h t c * (-1) ^ (h+t)) • mixedEta B Y (masterOrientation h t r s) hc := by
    refine (mixedEta_scale B Y (χ := faceOrientation h t r s) hc _ _ _ _ _).trans ?_
    rw [← mixedEta_smul]
    refine mixedEta_congr B Y hc fun d ht => ?_
    rw [weighted_tight h t r s h2 d ht]
    ring
  refine (congrArg₂ (· + ·) h4 (h5.trans (mul_smul _ _ _))).trans ?_
  exact (smul_add _ _ _).symm

/-- **The vector field on the coupling of the defect does not depend on the presentations.** -/
theorem defectEta_independent (B' : Presentation G P (h+r+(t+s)) g)
    (Y' : Presentation (theory G.odd A r) P (h+t) δ) :
    defectEtaOf B Y hA hd hc = defectEtaOf B' Y' hA hd hc := by
  have h1 := mixed_independent hd hc (presentBulk I B) (presentLine I Y) (presentBulk I B')
    (presentLine I Y')
  have h2 : defectMC (presentBulk I B) (presentLine I Y) (faceOrientation h t r s) hd hc
      (lineCompatibleAt I hA) = defectMC (presentBulk I B') (presentLine I Y')
        (faceOrientation h t r s) hd hc (lineCompatibleAt I hA) :=
    Subtype.ext (congrArg (_ + ·) h1)
  have h3 := (defectEta_scaled B Y hA hd hc (Or.inl rfl)).symm.trans
    ((congrArg Subtype.val h2).trans (defectEta_scaled B' Y' hA hd hc (Or.inl rfl)))
  exact Subtype.ext (smul_right_injective _ (defectFactor_ne_zero h t Complex.I_ne_zero) h3)

end Equations

end HTProof.Pairing.Defect.Intrinsic
end
