module

public import HTProof.Examples.ChiralSurface
public import HTProof.Examples.Quivers.Anomaly
public import HTProof.Examples.Quivers.Forms
public import HTProof.Uniform.DefectNames

/-!
# Chiral matter on a surface, for all sizes at once: definitions and values

Layer D, for an example of M6 of `SPEC.md`, section 8, in which the graphs have loops. In the bulk `ℂ^(1+r) × ℝ^s`
there is the gauge theory of a quiver with the arrows `μ`. On the surface `ℂ` there are chiral fields: even ones for the
arrows `μ₀` (`βγ` systems) and odd ones for the arrows `μ₁` (chiral fermions) of two other quivers with the same nodes.
An arrow to or from a flavour node is a field in the fundamental or antifundamental representation of the gauge node at
the other end, and a loop is a field in the adjoint representation.

* `chiral μ₀ μ₁` is the free theory of the chiral fields and their momenta, `chiralTypes a₀ a₁` are the types of their
  indices, and `surfaceNames` are the names of the entries of all letters on the surface.
* `chiralCoupling a a₀ a₁ P hx he` is the uniform coupling: the sum over the chiral fields `Y_j` of
  `(-1)^(r+s) ([b_j c Y_j] - ε_j [b_j Y_j c]) x`, with the ghosts of the two nodes. Its value is the coupling of the
  chiral fields in the two representations of the gauge algebra (`value_chiralTerms`).
* `surfaceAnomaly μ a₀ a₁ r s` is the anomaly in words. An arrow from `c` to `d` contributes
  `[∂c_d c_d] ⊗ ν_c + [∂c_c c_c] ⊗ ν_d - [∂c_c] [c_d] - [∂c_d] [c_c]` (`arrowLevel`), with the factor `-½` for the even
  and `½` for the odd fields. Its value is the anomaly at one loop `-½ ∑ Str(ρ(b_p) ρ(b_q)) [∂c^p c^q]`
  (`value_surfaceAnomaly`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Pairing.Examples (ChiralDefect.ghost ChiralDefect.matter ChiralDefect.momentum ChiralDefect.matterDensity)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

variable {Γ F μ μ₀ μ₁ : Type} (a : Types μ (Γ ⊕ F)) (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F)) {r s : ℕ}

/-! ## The fields on the surface -/

section Fields

variable (μ₀ μ₁) in
/-- **The free theory on the surface**: chiral fields `Y_j`, which are even for `j ∈ μ₀` and odd for `j ∈ μ₁`, and their
momenta. -/
abbrev chiral : PairingData ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) 1 0 := cotangent 1 0 (Pairing.Examples.ChiralDefect.parity μ₀ μ₁)

/-- The types of the chiral fields and of their momenta. -/
abbrev chiralTypes : Types ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) (Γ ⊕ F) := cotangentTypes (a₀.sum a₁)

theorem chiral_compatible : (chiral μ₀ μ₁).fields.Compatible := cotangent_compatible _ _ _

theorem chiralTypes_opposite : Opposite (chiralTypes a₀ a₁) (chiral μ₀ μ₁) := cotangentTypes_opposite _ _ _ _

variable {I : Type} (τ : I → Γ ⊕ F)

/-- The label of an entry of a chiral field. -/
def chiralName : Entry (a₀.sum a₁) τ → Components (Indices τ) a₀ ⊕ Components (Indices τ) a₁
  | ⟨(.inl j, p, p'), h⟩ => .inl ⟨j, ⟨p, h.1⟩, ⟨p', h.2⟩⟩
  | ⟨(.inr j, p, p'), h⟩ => .inr ⟨j, ⟨p, h.1⟩, ⟨p', h.2⟩⟩

theorem chiralName_injective : Function.Injective (chiralName a₀ a₁ τ) := by
  rintro ⟨⟨j | j, p, p'⟩, h⟩ ⟨⟨j' | j', r, r'⟩, h'⟩ hxy <;>
    simp only [chiralName, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hxy
  · obtain rfl : j = j' := congrArg Sigma.fst hxy
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    obtain rfl : p = r := congrArg (fun x => x.1.1) h1
    obtain rfl : p' = r' := congrArg (fun x => x.2.1) h1
    rfl
  · obtain rfl : j = j' := congrArg Sigma.fst hxy
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    obtain rfl : p = r := congrArg (fun x => x.1.1) h1
    obtain rfl : p' = r' := congrArg (fun x => x.2.1) h1
    rfl

/-- The names of the entries of the chiral fields and of their momenta. -/
def chiralNames : Names (chiralTypes a₀ a₁) τ (chiral μ₀ μ₁).odd
    (chiral (Components (Indices τ) a₀) (Components (Indices τ) a₁)).odd :=
  cotangentNames (chiralName_injective a₀ a₁ τ) (by rintro ⟨⟨j | j, p, p'⟩, h⟩ <;> rfl)

theorem chiralNames_respects : (chiralNames a₀ a₁ τ).Respects := cotangentNames_respects _ _

variable (r s) in
/-- **The names of the entries of all letters on the surface.** -/
def surfaceNames : Names (defectTypes (types a) (chiralTypes a₀ a₁) r) τ
    (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd
      (theory (Entries (Indices τ) a (1 + r) (0 + s)).odd
        (chiral (Components (Indices τ) a₀) (Components (Indices τ) a₁)) r).odd :=
  (names a (1 + r) (0 + s) τ).onDefect (chiralNames a₀ a₁ τ)

end Fields

/-! ## The letters -/

section Letters

/-- The letter `∂^u c_γ` on the surface, without normal derivatives. -/
abbrev surfaceGhost (γ : Γ) (u : Fin 1 → ℕ) : Jet (Label ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) r) 1 :=
  (.inl (.inl (.inl γ), 0), u)

/-- The letter `Y_j`. -/
abbrev chiralLetter (j : μ₀ ⊕ μ₁) : Jet (Label ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) r) 1 := (.inr (.inl j), 0)

/-- The letter `b_j`, the momentum of a chiral field. -/
abbrev chiralMomentum (j : μ₀ ⊕ μ₁) : Jet (Label ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) r) 1 := (.inr (.inr j), 0)

variable (Γ μ μ₀ μ₁ r s) in
/-- The product of the given cyclic words in the letters on the surface, as an interaction. -/
abbrev surfaceWords (L : List (List (Jet (Label ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) r) 1))) :
    Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 := wordClass _ 1 (wordProduct _ L)

variable (r s) in
/-- **The coupling of the chiral fields** without the parameter: `(-1)^(r+s) ∑_j ([b_j c Y_j] - ε_j [b_j Y_j c])` with
the ghosts of the two nodes of the arrow `j`, where `ε_j = 1` for the even and `ε_j = -1` for the odd fields. At a
flavour node there is no ghost. -/
def chiralTerms [Fintype μ₀] [Fintype μ₁] : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 :=
  (-1 : ℂ) ^ (r + s) • ∑ j, (Sum.elim (fun γ => surfaceWords Γ μ μ₀ μ₁ r s
      [[chiralMomentum j, surfaceGhost γ 0, chiralLetter j]]) (fun _ => 0) ((a₀.sum a₁).src j) -
    Sum.elim (fun _ => 1) (fun _ => -1 : _ → ℂ) j • Sum.elim (fun γ => surfaceWords Γ μ μ₀ μ₁ r s
      [[chiralMomentum j, chiralLetter j, surfaceGhost γ 0]]) (fun _ => 0) ((a₀.sum a₁).tgt j))

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- The parity of the words of the coupling. -/
theorem sign_chiral (j : μ₀ ⊕ μ₁) (w : List (Jet (Label ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) ((μ₀ ⊕ μ₁) ⊕ (μ₀ ⊕ μ₁)) r) 1))
    (hw : ∃ γ, w = [chiralMomentum j, surfaceGhost γ 0, chiralLetter j] ∨
      w = [chiralMomentum j, chiralLetter j, surfaceGhost γ 0]) : (-1 : ℂ) ^ (([w].map (deg (letterOdd
        (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1))).sum) = (-1) ^ (1 + 0) := by
  let o := letterOdd (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1
  have h1 : Point.par o (chiralMomentum j) = Point.par o (chiralLetter j) := by
    change (j.isRight ^^ decide (Odd (1 + 0 - 1))).toNat = j.isRight.toNat
    simp
  have h2 (γ : Γ) : Point.par o (surfaceGhost γ 0) = 1 := rfl
  obtain ⟨γ, rfl | rfl⟩ := hw <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, add_zero] <;>
    change (-1 : ℂ) ^ (Point.par o _ + (Point.par o _ + Point.par o _)) = _ <;> rw [h1, h2]
  · rw [show Point.par o (chiralLetter j) + (1 + Point.par o (chiralLetter j)) =
      2 * Point.par o (chiralLetter j) + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow]
    norm_num
  · rw [show Point.par o (chiralLetter j) + (Point.par o (chiralLetter j) + 1) =
      2 * Point.par o (chiralLetter j) + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow]
    norm_num

/-- The coupling of the chiral fields is a uniform interaction without momenta of the bulk. -/
theorem chiralTerms_few [Fintype μ₀] [Fintype μ₁] {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (chiralTerms (μ := μ) a₀ a₁ r s ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈
      fewCouplings (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd
        (defectTypes (types a) (chiralTypes a₀ a₁) r) 1 P (fun l => l.isLeft = true) (wallKind IsMomentum) 0
          (1 + 0) := by
  have h (w) (h1 : (letterTypes (defectTypes (types a) (chiralTypes a₀ a₁) r) 1).IsClosed w) (j)
      (h2 : ∃ γ, w = [chiralMomentum j, surfaceGhost γ 0, chiralLetter j] ∨
        w = [chiralMomentum j, chiralLetter j, surfaceGhost γ 0]) :
      withParameter x (surfaceWords Γ μ μ₀ μ₁ r s [w] ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈
        fewCouplings (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd
          (defectTypes (types a) (chiralTypes a₀ a₁) r) 1 P (fun l => l.isLeft = true) (wallKind IsMomentum) 0
            (1 + 0) := by
    refine words_few (List.cons_ne_nil _ _) (by simpa using h1) (sign_chiral j w h2) ?_ 1 hx he
    refine (List.sum_eq_zero fun n hn => ?_).le
    rw [List.mem_singleton.mp hn, List.countP_eq_zero]
    obtain ⟨γ, rfl | rfl⟩ := h2
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      rintro _ (rfl | rfl | rfl) h
      all_goals first | exact h | exact Bool.false_ne_true h
  rw [chiralTerms, ← smul_tmul', map_smul, sum_tmul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  rw [sub_tmul, map_sub, ← smul_tmul', map_smul]
  refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
  · rcases hs : (a₀.sum a₁).src j with γ | f
    · exact h _ ⟨List.cons_ne_nil _ _, (a₀.sum a₁).tgt j, rfl, hs.symm, hs, rfl⟩ j ⟨γ, .inl rfl⟩
    · rw [Sum.elim_inr, zero_tmul, map_zero]
      exact zero_mem _
  · rcases hs : (a₀.sum a₁).tgt j with γ | f
    · exact h _ ⟨List.cons_ne_nil _ _, (a₀.sum a₁).tgt j, rfl, rfl, hs.symm, hs.symm⟩ j ⟨γ, .inr rfl⟩
    · rw [Sum.elim_inr, zero_tmul, map_zero]
      exact zero_mem _

/-- **The uniform coupling of the chiral fields** to the gauge fields of the bulk, times an even parameter `x`. -/
def chiralCoupling [Fintype μ₀] [Fintype μ₁] (P : Parameters R) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    DefectSpace (types a) (chiralTypes a₀ a₁) (free Γ μ (1 + r) (0 + s)) (chiral μ₀ μ₁) P :=
  ⟨withParameter x (chiralTerms a₀ a₁ r s ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ)),
    fewCouplings_le (chiralTerms_few a a₀ a₁ hx he)⟩

end Letters

/-! ## The values -/

section Values

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The value of one word with the coefficient one, for any names of the entries. -/
theorem value_word {ι ν A I : Type} {odd : ι → Bool} {q : Types ι A} {τ : I → A} [Fintype I] {H T : ℕ}
    (G : PairingData ν H T) (e : Names q τ odd G.odd) (Q : Parameters R) (w : List (Jet ι H)) (x : R) :
    value G e Q (withParameter x (wordClass odd H (wordProduct _ [w]) ⊗ₜ[ℂ] (1 : MvPolynomial (Option A) ℂ))) =
      G.localClass (Strings.product (block e) w).trace ⊗ₜ[ℂ] x := by
  rw [withParameter_tmul, value_words, Coeff.value_tmul, map_one]
  simp

variable {I : Type} {τ : I → Γ ⊕ F}

variable (τ r s) in
/-- The free theory of the entries of all letters on the surface. -/
abbrev Surface : PairingData (Label ((Ghosts (Indices τ) ⊕ Components (Indices τ) a) ⊕
    (Ghosts (Indices τ) ⊕ Components (Indices τ) a)) ((Components (Indices τ) a₀ ⊕ Components (Indices τ) a₁) ⊕
      (Components (Indices τ) a₀ ⊕ Components (Indices τ) a₁)) r) 1 0 :=
  theory (Entries (Indices τ) a (1 + r) (0 + s)).odd (chiral (Components (Indices τ) a₀) (Components (Indices τ) a₁)) r

/-- The ghosts on the surface, with a derivative of the order `u` along it. -/
abbrev surfaceJet (u : Fin 1 → ℕ) (t : Ghosts (Indices τ)) : Alg (Surface a a₀ a₁ r s τ).odd 1 :=
  jet _ (.inl (.inl (.inl t), 0)) u

theorem block_surfaceGhost {γ : Γ} {c : Γ ⊕ F} (h : c = .inl γ) (u : Fin 1 → ℕ) :
    typed (τ := τ) c c (block (surfaceNames a a₀ a₁ r s τ) (surfaceGhost γ u)) =
      nodeMatrix (surfaceJet a a₀ a₁ u) c := by
  subst h
  exact funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_even (j : μ₀) : typed (τ := τ) (a₀.src j) (a₀.tgt j)
    (block (surfaceNames a a₀ a₁ r s τ) (chiralLetter (.inl j))) =
      arrowMatrix (fun t => jet (Surface a a₀ a₁ r s τ).odd (.inr (.inl (.inl t))) 0) j :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_odd (j : μ₁) : typed (τ := τ) (a₁.src j) (a₁.tgt j)
    (block (surfaceNames a a₀ a₁ r s τ) (chiralLetter (.inr j))) =
      arrowMatrix (fun t => jet (Surface a a₀ a₁ r s τ).odd (.inr (.inl (.inr t))) 0) j :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_evenMomentum (j : μ₀) : typed (τ := τ) (a₀.tgt j) (a₀.src j)
    (block (surfaceNames a a₀ a₁ r s τ) (chiralMomentum (.inl j))) =
      dualMatrix (fun t => jet (Surface a a₀ a₁ r s τ).odd (.inr (.inr (.inl t))) 0) j :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_oddMomentum (j : μ₁) : typed (τ := τ) (a₁.tgt j) (a₁.src j)
    (block (surfaceNames a a₀ a₁ r s τ) (chiralMomentum (.inr j))) =
      dualMatrix (fun t => jet (Surface a a₀ a₁ r s τ).odd (.inr (.inr (.inr t))) 0) j :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

variable [Fintype I]

/-- The matrices of the ghosts at a flavour node are zero. -/
theorem nodeMatrix_flavour {K : Γ ⊕ F → Type} {A : Type} [Zero A] (z : Ghosts K → A) {c : Γ ⊕ F} {f : F}
    (h : c = .inr f) : nodeMatrix z c = 0 := by
  subst h
  rfl

variable (τ) in
/-- The matrix of a chiral field. -/
abbrev chiralMatrix (j : μ₀ ⊕ μ₁) := typed (τ := τ) ((a₀.sum a₁).src j) ((a₀.sum a₁).tgt j)
  (block (surfaceNames a a₀ a₁ r s τ) (chiralLetter j))

variable (τ) in
/-- The matrix of the momenta of a chiral field. -/
abbrev momentumMatrix (j : μ₀ ⊕ μ₁) := typed (τ := τ) ((a₀.sum a₁).tgt j) ((a₀.sum a₁).src j)
  (block (surfaceNames a a₀ a₁ r s τ) (chiralMomentum j))

/-- The value of the term in which the ghosts act on the rows of a chiral field. -/
theorem value_chiralRows (Q : Parameters R) (x : R) (j : μ₀ ⊕ μ₁) (c : Γ ⊕ F) (hc : (a₀.sum a₁).src j = c) :
    value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q (withParameter x ((Sum.elim (fun γ =>
      surfaceWords Γ μ μ₀ μ₁ r s [[chiralMomentum j, surfaceGhost γ 0, chiralLetter j]]) (fun _ => 0) c)
        ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) = (Surface a a₀ a₁ r s τ).localClass (momentumMatrix a a₀ a₁ τ j *
          (nodeMatrix (surfaceJet a a₀ a₁ 0) ((a₀.sum a₁).src j) * chiralMatrix a a₀ a₁ τ j)).trace ⊗ₜ[ℂ] x := by
  rcases c with γ | f
  · rw [Sum.elim_inl, value_word, trace_three (τ := τ) _ _ _ _ (a := (a₀.sum a₁).tgt j) (b := (a₀.sum a₁).src j)
      (c := (a₀.sum a₁).src j) rfl rfl hc.symm, block_surfaceGhost a a₀ a₁ hc]
  · rw [Sum.elim_inr, zero_tmul, map_zero, map_zero, nodeMatrix_flavour _ hc, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, map_zero, zero_tmul]

/-- The value of the term in which the ghosts act on the columns of a chiral field. -/
theorem value_chiralColumns (Q : Parameters R) (x : R) (j : μ₀ ⊕ μ₁) (c : Γ ⊕ F) (hc : (a₀.sum a₁).tgt j = c) :
    value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q (withParameter x ((Sum.elim (fun γ =>
      surfaceWords Γ μ μ₀ μ₁ r s [[chiralMomentum j, chiralLetter j, surfaceGhost γ 0]]) (fun _ => 0) c)
        ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) = (Surface a a₀ a₁ r s τ).localClass (momentumMatrix a a₀ a₁ τ j *
          (chiralMatrix a a₀ a₁ τ j * nodeMatrix (surfaceJet a a₀ a₁ 0) ((a₀.sum a₁).tgt j))).trace ⊗ₜ[ℂ] x := by
  rcases c with γ | f
  · rw [Sum.elim_inl, value_word, trace_three (τ := τ) _ _ _ _ (a := (a₀.sum a₁).tgt j) (b := (a₀.sum a₁).src j)
      (c := (a₀.sum a₁).tgt j) rfl rfl rfl, block_surfaceGhost a a₀ a₁ hc]
  · rw [Sum.elim_inr, zero_tmul, map_zero, map_zero, nodeMatrix_flavour _ hc, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.trace_zero, map_zero, zero_tmul]

variable [Fintype Γ] [Fintype μ₀] [Fintype μ₁]

/-- **The value of the coupling of the chiral fields** is the density of the chiral fields with values in the two
representations of the gauge algebra. -/
theorem value_chiralTerms (Q : Parameters R) (x : R) :
    value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
      (withParameter x (chiralTerms a₀ a₁ r s ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) =
        (Surface a a₀ a₁ r s τ).localClass (Pairing.Examples.ChiralDefect.matterDensity (fieldBasis (Indices τ) a₀)
          (fieldBasis (Indices τ) a₁) (Entries (Indices τ) a (1 + r) (0 + s))
            (Pairing.Examples.ChiralSurface.gauge (Components (Indices τ) a) r) (gaugeBasis (Indices τ))) ⊗ₜ[ℂ] x := by
  rw [chiralTerms, ← smul_tmul', map_smul, map_smul, sum_tmul, map_sum, map_sum,
    Pairing.Examples.ChiralDefect.matterDensity, map_smul, ← smul_tmul']
  refine congrArg (_ • ·) ?_
  let z := surfaceJet a a₀ a₁ (r := r) (s := s) (τ := τ) 0
  let o := (Surface a a₀ a₁ r s τ).odd
  have h1 (t : Ghosts (Indices τ)) : Homogeneous o 1 (z t) := homogeneous_jet o (.inl (.inl (.inl t), 0)) 0
  have h2 (t : Components (Indices τ) a₀) : Homogeneous o 0 (jet o (.inr (.inl (.inl t))) (0 : Fin 1 → ℕ)) :=
    homogeneous_jet o _ 0
  have h3 (t : Components (Indices τ) a₁) : Homogeneous o 1 (jet o (.inr (.inl (.inr t))) (0 : Fin 1 → ℕ)) :=
    homogeneous_jet o _ 0
  have e₀ := sum_momenta z (fun t => jet o (.inr (.inr (.inl t))) (0 : Fin 1 → ℕ))
    (fun t => jet o (.inr (.inl (.inl t))) 0) (ε := 1) fun s t =>
      Pairing.Examples.GaugeTheory.even_central ⟨0, rfl⟩ (h2 t) (z s)
  have e₁ := sum_momenta z (fun t => jet o (.inr (.inr (.inr t))) (0 : Fin 1 → ℕ))
    (fun t => jet o (.inr (.inl (.inr t))) 0) (ε := -1) fun s t =>
      Pairing.Examples.GaugeTheory.anticommute (h1 s) (h3 t)
  let Φ (ε : ℂ) (c d : Γ ⊕ F) (M : Matrix (Indices τ d) (Indices τ c) (Alg o 1))
      (N : Matrix (Indices τ c) (Indices τ d) (Alg o 1)) : In o 1 ⊗[ℂ] R :=
    (Surface a a₀ a₁ r s τ).localClass (M * (nodeMatrix z c * N)).trace ⊗ₜ[ℂ] x -
      ε • (Surface a a₀ a₁ r s τ).localClass (M * (N * nodeMatrix z d)).trace ⊗ₜ[ℂ] x
  refine Eq.trans ?_ (congrArg (fun y => (Surface a a₀ a₁ r s τ).localClass y ⊗ₜ[ℂ] x) (congrArg₂ (· + ·) e₀ e₁)).symm
  rw [map_add, map_sum, map_sum, add_tmul, sum_tmul, sum_tmul, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [sub_tmul, map_sub, map_sub, ← smul_tmul', map_smul, map_smul, value_chiralRows a a₀ a₁ Q x (.inl j) _ rfl,
      value_chiralColumns a a₀ a₁ Q x (.inl j) _ rfl, map_sub, map_smul, sub_tmul, ← smul_tmul']
    have m1 := block_evenMomentum a a₀ a₁ (τ := τ) (r := r) (s := s) j
    have m2 := block_even a a₀ a₁ (τ := τ) (r := r) (s := s) j
    exact congrArg₂ (Φ 1 (a₀.src j) (a₀.tgt j)) m1 m2
  · rw [sub_tmul, map_sub, map_sub, ← smul_tmul', map_smul, map_smul, value_chiralRows a a₀ a₁ Q x (.inr j) _ rfl,
      value_chiralColumns a a₀ a₁ Q x (.inr j) _ rfl, map_sub, map_smul, sub_tmul, ← smul_tmul']
    have m1 := block_oddMomentum a a₀ a₁ (τ := τ) (r := r) (s := s) j
    have m2 := block_odd a a₀ a₁ (τ := τ) (r := r) (s := s) j
    exact congrArg₂ (Φ (-1) (a₁.src j) (a₁.tgt j)) m1 m2

end Values

/-! ## The anomaly -/

section Anomaly

variable (Γ F μ μ₀ μ₁ r s) in
/-- The interaction `[∂c c]` on the surface for the ghosts of a node. It is zero for a flavour node. -/
def surfaceSingle (c : Γ ⊕ F) : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 :=
  Sum.elim (fun γ => surfaceWords Γ μ μ₀ μ₁ r s [[surfaceGhost γ (Pi.single 0 1), surfaceGhost γ 0]]) (fun _ => 0) c

variable (Γ F μ μ₀ μ₁ r s) in
/-- The interaction `[∂c] [c]` on the surface for the ghosts of two nodes. It is zero if one of them is a flavour node.
-/
def surfaceDouble (c d : Γ ⊕ F) : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 :=
  Sum.elim (fun γ => Sum.elim (fun γ' => surfaceWords Γ μ μ₀ μ₁ r s
    [[surfaceGhost γ (Pi.single 0 1)], [surfaceGhost γ' 0]]) (fun _ => 0) d) (fun _ => 0) c

variable (Γ F μ μ₀ μ₁ r s) in
/-- **The interaction of an arrow** from `c` to `d`,
`[∂c_d c_d] ⊗ ν_c + [∂c_c c_c] ⊗ ν_d - [∂c_c] [c_d] - [∂c_d] [c_c]`. -/
def arrowLevel (c d : Γ ⊕ F) : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 ⊗[ℂ]
    MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  surfaceSingle Γ F μ μ₀ μ₁ r s d ⊗ₜ[ℂ] MvPolynomial.X (some c) +
    surfaceSingle Γ F μ μ₀ μ₁ r s c ⊗ₜ[ℂ] MvPolynomial.X (some d) -
      surfaceDouble Γ F μ μ₀ μ₁ r s c d ⊗ₜ[ℂ] 1 - surfaceDouble Γ F μ μ₀ μ₁ r s d c ⊗ₜ[ℂ] 1

variable (μ r s) in
/-- **The anomaly of the chiral fields in words**: minus one half of the interactions of the arrows of the even fields,
plus one half of those of the odd fields. -/
def surfaceAnomaly [Fintype μ₀] [Fintype μ₁] : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1
    ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  (2 : ℂ)⁻¹ • (∑ j, arrowLevel Γ F μ μ₀ μ₁ r s (a₁.src j) (a₁.tgt j) -
    ∑ j, arrowLevel Γ F μ μ₀ μ₁ r s (a₀.src j) (a₀.tgt j))

variable {R : Type} [Ring R] [Algebra ℂ R] (Q : Parameters R) {I : Type} [Fintype I] {τ : I → Γ ⊕ F}

/-- The value of the variable `ν_c` is `ħ N_c`. -/
theorem coefficient_empty {A : Type} (N : A → ℕ) (c : A) (y : R) :
    Coeff.value Q N ((MvPolynomial.X (some c) : MvPolynomial (Option A) ℂ) ⊗ₜ[ℂ] y) = (N c : ℂ) • (Q.hbar * y) := by
  have h1 : (MvPolynomial.X (some c) ⊗ₜ[ℂ] y : Coeff A R) = Coeff.empty c * (1 ⊗ₜ[ℂ] y) := by
    rw [Coeff.empty, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h1, map_mul, Coeff.value_empty, Coeff.value_tmul, map_one, Algebra.smul_def, map_natCast, mul_assoc]
  change _ * (_ * (1 * y)) = _
  rw [one_mul]

variable (τ r s) in
/-- The matrix of the ghosts at a node on the surface, with a derivative of the order `u` along it. -/
abbrev surfaceMatrix (u : Fin 1 → ℕ) (c : Γ ⊕ F) :
    Matrix (Indices τ c) (Indices τ c) (Alg (Surface a a₀ a₁ r s τ).odd 1) := nodeMatrix (surfaceJet a a₀ a₁ u) c

/-- The value of `[∂c c]` with a variable `ν`. -/
theorem value_surfaceSingle (y : R) (c d : Γ ⊕ F) : value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
    (withParameter y (surfaceSingle Γ F μ μ₀ μ₁ r s d ⊗ₜ[ℂ] (MvPolynomial.X (some c) :
      MvPolynomial (Option (Γ ⊕ F)) ℂ))) = (Fintype.card (Indices τ c) : ℂ) • (Surface a a₀ a₁ r s τ).localClass
        (surfaceMatrix a a₀ a₁ r s τ (Pi.single 0 1) d * surfaceMatrix a a₀ a₁ r s τ 0 d).trace ⊗ₜ[ℂ] (Q.hbar * y) := by
  have h1 : sizes τ c = Fintype.card (Indices τ c) := Nat.card_eq_fintype_card
  rcases d with γ | f
  · rw [surfaceSingle, Sum.elim_inl, withParameter_tmul, value_words, coefficient_empty, h1, List.length_singleton,
      Nat.sub_self, pow_zero, one_mul, tmul_smul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [trace_two (τ := τ) _ _ _ (a := .inl γ) (b := .inl γ) rfl rfl, block_surfaceGhost a a₀ a₁ rfl,
      block_surfaceGhost a a₀ a₁ rfl]
  · rw [surfaceSingle, Sum.elim_inr, zero_tmul, map_zero, map_zero, show surfaceMatrix a a₀ a₁ r s τ _ (.inr f) = 0
      from rfl, Matrix.zero_mul, Matrix.trace_zero, map_zero, zero_tmul, smul_zero]

/-- The value of `[∂c] [c]`. -/
theorem value_surfaceDouble (y : R) (c d : Γ ⊕ F) : value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
    (withParameter y (surfaceDouble Γ F μ μ₀ μ₁ r s c d ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) =
      (Surface a a₀ a₁ r s τ).localClass ((surfaceMatrix a a₀ a₁ r s τ (Pi.single 0 1) c).trace *
        (surfaceMatrix a a₀ a₁ r s τ 0 d).trace) ⊗ₜ[ℂ] (Q.hbar * y) := by
  rcases c with γ | f
  · rcases d with γ' | f
    · rw [surfaceDouble, Sum.elim_inl, Sum.elim_inl, withParameter_tmul, value_words, Coeff.value_tmul, map_one]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons,
        List.length_nil]
      rw [trace_one (τ := τ) _ _ (a := .inl γ) rfl, trace_one (τ := τ) _ _ (a := .inl γ') rfl,
        block_surfaceGhost a a₀ a₁ rfl, block_surfaceGhost a a₀ a₁ rfl]
      norm_num
    · rw [surfaceDouble, Sum.elim_inl, Sum.elim_inr, zero_tmul, map_zero, map_zero, show surfaceMatrix a a₀ a₁ r s τ _
        (.inr f) = 0 from rfl, Matrix.trace_zero, mul_zero, map_zero, zero_tmul]
  · rw [surfaceDouble, Sum.elim_inr, zero_tmul, map_zero, map_zero, show surfaceMatrix a a₀ a₁ r s τ _ (.inr f) = 0
      from rfl, Matrix.trace_zero, zero_mul, map_zero, zero_tmul]

variable [Fintype Γ]

/-- **The value of the interaction of an arrow** is the sum over the labels of two ghosts of its trace form. -/
theorem value_arrowLevel (y : R) (c d : Γ ⊕ F) : value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
    (withParameter y (arrowLevel Γ F μ μ₀ μ₁ r s c d)) = (Surface a a₀ a₁ r s τ).localClass
      (∑ p, ∑ q, pairForm c d (gaugeBasis (Indices τ) p) (gaugeBasis (Indices τ) q) •
        (surfaceJet a a₀ a₁ (Pi.single 0 1) p * surfaceJet a a₀ a₁ 0 q)) ⊗ₜ[ℂ] (Q.hbar * y) := by
  rw [sum_pairForm, arrowLevel]
  simp only [map_sub, map_add, map_smul, sub_tmul, add_tmul, ← smul_tmul']
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (value_surfaceSingle a a₀ a₁ Q y c d)
    (value_surfaceSingle a a₀ a₁ Q y d c)) (value_surfaceDouble a a₀ a₁ Q y c d)) (value_surfaceDouble a a₀ a₁ Q y d c)

/-- The sum over the labels of two ghosts `[∂c^p c^q]` on the surface with the coefficients `f p q`. -/
def levelSum (f : Ghosts (Indices τ) → Ghosts (Indices τ) → ℂ) : In (Surface a a₀ a₁ r s τ).odd 1 :=
  ∑ p, ∑ q, f p q • (Surface a a₀ a₁ r s τ).localClass (surfaceJet a a₀ a₁ (Pi.single 0 1) p * surfaceJet a a₀ a₁ 0 q)

theorem levelSum_sub (f g : Ghosts (Indices τ) → Ghosts (Indices τ) → ℂ) :
    levelSum a a₀ a₁ (r := r) (s := s) (fun p q => f p q - g p q) = levelSum a a₀ a₁ f - levelSum a a₀ a₁ g := by
  simp only [levelSum, sub_smul, Finset.sum_sub_distrib]

theorem levelSum_sum {μ' : Type} [Fintype μ'] (f : μ' → Ghosts (Indices τ) → Ghosts (Indices τ) → ℂ) :
    levelSum a a₀ a₁ (r := r) (s := s) (fun p q => ∑ j, f j p q) = ∑ j, levelSum a a₀ a₁ (f j) := by
  simp only [levelSum, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm

/-- The values of the interactions of the arrows of a quiver give the trace form of its fields. -/
theorem sum_arrowLevel {μ' : Type} [Fintype μ'] (a' : Types μ' (Γ ⊕ F)) (y : R) :
    ∑ j, value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
      (withParameter y (arrowLevel Γ F μ μ₀ μ₁ r s (a'.src j) (a'.tgt j))) = levelSum a a₀ a₁ (fun p q =>
        LieModule.traceForm ℂ (Gauge (Indices τ)) (Fields (Indices τ) a') (gaugeBasis (Indices τ) p)
          (gaugeBasis (Indices τ) q)) ⊗ₜ[ℂ] (Q.hbar * y) := by
  simp only [traceForm_eq]
  rw [levelSum_sum, sum_tmul]
  refine Finset.sum_congr rfl fun j _ => (value_arrowLevel a a₀ a₁ Q y (a'.src j) (a'.tgt j)).trans ?_
  simp only [levelSum, map_sum, map_smul]

variable [Fintype μ₀] [Fintype μ₁]

/-- **The value of the anomaly in words** is the anomaly at one loop of the chiral fields in the two representations:
the sum over the labels of two ghosts of the difference of the trace forms, times `-½`. -/
theorem value_surfaceAnomaly (y : R) : value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q
    (withParameter y (surfaceAnomaly μ a₀ a₁ r s)) = -((2 : ℂ)⁻¹ • levelSum a a₀ a₁ (fun p q =>
      superForm (Pairing.Examples.ChiralDefect.parity (Components (Indices τ) a₀) (Components (Indices τ) a₁))
        (Pairing.Examples.ChiralDefect.action (fieldBasis (Indices τ) a₀) (fieldBasis (Indices τ) a₁))
          (gaugeBasis (Indices τ) p) (gaugeBasis (Indices τ) q)) ⊗ₜ[ℂ] (Q.hbar * y)) := by
  rw [Pairing.Examples.ChiralDefect.superForm_action]
  simp only [LinearMap.sub_apply]
  rw [levelSum_sub, surfaceAnomaly, map_smul, map_smul, map_sub, map_sub, map_sum, map_sum, map_sum, map_sum,
    sum_arrowLevel, sum_arrowLevel, sub_tmul]
  module

end Anomaly

end HTProof.Uniform.Quiver
end
