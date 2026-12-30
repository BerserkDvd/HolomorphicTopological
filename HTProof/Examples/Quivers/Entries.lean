module

public import HTProof.Examples.Quivers.Loops
public import HTProof.Examples.UniformCotangent

/-!
# The entries of the matrices of a quiver gauge theory

Layer D, for the examples of section 8 of `SPEC.md`. The notation is that of `Traces.lean`. The fields are the ghosts
`c_γ`, which are odd, the matter fields `X_i`, which are even, and their momenta `b_γ` and `b_i`. All of them are
matrices, and the momenta have the opposite types of rows and columns.

* `density_eq`: the density of the gauge theory of the matrices is
  `∑_γ tr(b_γ c_γ c_γ) + ∑_i (tr(b_i c_(s i) X_i) - tr(b_i X_i c_(t i))) + W`, where `c_f = 0` for a flavour node `f`.
* `free Γ μ H`, `types a`: the free theory of the fields before the sizes are chosen, and the types of their rows and
  columns.
* `names`: for a finite set of indices the entries are the fields of the gauge theory of the matrices. The matrices of
  the letters are `block_ghost`, `block_field`, `block_ghostMomentum` and `block_fieldMomentum`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator
open Pairing.Examples.GaugeTheory (parity ghost matter antighost antimatter density anticommute even_central ghost_odd
  matter_even)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

/-! ## The density in terms of traces -/

section Density

variable {Γ F μ : Type} {K : Γ ⊕ F → Type} [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] {a : Types μ (Γ ⊕ F)}
  [Fintype Γ] [Fintype μ] {H T : ℕ}

omit [Fintype Γ] in
/-- The entries of the matrix units of the matter fields. -/
theorem fieldBasis_apply (t : Components K a) (i : μ) (p : K (a.src i)) (q : K (a.tgt i)) :
    fieldBasis K a t i p q = if t = ⟨i, p, q⟩ then 1 else 0 := by
  rw [← units_repr (fieldBasis K a t i) (p, q), ← Module.Basis.repr_self_apply (fieldBasis K a) t ⟨i, p, q⟩,
    Pi.basis_repr]

/-- The matrix of an arrow with the given entries, for example a matter field. -/
def arrowMatrix {A : Type} (Y : Components K a → A) (i : μ) : Matrix (K (a.src i)) (K (a.tgt i)) A :=
  .of fun p q => Y ⟨i, p, q⟩

/-- The matrix of an arrow in the other direction, for example of the momenta of a matter field. The entry `(q, p)`
belongs to the entry `(p, q)` of the field. -/
def dualMatrix {A : Type} (Y : Components K a → A) (i : μ) : Matrix (K (a.tgt i)) (K (a.src i)) A :=
  .of fun q p => Y ⟨i, p, q⟩

/-- The matrix of a matter field. -/
abbrev fieldMatrix (i : μ) : Matrix (K (a.src i)) (K (a.tgt i)) (Alg (Entries K a H T).odd H) := arrowMatrix matter i

/-- The matrix of the momenta of a matter field. The entry `(q, p)` is the momentum of `X_i^(p, q)`. -/
abbrev fieldMomentum (i : μ) : Matrix (K (a.tgt i)) (K (a.src i)) (Alg (Entries K a H T).odd H) :=
  dualMatrix antimatter i

/-- The matrix of the momenta of the ghosts at a gauge node. The entry `(q, p)` is the momentum of `c^(p, q)`. -/
def ghostMomentum (γ : Γ) : Matrix (K (.inl γ)) (K (.inl γ)) (Alg (Entries K a H T).odd H) :=
  .of fun q p => antighost ⟨γ, p, q⟩

section Sums

variable {A : Type} [Ring A] [Algebra ℂ A] (z : Ghosts K → A)

omit [Fintype μ] in
/-- The sum over the ghosts with an entry of the matrix units. -/
theorem sum_ghost (c : Γ ⊕ F) (p r : K c) (y : A) :
    ∑ s, node (gaugeBasis K s) c p r • (z s * y) = nodeMatrix z c p r * y := by
  have h := congrArg (fun M : Matrix (K c) (K c) A => M p r * y) (sum_units z c)
  simp only [Matrix.sum_apply, Matrix.map_apply, Finset.sum_mul, smul_mul_assoc] at h
  exact h

/-- The action of the matrix units on the matrix units of the matter fields. -/
theorem repr_action (s : Ghosts K) (t : Components K a) (i : μ) (p : K (a.src i)) (q : K (a.tgt i)) :
    (fieldBasis K a).repr ⁅gaugeBasis K s, fieldBasis K a t⁆ ⟨i, p, q⟩ =
      ∑ r, node (gaugeBasis K s) (a.src i) p r * (if t = ⟨i, r, q⟩ then 1 else 0) -
        ∑ r, (if t = ⟨i, p, r⟩ then 1 else 0) * node (gaugeBasis K s) (a.tgt i) r q := by
  rw [Pi.basis_repr, units_repr]
  change (node (gaugeBasis K s) (a.src i) * fieldBasis K a t i -
    fieldBasis K a t i * node (gaugeBasis K s) (a.tgt i)) p q = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [fieldBasis_apply]

/-- **The variation of the matter fields** in terms of matrices, `c_s Y - ε Y c_t`. Here `ε = 1` for even fields and
`ε = -1` for odd fields. -/
theorem sum_field (Y : Components K a → A) {ε : ℂ} (h : ∀ s t, z s * Y t = ε • (Y t * z s)) (t : Components K a) :
    ∑ s, ∑ t', (fieldBasis K a).repr ⁅gaugeBasis K s, fieldBasis K a t'⁆ t • (z s * Y t') =
      (nodeMatrix z (a.src t.1) * arrowMatrix Y t.1 - ε • (arrowMatrix Y t.1 * nodeMatrix z (a.tgt t.1)))
        t.2.1 t.2.2 := by
  obtain ⟨i, p, q⟩ := t
  have h2 (s : Ghosts K) : ∑ t', (fieldBasis K a).repr ⁅gaugeBasis K s, fieldBasis K a t'⁆ ⟨i, p, q⟩ • (z s * Y t') =
      ∑ r, node (gaugeBasis K s) (a.src i) p r • (z s * Y ⟨i, r, q⟩) -
        ∑ r, node (gaugeBasis K s) (a.tgt i) r q • (z s * Y ⟨i, p, r⟩) := by
    simp only [repr_action, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, ite_smul, zero_smul]
    rw [Finset.sum_comm, Finset.sum_comm (t := Finset.univ (α := K (a.tgt i)))]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 {c : Γ ⊕ F} (r q : K c) (y : A) (hy : ∀ s, z s * y = ε • (y * z s)) :
      nodeMatrix z c r q * y = ε • (y * nodeMatrix z c r q) := by
    rcases c with γ | f
    · exact hy _
    · exact (zero_mul y).trans ((congrArg (ε • ·) (mul_zero y)).trans (smul_zero ε)).symm
  simp only [h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (t := Finset.univ (α := K (a.tgt i))), Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun r _ => sum_ghost _ _ _ _ _) (Finset.sum_congr rfl fun r _ => ?_)
  rw [sum_ghost]
  exact h3 r q _ fun s => h s _

/-- The sum over the momenta `B` of the matter fields `Y` of `B [z, Y]` in terms of traces of matrices. -/
theorem sum_momenta (B Y : Components K a → A) {ε : ℂ} (h : ∀ s t, z s * Y t = ε • (Y t * z s)) :
    ∑ t, B t * Pairing.Examples.GaugeTheory.bracket (gaugeBasis K) (fieldBasis K a) z Y t =
      ∑ i, ((dualMatrix B i * (nodeMatrix z (a.src i) * arrowMatrix Y i)).trace -
        ε • (dualMatrix B i * (arrowMatrix Y i * nodeMatrix z (a.tgt i))).trace) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.trace_smul, ← Matrix.trace_sub, ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.trace,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg (B (⟨i, p, q⟩ : Components K a) * ·) (sum_field z Y h ⟨i, p, q⟩)

end Sums

omit [Fintype μ] in
/-- **The variation of the ghosts** in terms of matrices, `c²`. -/
theorem sum_square (t : Ghosts K) : (2 : ℂ)⁻¹ • ∑ s, ∑ s', (gaugeBasis K).repr ⁅gaugeBasis K s, gaugeBasis K s'⁆ t •
    (ghost s * ghost s' : Alg (Entries K a H T).odd H) =
      (ghostMatrix a 0 (.inl t.1) * ghostMatrix a 0 (.inl t.1) : Matrix _ _ (Alg (Entries K a H T).odd H))
        t.2.1 t.2.2 := by
  obtain ⟨γ, p, q⟩ := t
  have h1 (s s' : Ghosts K) : (gaugeBasis K).repr ⁅gaugeBasis K s, gaugeBasis K s'⁆ ⟨γ, p, q⟩ =
      ∑ r, node (gaugeBasis K s) (.inl γ) p r * (if s' = ⟨γ, r, q⟩ then 1 else 0) -
        ∑ r, (if s' = ⟨γ, p, r⟩ then 1 else 0) * node (gaugeBasis K s) (.inl γ) r q := by
    rw [Pi.basis_repr, units_repr]
    change (gaugeBasis K s γ * gaugeBasis K s' γ - gaugeBasis K s' γ * gaugeBasis K s γ) p q = _
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [gaugeBasis_apply, node]
  have h2 (s : Ghosts K) : ∑ s', (gaugeBasis K).repr ⁅gaugeBasis K s, gaugeBasis K s'⁆ ⟨γ, p, q⟩ •
      (ghost s * ghost s' : Alg (Entries K a H T).odd H) =
        ∑ r, node (gaugeBasis K s) (.inl γ) p r • (ghost s * ghost ⟨γ, r, q⟩) -
          ∑ r, node (gaugeBasis K s) (.inl γ) r q • (ghost s * ghost ⟨γ, p, r⟩) := by
    simp only [h1, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, ite_smul, zero_smul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun s' r => if s' = (⟨γ, p, r⟩ : Ghosts K) then _ else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let z : Ghosts K → Alg (Entries K a H T).odd H := ghost
  have h3 (r : K (.inl γ)) : nodeMatrix z (.inl γ) r q * ghost ⟨γ, p, r⟩ =
      -(nodeMatrix z (.inl γ) p r * nodeMatrix z (.inl γ) r q) := by
    rw [← neg_one_smul ℂ]
    exact anticommute (ghost_odd (⟨γ, r, q⟩ : Ghosts K)) (ghost_odd (⟨γ, p, r⟩ : Ghosts K))
  simp only [h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s r => node (gaugeBasis K s) (.inl γ) r q • _), Matrix.mul_apply]
  have h4 (p' r : K (.inl γ)) (y : Alg (Entries K a H T).odd H) :
      ∑ s, node (gaugeBasis K s) (.inl γ) p' r • (ghost s * y) = nodeMatrix z (.inl γ) p' r * y := sum_ghost z _ _ _ _
  simp only [h4, h3, Finset.sum_neg_distrib, sub_neg_eq_add]
  exact (congrArg ((2 : ℂ)⁻¹ • ·) (two_smul ℂ _).symm).trans
    ((smul_smul _ _ _).trans (by rw [inv_mul_cancel₀ two_ne_zero, one_smul]; rfl))

/-- **The density of a quiver gauge theory** in terms of traces of matrices. -/
theorem density_eq (W : Alg (Entries K a H T).odd H) : density (H := H) (T := T) (gaugeBasis K) (fieldBasis K a) W =
    ∑ γ : Γ, (ghostMomentum (K := K) (a := a) (H := H) γ *
        (ghostMatrix (K := K) a 0 (.inl γ) * ghostMatrix (K := K) a 0 (.inl γ))).trace +
      ∑ i, ((fieldMomentum (K := K) i * (ghostMatrix (K := K) a 0 (a.src i) * fieldMatrix i)).trace -
        (fieldMomentum (K := K) i * (fieldMatrix i * ghostMatrix (K := K) a 0 (a.tgt i))).trace) + W := by
  rw [density]
  refine congrArg (· + W) (congrArg₂ (· + ·) ?_ ?_)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.trace, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (antighost (⟨γ, p, q⟩ : Ghosts K) * ·) (sum_square ⟨γ, p, q⟩)
  · refine (sum_momenta ghost antimatter matter (ε := 1)
      fun s t => even_central ⟨0, rfl⟩ (matter_even t) (ghost s)).trans ?_
    simp only [one_smul]
    rfl

end Density

/-! ## The names of the entries -/

section Names

variable {Γ F μ I : Type} (a : Types μ (Γ ⊕ F)) (H T : ℕ) (τ : I → Γ ⊕ F)

/-- The types of the ghosts and of the matter fields. -/
def fieldTypes : Types (Γ ⊕ μ) (Γ ⊕ F) := ⟨Sum.elim .inl a.src, Sum.elim .inl a.tgt⟩

/-- **The types of all fields** of a quiver gauge theory. -/
abbrev types : Types ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) (Γ ⊕ F) := cotangentTypes (fieldTypes a)

variable (Γ μ) in
/-- **The free theory** of the ghosts `c_γ`, which are odd, the matter fields `X_i`, which are even, and their
momenta. -/
abbrev free : PairingData ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H T := cotangent H T (parity Γ μ)

theorem free_compatible : (free Γ μ H T).fields.Compatible := cotangent_compatible _ _ _

theorem types_opposite : Opposite (types a) (free Γ μ H T) := cotangentTypes_opposite _ _ _ _

/-- The label of an entry of a ghost or of a matter field. -/
def entryName : Entry (fieldTypes a) τ → Ghosts (Indices τ) ⊕ Components (Indices τ) a
  | ⟨(.inl γ, p, p'), h⟩ => .inl ⟨γ, ⟨p, h.1⟩, ⟨p', h.2⟩⟩
  | ⟨(.inr i, p, p'), h⟩ => .inr ⟨i, ⟨p, h.1⟩, ⟨p', h.2⟩⟩

theorem entryName_injective : Function.Injective (entryName a τ) := by
  rintro ⟨⟨γ | i, p, p'⟩, h⟩ ⟨⟨γ' | i', r, r'⟩, h'⟩ hxy <;>
    simp only [entryName, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hxy
  · obtain rfl : γ = γ' := congrArg Sigma.fst hxy
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    obtain rfl : p = r := congrArg (fun x => x.1.1) h1
    obtain rfl : p' = r' := congrArg (fun x => x.2.1) h1
    rfl
  · obtain rfl : i = i' := congrArg Sigma.fst hxy
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    obtain rfl : p = r := congrArg (fun x => x.1.1) h1
    obtain rfl : p' = r' := congrArg (fun x => x.2.1) h1
    rfl

/-- **The names of the entries** of all fields. -/
def names : Names (types a) τ (free Γ μ H T).odd (Entries (Indices τ) a H T).odd :=
  cotangentNames (entryName_injective a τ) (by rintro ⟨⟨γ | i, p, p'⟩, h⟩ <;> rfl)

theorem names_respects : (names a H T τ).Respects := cotangentNames_respects _ _

variable {H T}

/-- The letter `∂^u c_γ`. -/
abbrev ghostLetter (γ : Γ) (u : Fin H → ℕ) : Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H := (.inl (.inl γ), u)

/-- The letter `X_i`. -/
abbrev fieldLetter (i : μ) : Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H := (.inl (.inr i), 0)

/-- The letter `b_γ`, the momentum of a ghost. -/
abbrev ghostMomentumLetter (γ : Γ) : Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H := (.inr (.inl γ), 0)

/-- The letter `b_i`, the momentum of a matter field. -/
abbrev fieldMomentumLetter (i : μ) : Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H := (.inr (.inr i), 0)

variable {a τ}

theorem block_ghost {γ : Γ} {c : Γ ⊕ F} (h : c = .inl γ) (u : Fin H → ℕ) :
    typed (τ := τ) c c (block (names a H T τ) (ghostLetter γ u)) = ghostMatrix a u c := by
  subst h
  exact funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_field (i : μ) :
    typed (τ := τ) (a.src i) (a.tgt i) (block (names a H T τ) (fieldLetter i)) = fieldMatrix i :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_fieldMomentum (i : μ) :
    typed (τ := τ) (a.tgt i) (a.src i) (block (names a H T τ) (fieldMomentumLetter i)) = fieldMomentum i :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_ghostMomentum (γ : Γ) :
    typed (τ := τ) (.inl γ) (.inl γ) (block (names a H T τ) (ghostMomentumLetter γ)) = ghostMomentum γ :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

/-- The trace of a word in the ghosts of one gauge node. -/
theorem trace_ghosts [Fintype I] (γ : Γ) {l : List (Fin H → ℕ)} (h : l ≠ []) :
    (Strings.product (block (names a H T τ)) (l.map (ghostLetter γ))).trace =
      (l.map fun u => ghostMatrix (K := Indices τ) a u (.inl γ)).prod.trace := by
  rw [trace_list (a := .inl γ) _ (by simpa using h) (by simp [cotangentTypes, fieldTypes]), List.map_map,
    ← List.map_congr_left fun u _ => block_ghost (a := a) (τ := τ) rfl u]
  rfl

end Names

end HTProof.Uniform.Quiver
end
