module

public import HTProof.Examples.Quivers.Anomaly

/-!
# Which quivers define theories for all sizes

Layer D, examples for M2 of `SPEC.md`, section 8. By `quiver_iff` a quiver defines a theory on `ℂ^H` for all sizes at
once if and only if its arrows are balanced. The condition depends only on the parity of `H`.

* `balanced_odd`: for even `H` there must be as many arrows from each gauge node to each node as in the other direction.
  So all quivers in which each arrow has a partner in the other direction are allowed (`balanced_of_reverse`).
* `balanced_even`: for odd `H` each gauge node must have exactly one loop and no other arrows.

For `H = 2` examples are the holomorphic twists of supersymmetric quantum chromodynamics with any numbers of colours and
flavours (`chromodynamics_solution`), of the gauge theory with `N = 4` supersymmetry (`threeLoops_solution`), and of the
theory of the conifold (`conifold_solution`). The fields and superpotentials of these twisted theories are described by
Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, sections 4.1 and 4.2. The gauge algebra of each node is
`𝔤𝔩_N`, so these are the theories with the gauge groups `U(N)`. With quarks and without antiquarks the coupling does not
define a theory (`quarks_balanced_odd`). Corrections of the coupling of order `ħ` are not considered.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator TensorProduct
open scoped Classical

/-! ## The condition on the arrows -/

section Arrows

variable {Γ F μ : Type} {a : Types μ (Γ ⊕ F)} {m : ℕ}

/-- **Odd powers.** The arrows are balanced if and only if there are as many arrows from each gauge node `γ` to each
node `c` as from `c` to `γ`. -/
theorem balanced_odd (hm : Odd m) :
    Balanced a m ↔ ∀ (γ : Γ) (c : Γ ⊕ F), arrows a (.inl γ) c = arrows a c (.inl γ) := by
  refine forall_congr' fun γ => forall_congr' fun c => ?_
  rw [balance, hm.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero, excess, excess]
  by_cases h : c = .inl γ
  · subst h
    simp
  · rw [ite_eq_right fun h' => h h'.1.symm, ite_eq_right fun h' => h h'.1, sub_zero, sub_zero, Nat.cast_inj]

/-- **Even powers.** The arrows are balanced if and only if each gauge node has exactly one loop and no other arrow. -/
theorem balanced_even (hm : Even m) : Balanced a m ↔ ∀ (γ : Γ) (c : Γ ⊕ F),
    arrows a (.inl γ) c = (if c = .inl γ then 1 else 0) ∧ arrows a c (.inl γ) = (if c = .inl γ then 1 else 0) := by
  refine forall_congr' fun γ => forall_congr' fun c => ?_
  rw [balance, hm.neg_one_pow, one_mul, excess, excess]
  by_cases h : c = .inl γ
  · subst h
    simp only [Sum.isLeft_inl, and_self, ite_true]
    omega
  · rw [ite_eq_right fun h' => h h'.1.symm, ite_eq_right fun h' => h h'.1, ite_eq_right h]
    omega

/-- If a bijection of the arrows exchanges the two nodes of each arrow, the arrows are balanced for odd powers. -/
theorem balanced_of_reverse (hm : Odd m) (e : μ ≃ μ) (h : ∀ i, a.src (e i) = a.tgt i)
    (h' : ∀ i, a.tgt (e i) = a.src i) : Balanced a m :=
  (balanced_odd hm).mpr fun γ c => Nat.card_congr (e.subtypeEquiv fun i => by rw [h, h', and_comm])

end Arrows

/-! ## Superpotentials -/

section Potentials

variable {Γ F μ : Type} (a : Types μ (Γ ⊕ F)) {H : ℕ}

/-- A closed path of arrows as a superpotential. -/
def path (w : List μ) : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  wordsClass Γ μ 0 [w.map fieldLetter] ⊗ₜ[ℂ] 1

theorem path_mem (hH : Even H) {w : List μ} (hw : a.IsClosed w) : path w ∈ potentials a H 0 :=
  Submodule.subset_span ⟨hH, [w], 1, List.cons_ne_nil _ _, by simpa using hw, rfl⟩

end Potentials

/-! ## Examples -/

section Examples

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **The quiver with one gauge node**, a loop for each `m ∈ μ'`, and an arrow from the gauge node to the flavour node
for each `j ∈ φ`. The loops are matter fields in the adjoint representation, the other arrows are quarks. -/
def adjointsAndQuarks (μ' φ : Type) : Types (μ' ⊕ φ) (Unit ⊕ Unit) :=
  ⟨fun _ => .inl (), Sum.elim (fun _ => .inl ()) fun _ => .inr ()⟩

theorem arrows_quarks (μ' φ : Type) [Fintype μ'] [Fintype φ] :
    arrows (adjointsAndQuarks μ' φ) (.inl ()) (.inl ()) = Fintype.card μ' ∧
      arrows (adjointsAndQuarks μ' φ) (.inl ()) (.inr ()) = Fintype.card φ ∧
        arrows (adjointsAndQuarks μ' φ) (.inr ()) (.inl ()) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective (fun m : μ' => ⟨.inl m, rfl, rfl⟩) ⟨fun m m' h => ?_, ?_⟩)).symm
    · exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨m | j, h⟩
      · exact ⟨m, rfl⟩
      · exact absurd h.2 Sum.inr_ne_inl
  · rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective (fun j : φ => ⟨.inr j, rfl, rfl⟩) ⟨fun j j' h => ?_, ?_⟩)).symm
    · exact Sum.inr_injective (congrArg Subtype.val h)
    · rintro ⟨m | j, h⟩
      · exact absurd h.2 Sum.inl_ne_inr
      · exact ⟨j, rfl⟩
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun i => Sum.inl_ne_inr i.2.1⟩)

/-- For odd `H` there must be exactly one matter field in the adjoint representation and no quarks. -/
theorem quarks_balanced_even {m : ℕ} (hm : Even m) (μ' φ : Type) [Fintype μ'] [Fintype φ] :
    Balanced (adjointsAndQuarks μ' φ) m ↔ Fintype.card μ' = 1 ∧ Fintype.card φ = 0 := by
  obtain ⟨h1, h2, h3⟩ := arrows_quarks μ' φ
  rw [balanced_even hm]
  constructor
  · intro h
    have h4 := (h () (.inl ())).1
    have h5 := (h () (.inr ())).1
    rw [h1, ite_eq_left rfl] at h4
    rw [h2, ite_eq_right Sum.inr_ne_inl] at h5
    exact ⟨h4, h5⟩
  · rintro ⟨h4, h5⟩ ⟨⟩ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · rw [ite_eq_left rfl]
      exact ⟨h1.trans h4, h1.trans h4⟩
    · rw [ite_eq_right Sum.inr_ne_inl]
      exact ⟨h2.trans h5, h3⟩

/-- For even `H` the number of the matter fields in the adjoint representation is arbitrary, but there must be as many
antiquarks as quarks. In this quiver there are only quarks. -/
theorem quarks_balanced_odd {m : ℕ} (hm : Odd m) (μ' φ : Type) [Fintype μ'] [Fintype φ] :
    Balanced (adjointsAndQuarks μ' φ) m ↔ Fintype.card φ = 0 := by
  obtain ⟨-, h2, h3⟩ := arrows_quarks μ' φ
  rw [balanced_odd hm]
  constructor
  · intro h
    exact h2.symm.trans ((h () (.inr ())).trans h3)
  · rintro h5 ⟨⟩ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · rfl
    · exact (h2.trans h5).trans h3.symm

/-- **The quiver with one gauge node, one flavour node and an arrow in each direction.** The numbers of the colours and
of the flavours are arbitrary. For `H = 2` this is the holomorphic twist of supersymmetric quantum chromodynamics. -/
def chromodynamics : Types Bool (Unit ⊕ Unit) :=
  ⟨fun i => bif i then .inl () else .inr (), fun i => bif i then .inr () else .inl ()⟩

theorem chromodynamics_balanced {H : ℕ} (hH : Even H) : Balanced chromodynamics (H + 1) :=
  balanced_of_reverse hH.add_one (Bool.involutive_not.toPerm _) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

/-- **The quiver with one gauge node and three loops.** For `H = 2`, with the superpotential `tr X_0 [X_1, X_2]`, this
is the holomorphic twist of `N = 4` supersymmetric gauge theory. -/
def threeLoops : Types (Fin 3) (Unit ⊕ Empty) := ⟨fun _ => .inl (), fun _ => .inl ()⟩

theorem threeLoops_balanced {H : ℕ} (hH : Even H) : Balanced threeLoops (H + 1) :=
  balanced_of_reverse hH.add_one (Equiv.refl _) (fun _ => rfl) fun _ => rfl

theorem threeLoops_potential : path [0, 1, 2] - path [0, 2, 1] ∈ potentials threeLoops 2 0 :=
  sub_mem (path_mem _ even_two ⟨List.cons_ne_nil _ _, .inl (), rfl, rfl, rfl, rfl⟩)
    (path_mem _ even_two ⟨List.cons_ne_nil _ _, .inl (), rfl, rfl, rfl, rfl⟩)

/-- **The quiver of the conifold**: two gauge nodes and two arrows in each direction. -/
def conifold : Types (Bool × Bool) (Bool ⊕ Empty) := ⟨fun i => .inl i.1, fun i => .inl !i.1⟩

theorem conifold_balanced {H : ℕ} (hH : Even H) : Balanced conifold (H + 1) :=
  balanced_of_reverse hH.add_one ((Bool.involutive_not.toPerm _).prodCongr (Equiv.refl _)) (fun _ => rfl) fun i =>
    congrArg Sum.inl (Bool.not_not i.1)

theorem conifold_potential : path [(true, false), (false, false), (true, true), (false, true)] -
    path [(true, false), (false, true), (true, true), (false, false)] ∈ potentials conifold 2 0 :=
  sub_mem (path_mem _ even_two ⟨List.cons_ne_nil _ _, .inl true, rfl, rfl, rfl, rfl, rfl⟩)
    (path_mem _ even_two ⟨List.cons_ne_nil _ _, .inl true, rfl, rfl, rfl, rfl, rfl⟩)

/-- **`N = 4` supersymmetric gauge theory in the holomorphic twist, for all `N` at once.** -/
theorem threeLoops_solution (I : Type) [Fintype I] (τ : I → Unit ⊕ Empty) (ħ : R) (hħ : P.parity ħ = ħ) :
    Bulk.Solution ((free Unit (Fin 3) 2 0).matrices (types threeLoops) τ) (by omega)
      (matrices_compatible (types threeLoops) τ (free_compatible 2 0)) (P.atLoop ħ hħ)
        ((coupling threeLoops P two_pos threeLoops_potential hx he).ev τ ħ hħ) :=
  quiver_solution _ _ hx he (threeLoops_balanced even_two) I τ ħ hħ

/-- **The theory of the conifold in the holomorphic twist, for all sizes at once.** The sizes of the two gauge groups
are independent of each other. -/
theorem conifold_solution (I : Type) [Fintype I] (τ : I → Bool ⊕ Empty) (ħ : R) (hħ : P.parity ħ = ħ) :
    Bulk.Solution ((free Bool (Bool × Bool) 2 0).matrices (types conifold) τ) (by omega)
      (matrices_compatible (types conifold) τ (free_compatible 2 0)) (P.atLoop ħ hħ)
        ((coupling conifold P two_pos conifold_potential hx he).ev τ ħ hħ) :=
  quiver_solution _ _ hx he (conifold_balanced even_two) I τ ħ hħ

/-- **Supersymmetric quantum chromodynamics in the holomorphic twist, for all numbers of colours and flavours at once**,
with any superpotential, for example a mass term or a term of the order four. -/
theorem chromodynamics_solution {W : Classes (free Unit Bool 2 0).odd 2 ⊗[ℂ] MvPolynomial (Option (Unit ⊕ Unit)) ℂ}
    (hW : W ∈ potentials chromodynamics 2 0) (I : Type) [Fintype I] (τ : I → Unit ⊕ Unit) (ħ : R)
    (hħ : P.parity ħ = ħ) :
    Bulk.Solution ((free Unit Bool 2 0).matrices (types chromodynamics) τ) (by omega)
      (matrices_compatible (types chromodynamics) τ (free_compatible 2 0)) (P.atLoop ħ hħ)
        ((coupling chromodynamics P two_pos hW hx he).ev τ ħ hħ) :=
  quiver_solution _ _ hx he (chromodynamics_balanced even_two) I τ ħ hħ

end Examples

end HTProof.Uniform.Quiver
end
