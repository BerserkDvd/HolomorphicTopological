module

public import HTProof.Examples.Quivers.Surface

/-!
# The vector field of chiral matter on a surface, for all sizes at once

Layer D, an example for M6 of `SPEC.md`, section 8. The fields and the couplings are those of `Surface.lean`: a quiver
with any superpotential in the bulk `ℂ^(1+r) × ℝ^s`, and even and odd chiral fields on the surface `ℂ`. The bulk has to
be a theory (`Allowed`): there is a topological direction, or the arrows are balanced as in `quiver_iff`. Then
`surface_eta` says that the vector field on the coupling of the surface is the anomaly of the chiral fields in words,
times `x²`. The matter fields of the bulk and the superpotential do not contribute.

By M5 and M6 it is enough to know the values for all finite sets of indices and complex `ħ ≠ 0`. For these the theorem
`chiralDefect_eta` is used, for the product of the Lie algebras of matrices (`eta_matter`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Pairing.Examples.GaugeTheory (polynomial density)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

variable {Γ F μ μ₀ μ₁ : Type} [Fintype Γ] [Fintype F] [Fintype μ] [Fintype μ₀] [Fintype μ₁] (a : Types μ (Γ ⊕ F))
  (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F)) {r s : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-! ## The values of the vector field -/

section Values

variable (Q : Parameters R) {I : Type} [Fintype I] {τ : I → Γ ⊕ F}

omit [Fintype F] in
/-- **The vector field for given sizes.** For a gauge theory of the bulk with an invariant polynomial `w` which defines
a theory, and for the chiral fields on the surface, it is the anomaly at one loop of the chiral fields. -/
theorem eta_matter (hc : 0 < r + s) {w : MvPolynomial (Components (Indices τ) a) ℂ}
    (hb : (Entries (Indices τ) a (1 + r) (0 + s)).Consistent
      (density (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) (polynomial w))) {x : R} (hx : x ∈ Q.ideal)
    (hx' : Q.parity x = x) (g : (Entries (Indices τ) a (1 + r) (0 + s)).SpaceAt Q (1 + r + (0 + s)))
    (hg : g.val = (Entries (Indices τ) a (1 + r) (0 + s)).localClass
      (density (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) (polynomial w)) ⊗ₜ[ℂ] x)
    (δ : FiniteCoupling (Entries (Indices τ) a (1 + r) (0 + s))
      (chiral (Components (Indices τ) a₀) (Components (Indices τ) a₁)) Q)
    (hδ : δ.val = (Surface a a₀ a₁ r s τ).localClass (Pairing.Examples.ChiralDefect.matterDensity
      (fieldBasis (Indices τ) a₀) (fieldBasis (Indices τ) a₁) (Entries (Indices τ) a (1 + r) (0 + s))
        (Pairing.Examples.ChiralSurface.gauge (Components (Indices τ) a) r) (gaugeBasis (Indices τ))) ⊗ₜ[ℂ] x) :
    (FiniteCoupling.eta one_pos hc g δ).val = -((2 : ℂ)⁻¹ • levelSum a a₀ a₁ (fun p q =>
      superForm (Pairing.Examples.ChiralDefect.parity (Components (Indices τ) a₀) (Components (Indices τ) a₁))
        (Pairing.Examples.ChiralDefect.action (fieldBasis (Indices τ) a₀) (fieldBasis (Indices τ) a₁))
          (gaugeBasis (Indices τ) p) (gaugeBasis (Indices τ) q)) ⊗ₜ[ℂ] (Q.hbar * x ^ 2)) := by
  let b := gaugeBasis (Indices τ)
  let e := fieldBasis (Indices τ) a
  let m₀ := fieldBasis (Indices τ) a₀
  let m₁ := fieldBasis (Indices τ) a₁
  let ρ := Pairing.Examples.ChiralDefect.action (L := Gauge (Indices τ)) m₀ m₁
  let G := Entries (Indices τ) a (1 + r) (0 + s)
  have hρ := Pairing.Examples.ChiralDefect.action_even (L := Gauge (Indices τ)) m₀ m₁
  have hW := Pairing.Examples.GaugeTheory.polynomial_base (H := 1 + r) (T := 0 + s) (α := Ghosts (Indices τ)) w
  have hG := Pairing.Examples.ChiralDefect.gaugeField_gauge (h := 1) (r := r) (t := 0) (s := s) b e hW hb
  have hm := Pairing.Examples.ChiralDefect.treeCoupled_gauge (h := 1) (r := r) (t := 0) (s := s) b e hW hb subset_rfl
  have h1 := Pairing.Examples.chiralDefect_eta (r := r) (s := s) (B := Set.range Sum.inl) hG (fun a => ⟨.inl a, rfl⟩) hρ
    (zero_mem _) Homogeneous.zero hc hb hm Q hx hx'
  have h2 := (Pairing.Examples.ChiralSurface.anomaly_zero_iff b ρ hρ hG hc hb.homogeneous (z := x * x) 0
    fun _ _ => rfl).mpr ⟨.inr (Pairing.Examples.ChiralDefect.action_lie m₀ m₁), rfl⟩
  have h3 : g = G.coupling Q hb.homogeneous hx hx' := Subtype.ext hg
  have h4 : δ = Pairing.Examples.ChiralSurface.chiralCoupling (Components (Indices τ) a) r s b ρ hρ hx hx' :=
    Subtype.ext (hδ.trans (by
      rw [← Pairing.Examples.ChiralDefect.density_action]
      rfl))
  let E := Pairing.Examples.ChiralSurface.chiralData (Components (Indices τ) a) r s b ρ hρ
  have h5 : (Surface a a₀ a₁ r s τ).localClass (E.charge hc hb.homogeneous E.density) ⊗ₜ[ℂ] (x * x) = 0 := by
    refine (add_zero _).symm.trans ((congrArg (_ + ·) ?_).trans h2)
    refine (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_).symm
    exact (congrArg (_ ⊗ₜ[ℂ] ·) (smul_zero _)).trans (tmul_zero _ _)
  rw [h3, h4]
  refine (congrArg Subtype.val (FiniteCoupling.eta_ofSmall (cotangent_compatible 1 0 _) one_pos hc _ _)).trans
    (h1.trans ?_)
  have h6 (p : Ghosts (Indices τ)) : (derivatives (Surface a a₀ a₁ r s τ).odd 1).D 0
      (Pairing.Examples.ChiralDefect.ghost G
        (Pairing.Examples.ChiralDefect.parity (Components (Indices τ) a₀) (Components (Indices τ) a₁))
          (Pairing.Examples.ChiralSurface.gauge (Components (Indices τ) a) r) p) =
            surfaceJet a a₀ a₁ (Pi.single 0 1) p := by
    rw [Pairing.Examples.ChiralDefect.ghost, Operator.step, zero_add]
  refine (congrArg₂ (· - ·) ((congrArg (_ • ·) h5).trans (smul_zero _)) (congrArg (fun y =>
    (2 : ℂ)⁻¹ • y ⊗ₜ[ℂ] (Q.hbar * x ^ 2)) ?_)).trans (zero_sub _)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (_ • ·) ?_
  exact congrArg (fun y => (Surface a a₀ a₁ r s τ).localClass (y * _)) (h6 p)

end Values

/-! ## The vector field for all sizes -/

section Theory

/-- The condition on the gauge theory of the bulk `ℂ^(1+r) × ℝ^s`: there is a topological direction, or the arrows are
balanced. By `quiver_iff` and `quiver_topological` the bulk then defines a theory for all sizes. -/
def Allowed (r s : ℕ) : Prop := 1 ≤ 0 + s ∨ 0 + s = 0 ∧ Balanced a (1 + r + 1)

omit [Fintype Γ] [Fintype F] [Fintype μ] in
/-- The anomaly in words is a uniform interaction. -/
theorem surfaceAnomaly_mem {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (surfaceAnomaly μ a₀ a₁ r s) ∈
      couplings (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd
        (defectTypes (types a) (chiralTypes a₀ a₁) r) 1 P (fun _ => False) (1 + 0 + 1) := by
  let S := couplings (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd
    (defectTypes (types a) (chiralTypes a₀ a₁) r) 1 P (fun _ => False) (1 + 0 + 1)
  have h0 (γ : Γ) (u : Fin 1 → ℕ) : Point.par (letterOdd (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1)
    (surfaceGhost γ u) = 1 := rfl
  have h1 (c d : Γ ⊕ F) : withParameter x (surfaceSingle Γ F μ μ₀ μ₁ r s d ⊗ₜ[ℂ] (MvPolynomial.X (some c) :
      MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈ S := by
    rcases d with γ | f
    · refine words_mem (List.cons_ne_nil _ _) ?_ ?_ _ hx he
      · intro w hw
        rw [List.mem_singleton.mp hw]
        exact ⟨List.cons_ne_nil _ _, .inl γ, rfl, rfl, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, h0]
        norm_num
    · rw [surfaceSingle, Sum.elim_inr, zero_tmul, map_zero]
      exact zero_mem _
  have h2 (c d : Γ ⊕ F) : withParameter x (surfaceDouble Γ F μ μ₀ μ₁ r s c d ⊗ₜ[ℂ] (1 :
      MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈ S := by
    rcases c with γ | f
    · rcases d with γ' | f
      · refine words_mem (List.cons_ne_nil _ _) ?_ ?_ _ hx he
        · refine List.forall_mem_cons.mpr ⟨⟨List.cons_ne_nil _ _, .inl γ, rfl, rfl⟩, fun w hw => ?_⟩
          rw [List.mem_singleton.mp hw]
          exact ⟨List.cons_ne_nil _ _, .inl γ', rfl, rfl⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, h0]
          norm_num
      · rw [surfaceDouble, Sum.elim_inl, Sum.elim_inr, zero_tmul, map_zero]
        exact zero_mem _
    · rw [surfaceDouble, Sum.elim_inr, zero_tmul, map_zero]
      exact zero_mem _
  have h3 (c d : Γ ⊕ F) : withParameter x (arrowLevel Γ F μ μ₀ μ₁ r s c d) ∈ S := by
    rw [arrowLevel, map_sub, map_sub, map_add]
    exact sub_mem (sub_mem (add_mem (h1 _ _) (h1 _ _)) (h2 _ _)) (h2 _ _)
  rw [surfaceAnomaly, map_smul, map_sub, map_sum, map_sum]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.sum_mem _ fun j _ => h3 _ _) (Submodule.sum_mem _ fun j _ => h3 _ _))

/-- **M6 with loops: chiral matter on a surface, for all sizes at once.** Let a quiver with any superpotential be given
in the bulk `ℂ^(1+r) × ℝ^s`, which defines a theory there (`Allowed`), and on the surface `ℂ` even and odd chiral fields
for the arrows of two other quivers with the same nodes. The vector field on the coupling of the surface is the anomaly
of the chiral fields, times `x²`. The matter fields of the bulk do not contribute. -/
theorem surface_eta (hc : 0 < r + s) (hb : Allowed a r s)
    {W : Classes (free Γ μ (1 + r) (0 + s)).odd (1 + r) ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a (1 + r) (0 + s)) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    (defectEta one_pos hc chiral_compatible (types_opposite a _ _) (chiralTypes_opposite a₀ a₁)
      (coupling a P (by omega) hW hx he) (chiralCoupling a a₀ a₁ P hx he)).val =
        withParameter (x ^ 2) (surfaceAnomaly μ a₀ a₁ r s) := by
  have hx2 : x ^ 2 ∈ P.ideal := P.ideal.pow_mem_of_mem hx _ two_pos
  refine sub_eq_zero.mp (eq_zero_of_values (P := P) (free := fun _ => False) (d := 1 + 0 + 1)
    (sub_mem (Subtype.property _) (surfaceAnomaly_mem a a₀ a₁ hx2 (by rw [map_pow, he])))
      fun I _ τ => ⟨_, 0, Surface a a₀ a₁ r s τ, surfaceNames a a₀ a₁ r s τ, fun ħ _ => ?_⟩)
  rw [map_sub, sub_eq_zero, value_surfaceAnomaly]
  obtain ⟨w, hc', hp, hv⟩ := value_coupling (τ := τ) a (by omega) hW hx he ħ
  have hb' := consistent_density a (by omega) hb hc' hp
  let Q := P.atNumber ħ
  let g' := (Entries (Indices τ) a (1 + r) (0 + s)).coupling Q hb'.homogeneous hx he
  let ρ := Pairing.Examples.ChiralDefect.action (L := Gauge (Indices τ)) (fieldBasis (Indices τ) a₀)
    (fieldBasis (Indices τ) a₁)
  let δ' := Pairing.Examples.ChiralSurface.chiralCoupling (P := Q) (Components (Indices τ) a) r s
    (gaugeBasis (Indices τ)) ρ (Pairing.Examples.ChiralDefect.action_even (L := Gauge (Indices τ)) _ _) hx he
  have hδ : δ'.val = (Surface a a₀ a₁ r s τ).localClass (Pairing.Examples.ChiralDefect.matterDensity
      (fieldBasis (Indices τ) a₀) (fieldBasis (Indices τ) a₁) (Entries (Indices τ) a (1 + r) (0 + s))
        (Pairing.Examples.ChiralSurface.gauge (Components (Indices τ) a) r) (gaugeBasis (Indices τ))) ⊗ₜ[ℂ] x := by
    rw [← Pairing.Examples.ChiralDefect.density_action]
    rfl
  refine (defectEta_value (P := P) one_pos hc chiral_compatible chiral_compatible (types_opposite a _ _)
    (chiralTypes_opposite a₀ a₁) (names_respects a _ _ τ) (chiralNames_respects a₀ a₁ τ) (P.parity.commutes ħ) _ _
      g' hv.symm δ' (hδ.trans (value_chiralTerms a a₀ a₁ Q x).symm)).trans ?_
  exact eta_matter a a₀ a₁ Q hc hb' hx he g' rfl δ' hδ

end Theory

end HTProof.Uniform.Quiver
end
