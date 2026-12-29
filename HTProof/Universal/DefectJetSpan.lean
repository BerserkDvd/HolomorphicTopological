module

public import HTProof.Universal.DefectCoordinates
public import HTProof.Universal.DefectSlices
public import HTProof.Universal.SingleVertex

/-!
# Integrals over the defect of holomorphic derivatives

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The vertices in `D` lie on the
defect. Take a coefficient of a test form, restricted to these configurations, and apply holomorphic
derivatives: along the defect in the positions of all vertices, and in the normal directions in the
positions of the vertices in the bulk (`Derived`). Then put all vertices at the same point of the
defect and integrate over the defect (`diagonal`). The finite linear combinations of these
functionals of the test form make up the space `jetSpan`. The limit of a graph in which all vertices
collide lies in this space (`DefectCollision.lean`).

A family of functionals with a parameter `x` is a `Formula` if it is a finite sum of such
functionals with coefficients which are functions of `x`. If the family is integrable in `x` for
every test form, its integral lies in `jetSpan` (`Formula.integrate`). The single terms of the sum
need not be integrable.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical
variable {n p m h t r s k l : ℕ} {D : Finset (Fin n)} {X : Type}

/-- A test form on the positions of `n` vertices in the bulk. -/
structure Probe (n h t r s : ℕ) where
  /-- The form. -/
  a : TestForm n (h+r) (t+s)
  /-- Its coefficients are smooth with bounded derivatives, and its support is compact in the
  position of one vertex. -/
  test : IsTestData a

/-- A function of the positions of the vertices, with those in `D` on the defect, which depends on a
test form. -/
abbrev Coefficient (D : Finset (Fin n)) (h t r s : ℕ) :=
  Probe n h t r s → JointSpace n Dᶜ.card h t r s → ℂ

/-- The coefficient of the monomial `M` in a test form, as a function of the positions with the
vertices in `D` on the defect. -/
def restrictCoeff (D : Finset (Fin n)) (h t r s : ℕ) (M : Finset (PosDir n (h+r) (t+s))) :
    Coefficient D h t r s :=
  fun a => Form.coeff M a.a ∘ merge D h t r s

/-- The iterated holomorphic derivatives of the coefficients of test forms: along the defect in the
positions of all vertices, and in the normal positions of the vertices in the bulk. -/
inductive Derived (D : Finset (Fin n)) : Coefficient D h t r s → Prop
  | coeff (M) : Derived D (restrictCoeff D h t r s M)
  | tangent {f} (hf : Derived D f) (j : Fin n) (a : Fin h) :
      Derived D (fun b => tangential j a (f b))
  | normal {f} (hf : Derived D f) (j : Fin Dᶜ.card) (a : Fin r) :
      Derived D (fun b => normalDeriv j a (f b))

/-- The integral over the defect of the value of `f` where all vertices are at the same point of the
defect. -/
def diagonal (f : Coefficient D h t r s) (b : Probe n h t r s) := ∫ z, f b (fun _ => z,0)

/-- The finite linear combinations of the functionals `diagonal f`, where `f` is an iterated
holomorphic derivative of a coefficient of the test form. -/
def jetSpan (D : Finset (Fin n)) (h t r s : ℕ) : Submodule ℂ (Probe n h t r s → ℂ) :=
  Submodule.span ℂ {p | ∃ f : Coefficient D h t r s, Derived D f ∧ p = diagonal f}

/-- A family of functionals of the test form with a parameter `x` in `X`: a finite sum of
functionals `diagonal f` as in `jetSpan`, multiplied by functions of `x`. -/
inductive Formula (D : Finset (Fin n)) : (X → Probe n h t r s → ℂ) → Prop
  | jet {f : Coefficient D h t r s} (hf : Derived D f) : Formula D (fun _ => diagonal f)
  | zero : Formula D (fun _ _ => 0)
  | mul {p : X → Probe n h t r s → ℂ} (hp : Formula D p) (c : X → ℂ) :
      Formula D (fun x b => c x * p x b)
  | sum {ι : Type} [Fintype ι] {p : ι → X → Probe n h t r s → ℂ}
      (hp : ∀ i, Formula D (p i)) : Formula D (fun x b => ∑ i, p i x b)

namespace Formula
variable {P : X → Probe n h t r s → ℂ}

/-- Such a family remains one under a change of the parameter. -/
theorem pull (hp : Formula D P) {Y : Type} (g : Y → X) : Formula D (fun y => P (g y)) := by
  induction hp with
  | jet hf => exact .jet hf
  | zero => exact .zero
  | mul hp c ih => exact ih.mul (fun y => c (g y))
  | sum hp ih => exact .sum ih

/-- If a linear functional `L` is applied to such a family as a function of the parameter, the
result lies in `jetSpan`. -/
theorem contract (hp : Formula D P) (L : (X → ℂ) →ₗ[ℂ] ℂ) :
    (fun b => L (fun x => P x b)) ∈ jetSpan D h t r s := by
  induction hp generalizing L with
  | @jet f hf =>
    have ha : diagonal f ∈ jetSpan D h t r s := Submodule.subset_span ⟨f,hf,rfl⟩
    have he : (fun b => L (fun _ => diagonal f b)) = L 1 • diagonal f := by
      funext b
      rw [show (fun _ : X => diagonal f b) = diagonal f b • (1 : X → ℂ) by ext; simp,
        map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ ha
  | zero =>
    change (fun _ => L 0) ∈ _
    simp only [map_zero]
    exact Submodule.zero_mem _
  | mul hp c ih => exact ih (L.comp (LinearMap.mulLeft ℂ c))
  | @sum ι _ p hp ih =>
    have he : (fun b => L (fun x => ∑ i, p i x b)) = ∑ i, (fun b => L (fun x => p i x b)) := by
      funext b
      rw [show (fun x => ∑ i, p i x b) = ∑ i, (fun x => p i x b) by ext; simp,
        map_sum,Finset.sum_apply]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => ih i L

/-- **The integral over the parameter lies in `jetSpan`**, if the family is integrable for every
test form. The single terms of the sum need not be integrable. -/
theorem integrate [MeasurableSpace X] (μ : Measure X) (hp : Formula D P)
    (hi : ∀ b, Integrable (fun x => P x b) μ) :
    (fun b => ∫ x, P x b ∂μ) ∈ jetSpan D h t r s := by
  let S : Submodule ℂ (X → ℂ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := fun {_ _} hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  let I : S →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add (show Integrable f.val μ from f.prop)
      (show Integrable g.val μ from g.prop)
    map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨R,hR⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  convert hp.contract (I.comp R) using 1
  funext b
  have he : R (fun x => P x b) = ⟨_,hi b⟩ :=
    DFunLike.congr_fun hR (⟨_,hi b⟩ : S)
  rw [LinearMap.comp_apply,he]
  rfl

end Formula
end HTProof.Graph.Defect
end
