module

public import HTProof.Universal.DefectBulkVolume
public import HTProof.Universal.DefectMarginal
public import HTProof.Universal.DefectVertex

/-!
# Averages over common translations of the vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The kernel of a graph with the
vertices `D` on the defect does not change if all vertices are moved by the same vector. If `D` is
not empty, this vector must be parallel to the defect. An `Orbit` is a vector space `W` of such
translations with a vertex `v` whose position determines the translation. There are two cases:

* the translations along the defect, for a vertex `v` on the defect (`markedOrbit`; a *marked*
  vertex is one on the defect),
* all translations of the bulk, if no vertex lies on the defect (`bulkOrbit_exists`).

`Orbit.average` is the integral of a function of the positions over these translations. If it is
smooth with bounded derivatives, then the function can be replaced by a test form with compact
support in the position of `v` (`Orbit.compact`): the integrals against all functions which are
invariant under the translations remain the same, and so does the average.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical
variable {n h t r s : ℕ} {D : Finset (Fin n)}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A vector space `W` of translations which move all vertices by the same vector and keep the
vertices `D` on the defect, with a vertex `v` whose position determines the translation. -/
structure Orbit (D : Finset (Fin n)) (h t r s : ℕ) (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The vertex whose position determines the translation. -/
  v : Fin n
  /-- The configuration in which all vertices are at the point `e w`. -/
  ρ : W →L[ℝ] Config D h t r s
  /-- The vector in the bulk by which the vertices are moved. -/
  e : W →L[ℝ] Space (h+r) (t+s)
  /-- The translation which moves zero to the position of the vertex `v`. -/
  P : Config D h t r s →L[ℝ] W
  /-- Different elements of `W` give different vectors. -/
  inj : Function.Injective e
  /-- All vertices are moved by the same vector. -/
  shift : ∀ w i, merge D h t r s (ρ w) i = e w
  /-- The vector of the translation `P x` is the position of the vertex `v` in the configuration
  `x`. -/
  anchor : ∀ x, e (P x) = merge D h t r s x v

/-- The translations along the defect. The vertex `v` lies on the defect. -/
def markedOrbit (h t r s : ℕ) {v : Fin n} (hv : v ∈ D) : Orbit D h t r s (Space h t) where
  v := v
  ρ := LinearMap.toContinuousLinearMap {
    toFun z := (fun _ => z,0)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro x y; ext <;> simp }
  e := (pointInclusion h t r s).toContinuousLinearMap
  P := (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  inj := pointInclusion_inj
  shift w i := congrFun (merge_diagonal D w) i
  anchor x := by
    change embedPoint r s (x.1 v) = _
    simp [merge,pinned_zero D _ hv,embedPoint]

/-- If no vertex lies on the defect, all translations of the bulk form such a space, for every
vertex `v`. -/
theorem bulkOrbit_exists (v : Fin n) :
    ∃ O : Orbit (emptySet n) h t r s (Space (h+r) (t+s)), O.v = v ∧ ∀ z, O.e z = z := by
  obtain ⟨P,hP⟩ := projection (h := h) (t := t) (r := r) (s := s) (emptySet n)
  let R := P.comp (ContinuousLinearMap.pi (fun _ : Fin n =>
    ContinuousLinearMap.id ℝ (Space (h+r) (t+s))))
  refine ⟨⟨v,R,ContinuousLinearMap.id ℝ _,atVertex (emptySet n) v h t r s,
    Function.injective_id,?_,fun _ => rfl⟩,rfl,fun _ => rfl⟩
  intro z i
  obtain ⟨x,hx⟩ := (mergeEmpty n h t r s).surjective (fun _ => z)
  rw [mergeEmpty_apply] at hx
  change merge (emptySet n) h t r s (P (fun _ => z)) i = z
  rw [← hx,hP,hx]

namespace Orbit
variable (O : Orbit D h t r s W)

/-- The translation is determined by the position of the vertex `v`. -/
theorem left (w : W) : O.P (O.ρ w) = w := O.inj ((O.anchor _).trans (O.shift w _))
/-- Different elements of `W` are different translations. -/
theorem injective : Function.Injective O.ρ := Function.LeftInverse.injective O.left

/-- The configuration `x` moved by the translation `w`. -/
def move : Config D h t r s × W →L[ℝ] Config D h t r s :=
  ContinuousLinearMap.fst ℝ _ _ + O.ρ.comp (ContinuousLinearMap.snd ℝ _ _)

/-- The configuration `x` moved by `w` is the sum of `x` and the configuration `ρ w`. -/
theorem move_apply (x : Config D h t r s) (w : W) : O.move (x,w) = x + O.ρ w := rfl

variable [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  (μ : Measure W) [μ.IsAddHaarMeasure]

/-- The integral of a function of the positions over the translations. -/
def average (f : Config D h t r s → ℂ) (x : Config D h t r s) := ∫ w, f (x + O.ρ w) ∂μ

omit [FiniteDimensional ℝ W] in
/-- The average over the translations is invariant under the translations. -/
theorem average_shift (f : Config D h t r s → ℂ) (x : Config D h t r s) (z : W) :
    O.average μ f (x + O.ρ z) = O.average μ f x := by
  simpa only [average,map_add,add_assoc] using
    (integral_add_left_eq_self (fun w => f (x + O.ρ w)) z (μ := μ))

/-- **A test form with the same average.** Let the average of `f` be smooth with bounded
derivatives, and let `b` be a constant form. There is a test form `g b`, where `g` is a function
with compact support in the position of `v`, with the same average as `f`. It represents `f` against
all invariant functions. -/
theorem compact (f : Config D h t r s → ℂ) (hf : Enveloped 1 (O.average μ f))
    (b : Grassmann (PosDir n (h+r) (t+s))) :
    ∃ (a : Probe n h t r s) (g : Positions n (h+r) (t+s) → ℂ),
      Representative D f b a ∧ (∀ x, a.a x = g x • b) ∧
      Enveloped 1 g ∧ (∃ K, IsCompact K ∧ ∀ x, x O.v ∉ K → g x = 0) ∧
      O.average μ (g ∘ merge D h t r s) = O.average μ f := by
  obtain ⟨B,hB,hc,hi,hm⟩ := TranslationTest.cutoff μ O.e O.inj
  obtain ⟨R,hR⟩ := projection (h := h) (t := t) (r := r) (s := s) D
  let q : Positions n (h+r) (t+s) →L[ℝ] Space (h+r) (t+s) := ContinuousLinearMap.proj O.v
  let F := O.average μ f
  let g := fun z => B (q z) * F (R z)
  have hg : Enveloped 1 g := by
    have he := (hB.comp_linear q).mul (hf.comp_linear R)
    simpa only [Function.comp_def,Pi.one_apply,one_mul,
      show (fun _ : Positions n (h+r) (t+s) => (1 : ℝ)) = 1 from rfl] using he
  have hz (z : Positions n (h+r) (t+s)) (h : z O.v ∉ tsupport B) : g z = 0 := by
    change B (z O.v) * _ = _
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
  have he (x) : g (merge D h t r s x) = B (O.e (O.P x)) * F x := by
    change B (merge D h t r s x O.v) * F (R _) = _
    rw [O.anchor,hR]
  refine ⟨⟨_,scalar_test g hg O.v hc hz b⟩,g,?_,fun _ => rfl,hg,⟨_,hc,hz⟩,?_⟩
  · refine ⟨fun x => B (O.e (O.P x)) * F x,fun x => by dsimp only; rw [he],fun K hK hI => ?_⟩
    exact TranslationTest.invariant μ O.ρ O.P O.left hi hm (K := K) (F := f)
      (fun x w => hK x ⟨O.ρ w,fun i j => (O.shift w i).trans (O.shift w j).symm⟩) hI
  · funext x
    change (∫ w, g (merge D h t r s (x + O.ρ w)) ∂μ) = _
    simp only [he,F,O.average_shift,map_add O.P,O.left]
    rw [integral_mul_const,integral_add_left_eq_self (fun w => B (O.e w)),hm,one_mul]

end Orbit
end HTProof.Graph.Defect
end
