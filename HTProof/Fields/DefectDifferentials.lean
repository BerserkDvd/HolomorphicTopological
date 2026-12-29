module

public import HTProof.Fields.DefectJetTrace
public import HTProof.Universal.DefectDensity
public import HTProof.Fields.DefectProbe

/-!
# The differentials and the odd parameters of a product of letters on the defect

Layer F, for the statements F3 and D3 of `SPEC.md` with a defect (section 7). A component of a test
field is a function times a monomial in the differentials and a monomial in the odd parameters. Take
a product of letters `x i` of the bulk with the components `j i`, and put all letters at one point
of the defect. What matters is the coefficient of the volume form of the defect in the product of
their differentials.

* If one of the components contains a normal differential, this coefficient is zero (`trace_zero`).
* Otherwise (`Tangential`) it is the coefficient for the restricted test field, with the
  differentials in the same order (`trace_eq`). The product of the odd parameters is the same too,
  with the sign for moving the parameters past the differentials (`params_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect Grassmann Operator
open scoped Classical
variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k : ℕ}

/-- The directions of the differentials of the letter `i`, among those of the positions of `k`
letters. -/
def slot (i : Fin k) (h t : ℕ) : Directions h t ↪ PosDir k h t :=
  ⟨fun b => toLex (i,b),fun _ _ he => congrArg (fun z : PosDir k h t => (ofLex z).2) he⟩

/-- The inclusion `slot i` of the directions of one letter preserves the order. -/
theorem slot_mono (i : Fin k) : StrictMono (slot i h t) :=
  fun _ _ he => Prod.Lex.right _ he

/-- The inclusion of the directions along the defect into those of the bulk preserves the order. -/
theorem tangent_mono : StrictMono (tangent h t r s) := by
  intro a b hab
  cases hab with
  | inl h => exact Sum.Lex.inl h
  | inr h => exact Sum.Lex.inr h
  | sep => exact Sum.Lex.sep _ _

/-- A set of directions of the bulk which is not a set of directions along the defect contains a
normal direction. -/
theorem normal_witness {A : Finset (Directions (h+r) (t+s))}
    (ha : A ∉ Set.range (Finset.map (tangent h t r s))) :
    ∃ i, Graph.Defect.normal h t r s i ∈ A := by
  by_contra! hn
  apply ha
  refine ⟨Finset.univ.filter (fun i => tangent h t r s i ∈ A),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    rcases split_dir x with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact Finset.mem_map.mpr ⟨toLex a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    · exact (hn b hx).elim

/-- The pullback of forms in the positions of `k` letters on the defect to one common position. The
result is written as a form for the graph with one vertex and no edge. -/
def atVertex (k h t : ℕ) :
    Grassmann (PosDir k h t) →ₐ[ℂ] Grassmann (GraphDir 1 0 h t) :=
  posEmbed.comp (partialPull (fun _ => 0))

/-- The pullback of forms in the positions of `k` letters in the bulk to one common position on the
defect. -/
def atPlane (k h t r s : ℕ) :
    Grassmann (PosDir k (h+r) (t+s)) →ₐ[ℂ] Grassmann (GraphDir 1 0 h t) :=
  (Grassmann.ext (singleDir h t)).comp (tangentPull k h t r s)

/-- The pullback to a common position in the bulk, restricted to the defect, and the pullback to a
common position on the defect agree on the differentials along the defect of one letter. -/
theorem slot_pull (i : Fin k) (A : Finset (Directions h t)) :
    atPlane k h t r s (monomial ((A.map (tangent h t r s)).map (slot i _ _))) =
    atVertex k h t (monomial (A.map (slot i _ _))) := by
  rw [monomial_sorted,monomial_sorted,← ((slot_mono (h:=h+r) (t:=t+s) i).strictMonoOn (s := A.map (tangent h t r s))).map_finsetSort,
    ← ((tangent_mono (h:=h) (t:=t) (r:=r) (s:=s)).strictMonoOn (s := A)).map_finsetSort,← ((slot_mono (h:=h) (t:=t) i).strictMonoOn (s := A)).map_finsetSort,
    map_list_prod,map_list_prod]
  simp only [List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun j _ => ?_
  change Grassmann.ext (singleDir h t) (tangentPull k h t r s (θ (tip i h t r s j))) =
    posEmbed (partialPull (fun _ => (0 : Fin 1)) (θ (slot i h t j)))
  rw [tangentPull_tip,ext_θ (singleDir h t).injective,partialPull_θ,posEmbed_θ]
  rfl

/-- Two homomorphisms of algebras agree on two ordered products if they agree on the factors. -/
theorem map_ordered_eq {A B C : Type} [Ring A] [Ring B] [Ring C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (L : A →ₐ[ℂ] C) (M : B →ₐ[ℂ] C) (f : Fin k → A) (g : Fin k → B)
    (he : ∀ i, L (f i) = M (g i)) : L (orderedProduct f) = M (orderedProduct g) := by
  induction k with
  | zero => simp [orderedProduct]
  | succ k ih =>
    rw [orderedProduct,orderedProduct,map_mul,map_mul,he]
    exact congrArg _ (ih _ _ (fun i => he i.succ))

variable (φ : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι) (j : Fin k → J)

/-- The component `b i` of the test field for the letter `a i` contains only differentials along the
defect, for every `i`. -/
def Tangential (h t r s : ℕ) {odd : ι → Bool}
    (ψ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι) (b : Fin k → J) :=
  ∀ i, ψ.forms (a i) (b i) ∈ Set.range (Finset.map (tangent h t r s))

/-- If one of the components contains a normal differential, the coefficient of the volume form of
the defect in the product of the differentials is zero. -/
theorem trace_zero (ha : ¬ Tangential h t r s φ x j) :
    scalarTrace k h t r s (φ.differentials x j) = 0 := by
  unfold Tangential at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨b,hb⟩ := normal_witness hi
  suffices hz : tangentPull k h t r s (φ.differentials x j) = 0 by
    simp [scalarTrace,hz]
  unfold TestField.differentials
  apply map_ordered_zero _ _ i
  apply map_monomial_zero _ _ (Finset.mem_map_of_mem _ hb)
  exact tangentPull_normal _

/-- The letters of the defect with the bulk fields `x i` and the normal derivatives `p i`. -/
def jetLabels (x : Fin k → ι) (p : Fin k → Fin r → ℕ) : Fin k → Jet ι r := fun i => (x i,p i)

variable (p : Fin k → Fin r → ℕ) (ha : Tangential h t r s φ x j)
include ha

/-- If all differentials are along the defect, the coefficient of the volume form of the defect in
their product is the one for the restricted test field. -/
theorem trace_eq :
    scalarTrace k h t r s (φ.differentials x j) =
      coeff Finset.univ (atVertex k h t
        ((restrict odd h t r s φ).differentials (jetLabels x p) j)) := by
  rw [scalarTrace,LinearMap.comp_apply,AlgHom.toLinearMap_apply,← single_top]
  apply congrArg (coeff Finset.univ)
  unfold TestField.differentials
  apply map_ordered_eq (atPlane k h t r s) (atVertex k h t)
  intro i
  obtain ⟨A,hA⟩ := ha i
  change atPlane k h t r s (monomial ((φ.forms (x i) (j i)).map (slot i _ _))) =
    atVertex k h t (monomial ((pull h t r s (φ.forms (x i) (j i))).map (slot i _ _)))
  rw [← hA,pull_map,slot_pull]

/-- The product of the odd parameters, with the sign for moving them past the differentials, is the
one of the restricted test field, if all differentials are along the defect. -/
theorem params_eq [Fintype σ] :
    φ.coefficient x j = (restrict odd h t r s φ).coefficient (jetLabels x p) j := by
  have he : (fun i => (φ.forms (x i) (j i)).card) =
      fun i => (pull h t r s (φ.forms (x i) (j i))).card := by
    funext i
    obtain ⟨A,hA⟩ := ha i
    rw [← hA,pull_map,Finset.card_map]
  unfold TestField.coefficient
  rw [he]
  rfl

end HTProof.Pairing.Defect
end
