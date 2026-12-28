module

public import HTProof.Fields.DefectJetTrace
public import HTProof.Universal.DefectDensity
public import HTProof.Fields.DefectProbe

/-!
# Pullback of the ordered differential and parameter factors

Section 7, F3 and D3. On tangential components the common trace
preserves the order of generators and the parameter coefficient.
Every other component dies in the trace.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect Grassmann Operator
open scoped Classical
variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k : ℕ}

def slot (i : Fin k) (h t : ℕ) : Directions h t ↪ PosDir k h t :=
  ⟨fun b => toLex (i,b),fun _ _ he => congrArg (fun z : PosDir k h t => (ofLex z).2) he⟩

theorem slot_mono (i : Fin k) : StrictMono (slot i h t) :=
  fun _ _ he => Prod.Lex.right _ he

theorem tangent_mono : StrictMono (tangent h t r s) := by
  intro a b hab
  cases hab with
  | inl h => exact Sum.Lex.inl h
  | inr h => exact Sum.Lex.inr h
  | sep => exact Sum.Lex.sep _ _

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

def atVertex (k h t : ℕ) :
    Grassmann (PosDir k h t) →ₐ[ℂ] Grassmann (GraphDir 1 0 h t) :=
  posEmbed.comp (partialPull (fun _ => 0))

def atPlane (k h t r s : ℕ) :
    Grassmann (PosDir k (h+r) (t+s)) →ₐ[ℂ] Grassmann (GraphDir 1 0 h t) :=
  (Grassmann.ext (singleDir h t)).comp (tangentPull k h t r s)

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

def Tangential (h t r s : ℕ) {odd : ι → Bool}
    (ψ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι) (b : Fin k → J) :=
  ∀ i, ψ.forms (a i) (b i) ∈ Set.range (Finset.map (tangent h t r s))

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

def jetLabels (x : Fin k → ι) (p : Fin k → Fin r → ℕ) : Fin k → Jet ι r := fun i => (x i,p i)

variable (p : Fin k → Fin r → ℕ) (ha : Tangential h t r s φ x j)
include ha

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
