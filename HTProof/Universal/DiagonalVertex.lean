module

public import HTProof.Universal.PositionChain
public import HTProof.Universal.GraphCollisionAction

/-!
# A whole collision as a single integrated vertex

Layer U, for D3. Keep the sign from the relative position
volume. A monomial in the incoming momenta differentiates the
form before the last restriction to one point.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory MvPolynomial Graph
open scoped Classical

variable {k n H T : ℕ}

theorem posEmbed_single (w : Grassmann (PosDir (n+1) H T)) :
    posEmbed (m := 0) (partialPull (fun _ => (0 : Fin 1)) w) = Collision.pull w := by
  have h : (posEmbed (n := 1) (m := 0) (H := H) (T := T)).comp
      (partialPull (fun _ : Fin (n+1) => (0 : Fin 1))) = Collision.pull := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change posEmbed (partialPull (fun _ => (0 : Fin 1)) (Grassmann.θ j)) =
      Collision.pull (Grassmann.θ j)
    rw [partialPull_θ,posEmbed_θ,Collision.pull_θ]
    rfl
  exact DFunLike.congr_fun h w

theorem vertexIntegral_sum {ι : Type} (s : Finset ι) (a : ι → TestForm 1 H T)
    (ha : ∀ i, IsTestData (a i)) :
    vertexIntegral (∑ i ∈ s, a i) = ∑ i ∈ s, vertexIntegral (a i) := by
  unfold vertexIntegral
  rw [← integral_finsetSum s (fun i _ => vertex_integrable (ha i))]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [vertexDensity,Finset.sum_apply,map_sum])

def vertexJet (a : TestForm k H T) : Module.Dual ℂ (MvPolynomial (Fin k × Fin H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    vertexIntegral (partialJet (fun _ => 0) (Finsupp.toMultiset d).toList a)

theorem vertexJet_monomial (a : TestForm k H T) (d : Fin k × Fin H →₀ ℕ) :
    vertexJet a (monomial d 1) =
      vertexIntegral (partialJet (fun _ => 0) (Finsupp.toMultiset d).toList a) :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

variable {a : TestForm k H T} (ha : IsTestData a)
  {b : TestForm (n+1) H T} (hb : IsTestData b)

include ha in
theorem partialJet_perm {l q : List (Fin k × Fin H)} (h : l.Perm q) (ρ : Fin k → Fin n) :
    partialJet ρ l a = partialJet ρ q a := by
  funext x
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [positionWord_perm ⟨ha.1 I,ha.2.1 I⟩ h]

include ha in
theorem vertexJet_variables (l : List (Fin k × Fin H)) :
    vertexJet a (variablesOf l) = vertexIntegral (partialJet (fun _ => 0) l a) := by
  obtain ⟨d,hd,h⟩ := variablesOf_monomial l
  rw [hd,vertexJet_monomial,partialJet_perm ha h]

private theorem integral_single {E : Type} [MeasureSpace E] (f : (Fin 1 → E) → ℂ) :
    (∫ x, f x) = ∫ z, f (fun _ => z) :=
  (((volume_preserving_funUnique (Fin 1) E).symm _).integral_comp' f).symm

include hb in
theorem diagonalAction_vertex (q : List (Fin n × Fin H)) :
    diagonalAction b (variablesOf q) =
      (-1 : ℂ) ^ ((H+T)*((H+T)*n)) * vertexIntegral
        (partialJet (fun _ => 0) (q.map fun i => (i.1.castSucc,i.2)) b) := by
  obtain ⟨d,hd,h⟩ := variablesOf_monomial q
  rw [hd, (diagonalAction_integral hb _).2,
    ← partialJet_perm hb (h.map fun i => (i.1.castSucc,i.2)),vertexIntegral]
  apply congrArg (_ * ·)
  rw [integral_single (E := Space H T)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  let y := fun _ : Fin (n+1) => z
  change (Grassmann.coeff ∅) (fibreMap 1 0 H T (Collision.pull (polyDerivForm _ b y))) =
    Grassmann.coeff ∅ (fibreMap 1 0 H T (posEmbed
      (partialJet _ _ b (fun _ => z))))
  rw [← posEmbed_single]
  simp only [polyDerivForm,polyDeriv,support_monomial,one_ne_zero,ite_false,
    Finset.sum_singleton,coeff_monomial,ite_true,one_mul,map_sum,map_smul,partialJet,
    positionWord_castSucc]
  rfl

end HTProof
end
