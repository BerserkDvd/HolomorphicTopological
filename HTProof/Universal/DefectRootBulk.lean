module

public import HTProof.Universal.DefectBulkAction
public import HTProof.Universal.DefectDensity
public import HTProof.Universal.DefectRootMarked

/-!
# The standard form of a graph with `τ = 0` in the bulk

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let no vertex of a graph lie on
the defect. If all vertices are at the same point, this point can move in all directions of the
bulk.

* `normalized_bulk`: let `τ = 0` for the whole graph. The form `pulse` is the product of the
  propagators, multiplied by the differential of one Schwinger time and by the factors of a word of
  derivatives. For all edges, words of derivatives, positions and positive Schwinger times it is a
  multiple of `relativeVolume`. The factor is the value of the integrand with the test form
  `fullVolume v`, the volume form of the bulk at the vertex `v`.
* `full_mass`: the value `bulkMass` of this test form is a sign times the power `vertexFactor` of
  `π`.
* `Diagram.canonical_bulk`: the contribution of a set of vertices in the bulk, with `τ = 0` and
  connected induced graph, is the action of the polynomial `bulkPoly` of this graph, for its form
  `relativeVolume` and up to a constant factor.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s H T : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- The differential of the position of the vertex `v` in the direction `a`. -/
def fullTip (v : Fin n) (H T : ℕ) (a : Fin H ⊕ₗ Fin T) : PosDir n H T := toLex (v,a)

/-- The differentials in different directions are different. -/
theorem fullTip_inj (v : Fin n) : Function.Injective (fullTip v H T) :=
  fun _ _ he => congrArg (fun u : PosDir n H T => (ofLex u).2) he

/-- The volume form of the bulk at the vertex `v`: the product of all differentials of its
position. -/
def fullVolume (v : Fin n) (H T : ℕ) :=
  Grassmann.ext (fullTip v H T) (monomial Finset.univ)

/-- A direction of the common point of all vertices, as a direction of the bulk. -/
def forgetRoot (D : Finset (Fin n)) (h t r s : ℕ) :
    Root D h t r s ↪ (Fin (h+r) ⊕ₗ Fin (t+s)) :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- If no vertex lies on the defect, the common point can move in all directions of the bulk. -/
theorem forget_onto (hd : D = ∅) : Function.Surjective (forgetRoot D h t r s) :=
  fun i => ⟨⟨i,fun h => ((Finset.not_nonempty_iff_eq_empty.mpr hd) h).elim⟩,rfl⟩

/-- The pull-back of a constant test form to a common point of all vertices, as a form on the
bulk. -/
def freeRoot (D : Finset (Fin n)) (m h t r s : ℕ) :=
  (Grassmann.ext (forgetRoot D h t r s)).comp
    ((rootPull D m h t r s).comp (pullForm D m h t r s))

/-- If no vertex lies on the defect, the pull-back `freeRoot` of a test form, written with the
differentials of the vertex `v`, is the test form in which the differentials of all positions are
replaced by those of `v`. -/
theorem full_pull (v : Fin n) (hd : D = ∅)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    Grassmann.ext (fullTip v _ _) (freeRoot D m h t r s a) =
      partialPull (fun _ => v) a := by
  have he : (Grassmann.ext (fullTip v _ _)).comp (freeRoot D m h t r s) =
      partialPull (fun _ => v) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change Grassmann.ext (fullTip v _ _) (freeRoot D m h t r s (θ j)) =
      partialPull (fun _ => v) (θ j)
    revert j
    refine Lex.rec ?_
    rintro ⟨w,i⟩
    obtain ⟨b,rfl⟩ := forget_onto (h := h) (t := t) (r := r) (s := s) hd i
    rw [freeRoot,AlgHom.comp_apply,AlgHom.comp_apply,partialPull_θ]
    change Grassmann.ext (fullTip v _ _) (Grassmann.ext (forgetRoot D h t r s)
      (rootPull D m h t r s (pullForm D m h t r s (θ (toLex (w,b.val)))))) = _
    rw [root_kept,ext_θ (forgetRoot D h t r s).injective,ext_θ (fullTip_inj v)]
    rfl
  exact DFunLike.congr_fun he a

/-- **The standard form in the bulk.** If no vertex lies on the defect and `τ = 0`, the forms
`pulse` of the graph are multiples of `relativeVolume`, and the factor is the value of the integrand
with the volume form of the bulk at the vertex `v`. -/
theorem normalized_bulk (hd : D = ∅) (ht : tau D G Finset.univ h t r s = 0)
    (v : Fin n) : Normalized D G (fullVolume v (h+r) (t+s)) (relativeVolume D m h t r s) := by
  have hc : ((h+r)+(t+s))*m + 1 + Fintype.card (Fin (h+r) ⊕ₗ Fin (t+s)) ≤
      Fintype.card (Dir D m h t r s) := by
    refine le_trans ?_ (dir_lower D)
    simp [tau,Graph.tau,loss,edgeList,hd] at ht
    simp only [Fintype.card_lex,Fintype.card_sum,Fintype.card_fin,hd,Finset.compl_empty,
      Finset.card_univ]
    zify
    nlinarith
  intro k u e₀ p₀ hp₀
  refine normalized_relative ht (fullVolume v (h+r) (t+s)) ?_ u e₀ p₀ hp₀
  intro e p hp a
  let z := freeRoot D m h t r s a
  have he : pairing D m a (relativeVolume D m h t r s) = coeff Finset.univ z := by
    rw [relative_pair]
    exact (top_reindex (f := forgetRoot D h t r s) (fun _ _ h => h) (forget_onto hd) _).symm
  have hm : e ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  rw [trace_partial hp ht hm (fun _ => v) (fun _ => .inr ⟨Finset.mem_univ _,Finset.mem_univ _⟩),
    ← full_pull (m := m) v hd,he]
  have hz : z = ∑ I, coeff I z • monomial I := (monomial.sum_repr _).symm
  change traceForm D G e p (Grassmann.ext (fullTip v _ _) z) = _
  conv_lhs => rw [hz]
  rw [map_sum,map_sum,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [map_smul,map_smul,smul_eq_mul]
    rfl
  · intro I _ hi
    rw [map_smul,map_smul,trace_short_of_card (fullTip_inj v) hc e hp I hi,smul_zero]

/-- The value `bulkMass` of the volume form of the bulk at one of `n + 1` vertices is the power
`vertexFactor` of `π`, up to a sign. The sign is that of moving the differentials of one position
past those of `n` relative positions. -/
theorem full_mass (v : Fin (n+1)) :
    bulkMass (fullVolume v H T) =
      (-1 : ℂ)^((H+T)*((H+T)*n)) * vertexFactor H := by
  let b := fullVolume v H T
  let L := (coeff (∅ : Finset (Fin 0))) ∘ₗ fibreMap 1 0 H T ∘ₗ
    (Collision.pull (n := n)).toLinearMap
  have hu : (∑ I, diagonalVolume I * coeff I b) = (-1 : ℂ)^((H+T)*((H+T)*n)) * L b := by
    have hz : b = ∑ I, coeff I b • monomial I := (monomial.sum_repr _).symm
    conv_rhs => rw [hz,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [diagonalVolume,map_smul,smul_eq_mul]
    simp only [L,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    ring
  have he : Collision.pull.comp (Grassmann.ext (fullTip v H T)) =
      Grassmann.ext (singleDir H T) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    change Collision.pull (Grassmann.ext (fullTip v H T) (θ i)) =
      Grassmann.ext (singleDir H T) (θ i)
    rw [ext_θ (fullTip_inj v),Collision.pull_θ,ext_θ (singleDir H T).injective]
    rfl
  rw [bulkMass,hu]
  change _ * coeff ∅ (fibreMap 1 0 H T ((Collision.pull.comp
    (Grassmann.ext (fullTip v H T))) (monomial Finset.univ))) = _
  rw [he,show (∅ : Finset (Fin 0)) = Finset.univ from Finset.univ_eq_empty.symm,
    full_coeff,single_top]
  simp [coeff,vertexFactor]

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- **The contribution of a set `C` of vertices in the bulk**, with `τ(Γ[C]) = 0` and connected
induced graph, is the action of the polynomial `bulkPoly` of the induced graph on the integrand of
the edges outside `C`, for the form `relativeVolume` of the induced graph and up to a constant
factor. -/
theorem canonical_bulk (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
    (hg : (d.G.induced C).Connected) (hd : innerMarks d.D C = ∅)
    (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion C τ = d.relativeFactor C * (bulkMass (fullVolume O.v (h+r) (t+s)) *
      exteriorAction d.D d.G C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ O volume
        (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  have hn := Finset.card_pos.mp (Nat.zero_le O.v.val |>.trans_lt O.v.isLt)
  exact d.insertion_bulk C hc ht hn hg hd O ho _ _
    (normalized_bulk hd (by rwa [tau_inner,liftSet_top]) O.v) τ hτ

end Diagram
end HTProof.Graph.Defect
end
