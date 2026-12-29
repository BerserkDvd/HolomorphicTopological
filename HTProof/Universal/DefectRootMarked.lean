module

public import HTProof.Universal.DefectMarkedAction
public import HTProof.Universal.DefectRoot

/-!
# The standard form of a graph with `τ = 0` and a vertex on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let the vertex `v` of a graph
lie on the defect, and let `τ = 0` for the whole graph. The form `pulse` is the product of the
restricted propagators, multiplied by the differential of one Schwinger time and by the factors of a
word of derivatives. By `normalized_marked` it is, for all edges, words of derivatives, positions
and positive Schwinger times, a multiple of the form `relativeVolume`. The factor is the value of
the integrand with the volume form of the defect at `v` as test form. It is not assumed that one of
these values is different from zero. The form `relativeVolume` depends only on the numbers of
vertices and edges and on the vertices on the defect.

So in the formula for the contribution of a set `C` of vertices with `τ(Γ[C]) = 0`, which contains a
vertex on the defect, one can take this form of the graph induced on `C`
(`Diagram.canonical_marked`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- A criterion for `Normalized`, if `τ = 0`. Let the value of the integrand with every constant
test form `a` be its value with the test form `b` times the pairing of `a` with `relativeVolume`.
Then the forms `pulse` of the graph are multiples of `relativeVolume`, and the factor is the value
with `b`. -/
theorem normalized_relative (ht : tau D G Finset.univ h t r s = 0)
    (b : Grassmann (PosDir n (h+r) (t+s)))
    (hb : ∀ e (p : X n m h t r s), (∀ i, 0 < p.2 i) →
      ∀ a, traceForm D G e p a =
        pairing D m a (relativeVolume D m h t r s) * traceForm D G e p b) :
    Normalized D G b (relativeVolume D m h t r s) := by
  intro k u e p hp
  have hm (i : Fin m) : i ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨a,ha⟩ := pos_detect D hn (fun i => by
    rw [mul_sub,pulse,mul_smul_comm,internal_time hp ht (hm e) 0 (hm i),smul_zero,
      mul_smul_comm,relative_clock D,smul_zero,sub_self])
  change pairing D m a (_ - _) ≠ 0 at ha
  apply ha
  rw [map_sub,pairing_pulse,map_smul,smul_eq_mul,hb e p hp a]
  ring

/-- A direction along the defect, as a direction of the common point of all vertices. -/
def tangentRoot (D : Finset (Fin n)) (h t r s : ℕ) :
    (Fin h ⊕ₗ Fin t) ↪ Root D h t r s where
  toFun i := ⟨tangent h t r s (ofLex i),fun _ _ => complementary _ _⟩
  inj' := fun _ _ he => ofLex.injective ((tangent h t r s).injective (congrArg Subtype.val he))

/-- The inclusion `tangentRoot` preserves the order of the directions. -/
theorem tangentRoot_mono : StrictMono (tangentRoot D h t r s) := by
  intro a b hab
  cases hab with
  | inl h => exact Sum.Lex.inl h
  | inr h => exact Sum.Lex.inr h
  | sep => exact Sum.Lex.sep _ _

/-- If some vertex lies on the defect, the common point can move only along the defect. -/
theorem tangentRoot_onto (hd : D.Nonempty) : Function.Surjective (tangentRoot D h t r s) := by
  intro j
  rcases split_dir j.val with ⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨toLex i,Subtype.ext hi⟩
  · exact (j.prop hd i hi.symm).elim

/-- The pull-back to the common point maps the differential of the position of a vertex to that of
the common point, for every direction of the common point. -/
theorem root_kept (v : Fin n) (i : Root D h t r s) :
    rootPull D m h t r s (pullForm D m h t r s (θ (toLex (v,i.val)))) = θ i := by
  rw [root_position,θ]
  congr 1
  funext j
  change (Pi.single i.val 1 : (Fin (h+r) ⊕ₗ Fin (t+s)) → ℂ) j.val = _
  have he : j.val = i.val ↔ j = i := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [Pi.single_apply,he]

/-- If some vertex lies on the defect, the pull-back of a test form to the common point is its
pull-back `tangentPull` to a point of the defect. -/
theorem root_marked_pull (hd : D.Nonempty) (a : Grassmann (PosDir n (h+r) (t+s))) :
    rootPull D m h t r s (pullForm D m h t r s a) =
      Grassmann.ext (tangentRoot D h t r s) (tangentPull n h t r s a) := by
  have he : (rootPull D m h t r s).comp (pullForm D m h t r s) =
      (Grassmann.ext (tangentRoot D h t r s)).comp (tangentPull n h t r s) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change rootPull D m h t r s (pullForm D m h t r s (θ j)) =
      Grassmann.ext (tangentRoot D h t r s) (tangentPull n h t r s (θ j))
    revert j
    refine Lex.rec ?_
    rintro ⟨v,i⟩
    rcases split_dir i with ⟨b,rfl⟩|⟨b,rfl⟩
    · change _ = Grassmann.ext (tangentRoot D h t r s)
        (tangentPull n h t r s (θ (tip v h t r s (toLex b))))
      rw [tangentPull_tip,ext_θ (tangentRoot D h t r s).injective]
      exact root_kept v (tangentRoot D h t r s (toLex b))
    · rw [tangentPull_normal,map_zero,root_position,root_normal D hd,map_zero]
  exact DFunLike.congr_fun he a

/-- **The standard form of a graph with `τ = 0` and the vertex `v` on the defect.** The forms
`pulse` are multiples of `relativeVolume`, and the factor is the value of the integrand with the
volume form of the defect at `v`. -/
theorem normalized_marked {v : Fin n} (hv : v ∈ D) (ht : tau D G Finset.univ h t r s = 0) :
    Normalized D G (rootVolume v h t r s) (relativeVolume D m h t r s) := by
  refine normalized_relative ht _ fun e p hp a => ?_
  rw [relative_pair,root_marked_pull ⟨v,hv⟩,top_reindex tangentRoot_mono (tangentRoot_onto ⟨v,hv⟩)]
  exact trace_scalar hv ht e hp a

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- **The contribution of a set `C` which contains a vertex on the defect**, with `τ(Γ[C]) = 0` and
connected induced graph, is the action of the polynomial `mixedPoly` of the induced graph on the
integrand of the edges outside `C`, for the form `relativeVolume` of the induced graph and up to the
factor `relativeFactor`. -/
theorem canonical_marked (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
    (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion C τ = d.relativeFactor C *
      exteriorAction d.D d.G C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ
        (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get
          t hg ⟨v,hv⟩ hc) := by
  exact d.insertion_marked C hc hg hv _ (normalized_marked hv (by
    rwa [tau_inner,liftSet_top])) τ hτ ht

end Diagram
end HTProof.Graph.Defect
end
