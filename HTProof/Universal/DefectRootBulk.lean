module

public import HTProof.Universal.DefectRootMarked
public import HTProof.Universal.DefectDensity

/-!
# The same canonical volume for the bulk channel

Section 7, U8(d). A cluster with no marked vertex keeps all ambient
position generators at its root. Its integral has the original
single-vertex normalization and the sign of the bulk diagonal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s H T : ℕ} {D : Finset (Fin n)} {G : Graph n m}

def fullTip (v : Fin n) (H T : ℕ) (a : Fin H ⊕ₗ Fin T) : PosDir n H T := toLex (v,a)

theorem fullTip_inj (v : Fin n) : Function.Injective (fullTip v H T) :=
  fun _ _ he => congrArg (fun u : PosDir n H T => (ofLex u).2) he

def fullVolume (v : Fin n) (H T : ℕ) :=
  Grassmann.ext (fullTip v H T) (monomial Finset.univ)

def forgetRoot (D : Finset (Fin n)) (h t r s : ℕ) :
    Root D h t r s ↪ (Fin (h+r) ⊕ₗ Fin (t+s)) :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem forget_onto (hd : D = ∅) : Function.Surjective (forgetRoot D h t r s) :=
  fun i => ⟨⟨i,fun h => ((Finset.not_nonempty_iff_eq_empty.mpr hd) h).elim⟩,rfl⟩

def freeRoot (D : Finset (Fin n)) (m h t r s : ℕ) :=
  (Grassmann.ext (forgetRoot D h t r s)).comp
    ((rootPull D m h t r s).comp (pullForm D m h t r s))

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
