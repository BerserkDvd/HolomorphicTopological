module

public import HTProof.Universal.IntrinsicFlux
public import HTProof.Universal.DefectDivergence

/-!
# Ambient one-forms for a mixed graph

Section 7, U1. Drop the normal differentials of each intrinsic
edge. For the scalar part we can keep the full ambient Gaussian:
on the confined locus its normal exponent and first derivative
both vanish. Its constant normalization is adjusted separately.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}

def block (h t r s : ℕ) (e : Fin m) :
    List (Form (X n m h t r s) (J n m h t r s)) :=
  let F := graphFrame n m (h+r) (t+s)
  if e ∈ E then formsAlong F ((along h t r s).comp (G.edgeMap e))
  else formsAlong F (G.edgeMap e)

def blocks (h t r s : ℕ) := (List.ofFn (block G E h t r s)).flatten

theorem block_sub (e : Fin m) :
    block G E h t r s e ⊆ formsAlong (graphFrame n m (h+r) (t+s)) (G.edgeMap e) := by
  intro u hu
  simp only [block] at hu
  split at hu
  · rcases List.mem_append.mp hu with hy|hs
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨Fin.castAdd r i,rfl⟩)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨Fin.castAdd s i,rfl⟩)
  · exact hu

theorem poly : Form.PolyCoeff (posTimes m) (blocks G E h t r s).prod := by
  refine Form.PolyCoeff.list_prod _ fun u hu => ?_
  obtain ⟨l,hl,hul⟩ := List.mem_flatten.mp hu
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hl
  exact polyCoeff_formsAlong (G.edgeMap e) e (fun _ => rfl) u (block_sub G E e hul)

variable {p : X n m h t r s}
def spanAt (p : X n m h t r s) :=
  Submodule.span ℂ {b | ∃ u ∈ blocks G E h t r s, b = u p}

theorem in_span {e : Fin m} {u : Form (X n m h t r s) (J n m h t r s)}
    (hu : u ∈ block G E h t r s e) : u p ∈ spanAt G E p :=
  Submodule.subset_span ⟨u,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨e,rfl⟩,hu⟩,rfl⟩

theorem has_y (e : Fin m) (a : Fin (h+r)) (ha : e ∈ E → a.val < h) :
    Form.d (graphFrame n m (h+r) (t+s))
      (Form.ofFun fun p => yCoord a (G.edgeMap e p)) p ∈ spanAt G E p := by
  apply in_span G E (e := e)
  simp only [block]
  split
  · rename_i he
    have hh : a = Fin.castAdd r ⟨a.val,ha he⟩ := rfl
    rw [hh]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨a,rfl⟩)

theorem has_s (e : Fin m) (b : Fin (t+s)) (hb : e ∈ E → b.val < t) :
    Form.d (graphFrame n m (h+r) (t+s))
      (Form.ofFun fun p => sCoord b (G.edgeMap e p)) p ∈ spanAt G E p := by
  apply in_span G E (e := e)
  simp only [block]
  split
  · rename_i he
    have hh : b = Fin.castAdd s ⟨b.val,hb he⟩ := rfl
    rw [hh]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨b,rfl⟩)

end HTProof.Graph.Defect.Intrinsic
end
