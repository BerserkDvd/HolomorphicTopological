module

public import HTProof.Universal.DefectCornerVanish

/-!
# The mixed corner formula on connected cuts

Section 7, U7. The frozen clock must be exterior. Integrability on the
quotient permits summation over all connected tight cuts at once.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

def active := d.cuts.filter fun C => d.ω ∉ d.G.edgeSet C ∧
  (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0

theorem mem_active {C : Finset (Fin d.n)} :
    C ∈ d.active ↔ C ∈ d.cuts ∧ d.ω ∉ d.G.edgeSet C ∧
      (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0 := Finset.mem_filter

theorem support {C : Finset (Fin d.n)} (ha : C ∈ d.active) :
    ends d.G (d.G.edgeSet C) = C :=
  ends_of_connected (d.mem_cuts.mp (d.mem_active.mp ha).1).2 (d.mem_active.mp ha).2.2.1

theorem active_of_maximal (hi : d.ω ∉ S) (hm : d.Maximal S) :
    S ∈ d.active.image d.G.edgeSet := by
  have hn : S ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ _)
  obtain ⟨ha,he⟩ := d.cluster_of_block (d.mem_blocks.mpr ⟨hn,hm⟩)
  exact Finset.mem_image.mpr ⟨_,d.mem_active.mpr ⟨d.cuts_include (d.mem_clusters.mpr ha),
    by rw [he]; exact hi,ha.edges,ha.tight⟩,he⟩

def boundary := defect d.faces d.divergence 0 (fun _ => d.L)

include hc

theorem boundary_eq
    (f : ∀ C : Finset (Fin d.n), Density (d.G.edgeSet C))
    (hf : ∀ C ∈ d.active, IntegrableOn (f C) (BoxTrace.cube _ d.L))
    (hl : ∀ C ∈ d.active, d.SliceLimit (d.G.edgeSet C) (f C)) :
    d.boundary = ∑ C ∈ d.active, ∫ τ in BoxTrace.cube _ d.L, f C τ := by
  let A := d.active.image d.G.edgeSet
  let g : ∀ S : Finset (Fin (d.m+1)), Density S := fun S =>
    if hh : S ∈ A ∧ d.G.edgeSet (ends d.G S) = S then
      cast (congrArg Density hh.2) (f (ends d.G S)) else 0
  have hg (C) (ha : C ∈ d.active) : g (d.G.edgeSet C) = f C := by
    have he := d.support ha
    have hx (B : Finset (Fin d.n)) (h : B = C) (hh : d.G.edgeSet B = d.G.edgeSet C) :
        cast (congrArg Density hh) (f B) = f C := by subst B; rfl
    unfold g
    rw [dite_eq_left ⟨Finset.mem_image_of_mem _ ha,congrArg d.G.edgeSet he⟩]
    exact hx _ he (congrArg d.G.edgeSet he)
  have hz (S) (hn : S ∉ A) : g S = 0 := dite_eq_right fun h => hn h.1
  have hi (S) : IntegrableOn (g S) (BoxTrace.cube _ d.L) := by
    by_cases hs : S ∈ A
    · obtain ⟨C,ha,rfl⟩ := Finset.mem_image.mp hs
      rw [hg _ ha]
      exact hf C ha
    · rw [hz _ hs]
      exact integrableOn_zero
  have he : g ∅ = 0 := hz _ fun h => by
    obtain ⟨C,ha,hh⟩ := Finset.mem_image.mp h
    exact (d.mem_active.mp ha).2.2.1.ne_empty hh
  have hF := d.face_integrable hc
  have hD := d.div_integrable hc
  have hv : Valid d.L (0 : Times (d.m+1)) (fun _ => d.L) := fun _ => ⟨le_rfl,d.pos,le_rfl⟩
  refine (eq_total hi (defect_splits hF hD) d.interior_zero he ?_ hv).trans ?_
  · intro x y hxy hs
    refine tendsto_defect hF hD hxy hs ?_
    by_cases hx : zeros x ∈ A
    · have hh (S) (h : S ∈ A) : d.SliceLimit S (g S) := by
        obtain ⟨C,ha,rfl⟩ := Finset.mem_image.mp h
        rw [hg C ha]
        exact hl C ha
      exact d.inner_of_slices hc hxy rfl (hh _ hx)
    · have hn : d.ω ∈ zeros x ∨ ¬d.Maximal (zeros x) := by
        by_cases h : d.ω ∈ zeros x
        · exact Or.inl h
        exact Or.inr fun hm => hx (d.active_of_maximal h hm)
      simpa [hz _ hx,mass] using d.inner_zero hc hxy hn
  · unfold total
    symm
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ A) (fun S _ hn => ?_))
    · refine Finset.sum_bij (fun C _ => d.G.edgeSet C)
        (fun _ ha => Finset.mem_image_of_mem _ ha) ?_ ?_ ?_
      · intro C ha B hb hh
        exact (d.support ha).symm.trans ((congrArg (ends d.G) hh).trans (d.support hb))
      · intro S h
        obtain ⟨C,ha,he⟩ := Finset.mem_image.mp h
        exact ⟨C,ha,he⟩
      · intro C ha
        have hx : zeros (0 : Times (d.m+1)) = Finset.univ := by ext; simp
        simp [mass,hg C ha,hx,BoxTrace.cube]
        rfl
    · simp [hz S hn,mass]

end HTProof.Graph.Defect.Corner
end
