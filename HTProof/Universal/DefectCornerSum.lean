module

public import HTProof.Universal.DefectCornerVanish
public import HTProof.Universal.DefectCuts

/-!
# Stokes' theorem on an upper face as a sum over subgraphs

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). For a `Corner`, let `boundary` be
the flux through the upper faces of the cube `(0, L]^(m+1)` minus the integral of the divergence,
for the fluxes on the face `{t_ω = L}`. It is equal to the contributions of the lower faces.

The sets of vertices which contribute are taken from `active`: the proper sets `C` for which `Γ[C]`
is connected, has an edge but not the edge `ω`, and satisfies `τ(Γ[C]) = 0`. Suppose that for each
of them the limit at fixed times of the other edges is known and is integrable. Then `boundary` is
the sum of the integrals of these limits (`boundary_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

/-- The proper sets `C` of vertices with connected `Γ[C]`, such that `Γ[C]` has an edge, `ω` is not
an edge of `Γ[C]`, and `τ(Γ[C]) = 0`. -/
def active := d.cuts.filter fun C => d.ω ∉ d.G.edgeSet C ∧
  (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0

/-- A set `C` of vertices belongs to `active` if and only if it belongs to `cuts`, `ω` is not an
edge of `Γ[C]`, `Γ[C]` has an edge, and `τ(Γ[C]) = 0`. -/
theorem mem_active {C : Finset (Fin d.n)} :
    C ∈ d.active ↔ C ∈ d.cuts ∧ d.ω ∉ d.G.edgeSet C ∧
      (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0 := Finset.mem_filter

/-- Every vertex of a set in `active` is an end of an edge of its induced graph. -/
theorem support {C : Finset (Fin d.n)} (ha : C ∈ d.active) :
    ends d.G (d.G.edgeSet C) = C :=
  ends_of_connected (d.mem_cuts.mp (d.mem_active.mp ha).1).2 (d.mem_active.mp ha).2.2.1

/-- A maximal tight set of edges without `ω` is the set of edges of `Γ[C]` for a set `C` in
`active`. -/
theorem active_of_maximal (hi : d.ω ∉ S) (hm : d.Maximal S) :
    S ∈ d.active.image d.G.edgeSet := by
  have hn : S ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ _)
  obtain ⟨ha,he⟩ := d.cluster_of_block (d.mem_blocks.mpr ⟨hn,hm⟩)
  exact Finset.mem_image.mpr ⟨_,d.mem_active.mpr ⟨d.cuts_include (d.mem_clusters.mpr ha),
    by rw [he]; exact hi,ha.edges,ha.tight⟩,he⟩

/-- The flux through the upper faces of the cube `(0, L]^(m+1)` minus the integral of the
divergence, for the fluxes on the face `{t_ω = L}`. -/
def boundary := defect d.faces d.divergence 0 (fun _ => d.L)

include hc

/-- **The boundary term as a sum over subgraphs**: it is the sum over the sets `C` in `active` of
the integrals of the limits `f C` over the times of the edges outside `Γ[C]`. The time of `ω` is one
of these times, as a variable which is not used. -/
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
