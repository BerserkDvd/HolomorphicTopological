module

public import HTProof.Fields.WordFibres
public import HTProof.Fields.MarkedDegrees

/-!
# Reading the words at a cut

Layers F and D, statements F1 and D1. Restricting the concatenated
letter list to a set of vertices recovers their original words.
Outside that set, every letter survives the first matching.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.JetWord

open Graph Koszul
open scoped Classical

variable {ι : Type} {n k l H : ℕ} {w : Fin l → Fin (n+1)}
  {a : Fin l → ι} {u : Fin l → MvPolynomial (Fin H) ℂ} {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))

theorem section_at (hB : B.card = k+1) (i : Fin (k+1)) (j : Fin (sectionSet w B).card) :
    sectionOwner w hB j = i ↔ w (sectionLabel w B j) = B.orderEmbOfFin hB i := by
  rw [sectionOwner,OrderIso.symm_apply_eq,Subtype.ext_iff]
  rfl

theorem reads_section (hB : B.card = k+1) (i : Fin (k+1)) {y : JetWord ι H}
    (hr : Reads w a u (B.orderEmbOfFin hB i) y) :
    Reads (sectionOwner w hB) (a ∘ sectionLabel w B) (u ∘ sectionLabel w B) i y := by
  obtain ⟨f,hf,hw,ha,hu,hs⟩ := hr
  have hm (j) : w (f j) ∈ B := by rw [hw]; exact B.orderEmbOfFin_mem hB _
  choose g hg using fun j => section_surj w B (hm j)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro j j' hj
    exact (sectionLabel w B).lt_iff_lt.mp (by rw [hg,hg]; exact hf hj)
  · intro j
    rw [section_at,hg,hw]
  · simp [hg,ha]
  · simp [hg,hu]
  · intro j hj
    obtain ⟨k,hk⟩ := hs _ ((section_at hB i j).mp hj)
    exact ⟨k,(sectionLabel w B).injective ((hg k).trans hk)⟩

theorem next_at (i : Fin Bᶜ.card) (j) :
    nextOwner q j = i.castSucc ↔ w (freeLabel (includeMatching q).val j) =
      Bᶜ.orderEmbOfFin rfl i := by
  rw [nextOwner,Function.comp_apply,← collapse_outer B i,collapse_eq]
  change _ ∨ _ ↔ _ = (outerVertex B i).val
  simp [Finset.mem_compl.mp (outerVertex B i).prop,freeOwner]

theorem exterior_range (i) :
    i ∈ Set.range (exteriorFree q) ↔ freeOwner (includeMatching q).val i ∉ B := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [freeOwner,Function.comp_apply,exteriorFree_apply]
    exact Finset.mem_compl.mp (section_mem w Bᶜ j)
  · intro hi
    obtain ⟨j,hj⟩ := section_surj w Bᶜ (Finset.mem_compl.mpr hi)
    exact ⟨j,(freeLabel _).injective ((exteriorFree_apply q j).trans hj)⟩

theorem reads_exterior (i : Fin Bᶜ.card) {y : JetWord ι H}
    (hr : Reads w a u (Bᶜ.orderEmbOfFin rfl i) y)
    (v : Fin (unused (includeMatching q).val).card → MvPolynomial (Fin H) ℂ)
    (hv : ∀ j, v (exteriorFree q j) = u (sectionLabel w Bᶜ j)) :
    Reads (nextOwner q) (nextLabels q a) v i.castSucc y := by
  obtain ⟨f,hf,hw,ha,hu,hs⟩ := hr
  have hm (j) : w (f j) ∈ Bᶜ := by rw [hw]; exact Bᶜ.orderEmbOfFin_mem rfl _
  choose g hg using fun j => section_surj w Bᶜ (hm j)
  refine ⟨exteriorFree q ∘ g,?_,?_,?_,?_,?_⟩
  · intro j j' hj
    apply (exteriorFree q).strictMono
    exact (sectionLabel w Bᶜ).lt_iff_lt.mp (by rw [hg,hg]; exact hf hj)
  · intro j
    rw [next_at,Function.comp_apply,exteriorFree_apply,hg,hw]
  · simp [nextLabels,exteriorFree_apply,hg,ha]
  · simp [hv,hg,hu]
  · intro j hj
    obtain ⟨k,hk⟩ := hs _ ((next_at q i j).mp hj)
    exact ⟨k,(freeLabel _).injective ((exteriorFree_apply q (g k)).trans ((hg k).trans hk))⟩

end HTProof.Pairing.Operator.JetWord
end
