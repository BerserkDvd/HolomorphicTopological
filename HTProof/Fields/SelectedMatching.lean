module

public import HTProof.Fields.SurvivorMatching

/-!
# Restricting the inputs of the inner operation

Layer F, statement F1. Enumerate only the vertices in the chosen
block and the letters they own. Every pairing of these inputs gives
one and only one inner matching in the full list.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n k l : ℕ} (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1)))

def sectionSet := Finset.univ.filter fun i => w i ∈ B

def sectionLabel := (sectionSet w B).orderEmbOfFin rfl

theorem section_mem (i) : w (sectionLabel w B i) ∈ B :=
  (Finset.mem_filter.mp ((sectionSet w B).orderEmbOfFin_mem rfl i)).2

theorem section_surj {i} (hi : w i ∈ B) : ∃ j, sectionLabel w B j = i := by
  obtain ⟨j,hj⟩ := ((sectionSet w B).orderIsoOfFin rfl).surjective
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨j,congrArg Subtype.val hj⟩

variable {B} (hB : B.card = k+1)

def sectionOwner (hB : B.card = k+1) (j : Fin (sectionSet w B).card) : Fin (k+1) :=
  (B.orderIsoOfFin hB).symm ⟨w (sectionLabel w B j), section_mem w B j⟩

theorem section_owner (j) :
    B.orderEmbOfFin rfl (Fin.cast hB.symm (sectionOwner w hB j)) = w (sectionLabel w B j) := by
  have he : (fun i => B.orderEmbOfFin rfl (Fin.cast hB.symm i)) = B.orderEmbOfFin hB :=
    Finset.orderEmbOfFin_unique hB (fun _ => B.orderEmbOfFin_mem rfl _)
      ((B.orderEmbOfFin rfl).strictMono.comp (Fin.castOrderIso hB.symm).strictMono)
  exact (congrFun he _).trans (congrArg Subtype.val ((B.orderIsoOfFin hB).apply_symm_apply
    ⟨_,section_mem w B j⟩))

theorem section_mono (hw : Monotone w) : Monotone (sectionOwner w hB) :=
  fun _ _ h => (B.orderIsoOfFin hB).symm.monotone (show _ ≤ _ from hw ((sectionLabel w B).monotone h))

theorem section_legal (s : Finset (Edge (sectionSet w B).card)) :
    Legal w (s.map (embedEdge (sectionLabel w B)).toEmbedding) ↔ Legal (sectionOwner w hB) s := by
  rw [legal_embed]
  have he (i j) : sectionOwner w hB i = sectionOwner w hB j ↔
      (w ∘ sectionLabel w B) i = (w ∘ sectionLabel w B) j := by
    simp [sectionOwner,Subtype.ext_iff]
  exact ⟨fun h => ⟨h.ordered,fun e he' h' => h.separate _ he' ((he _ _).mp h'), h.unique⟩,
    fun h => ⟨h.ordered,fun e he' h' => h.separate _ he' ((he _ _).mpr h'),h.unique⟩⟩

variable {w hB} (q : Matching (sectionOwner w hB))

def includeMatching : Inside w B := by
  refine ⟨⟨_, (section_legal w hB q.val).mpr q.prop⟩,?_⟩
  intro e he
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
  exact ⟨section_mem w B (ofLex a).1,section_mem w B (ofLex a).2⟩

theorem include_card : (includeMatching q).val.val.card = q.val.card := Finset.card_map _

variable (w hB) in
theorem include_bijective : Function.Bijective (includeMatching (w := w) (hB := hB)) := by
  constructor
  · intro a b hab
    exact Subtype.ext (Finset.map_injective (embedEdge (sectionLabel w B)).toEmbedding
      (congrArg (fun x : Inside w B => x.val.val) hab))
  intro x
  let u := (embedEdge (sectionLabel w B)).toEmbedding
  let s := x.val.val.preimage u u.injective.injOn
  have he : s.map u = x.val.val := by
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Finset.mem_preimage.mp hj
    intro h
    obtain ⟨i,hi⟩ := section_surj w B (x.prop e h).1
    obtain ⟨j,hj⟩ := section_surj w B (x.prop e h).2
    have hx : u (toLex (i,j)) = e := by
      change toLex (sectionLabel w B i,sectionLabel w B j) = e
      rw [hi,hj]; rfl
    exact ⟨_,Finset.mem_preimage.mpr (hx.symm ▸ h),hx⟩
  have hl : Legal w (s.map u) := he.symm ▸ x.val.prop
  exact ⟨⟨s,(section_legal w hB _).mp hl⟩,Subtype.ext (Subtype.ext he)⟩

variable (w hB) in
def sectionEquiv : Matching (sectionOwner w hB) ≃ Inside w B :=
  Equiv.ofBijective _ (include_bijective w hB)

theorem include_label (i : Fin q.val.card) :
    label (includeMatching q).val (Fin.cast (include_card q).symm i) =
      embedEdge (sectionLabel w B) (label q i) := by
  let f := fun j => label (includeMatching q).val (Fin.cast (include_card q).symm j)
  let g := fun j => embedEdge (sectionLabel w B) (label q j)
  have hf := Finset.orderEmbOfFin_unique (include_card q)
    (f := f) (fun _ => label_mem _ _)
      ((label _).strictMono.comp (Fin.castOrderIso (include_card q).symm).strictMono)
  have hg := Finset.orderEmbOfFin_unique (include_card q)
    (f := g) (fun j => Finset.mem_map.mpr ⟨_,label_mem q j,rfl⟩)
    ((embedEdge (sectionLabel w B)).strictMono.comp (label q).strictMono)
  exact congrFun (hf.trans hg.symm) i

theorem include_src (i) :
    (insideGraph B (includeMatching q)).src (Fin.cast (include_card q).symm i) =
      Fin.cast hB.symm ((graph q).src i) := by
  apply (B.orderEmbOfFin rfl).injective
  change ((innerVertex B) ((innerVertex B).symm _)).val =
    B.orderEmbOfFin rfl (Fin.cast hB.symm (sectionOwner w hB (ofLex (label q i)).1))
  rw [OrderIso.apply_symm_apply,section_owner]
  exact congrArg (fun e : Edge l => w (ofLex e).1) (include_label q i)

theorem include_tgt (i) :
    (insideGraph B (includeMatching q)).tgt (Fin.cast (include_card q).symm i) =
      Fin.cast hB.symm ((graph q).tgt i) := by
  apply (B.orderEmbOfFin rfl).injective
  change ((innerVertex B) ((innerVertex B).symm _)).val =
    B.orderEmbOfFin rfl (Fin.cast hB.symm (sectionOwner w hB (ofLex (label q i)).2))
  rw [OrderIso.apply_symm_apply,section_owner]
  exact congrArg (fun e : Edge l => w (ofLex e).2) (include_label q i)

end HTProof.Pairing
end
