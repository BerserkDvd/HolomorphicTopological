module

public import HTProof.Fields.SelectedMatching
public import HTProof.Fields.SurvivorJets

/-!
# The two types of letters left after an inner contraction

Layer F, statement F1. The letters from the marked block which
survive are exactly the free letters of the selected pairing.
Every exterior letter survives, in its original order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n k l H : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner w hB))

theorem section_unused (j) :
    sectionLabel w B j ∈ unused (includeMatching q).val ↔ j ∈ unused q := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and,
    includeMatching, Finset.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun _ => not_congr (ends_embed _ e j)

theorem exterior_unused (j) :
    sectionLabel w Bᶜ j ∈ unused (includeMatching q).val := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e he hj => ?_⟩
  have h := (includeMatching q).prop e he
  have hv := Finset.mem_compl.mp (section_mem w Bᶜ j)
  rw [ends,Finset.mem_insert,Finset.mem_singleton] at hj
  exact hj.elim (fun h' => hv (h'.symm ▸ h.1)) (fun h' => hv (h'.symm ▸ h.2))

def locate (p : Matching w) (j : Fin l) (hj : j ∈ unused p) :=
  ((unused p).orderIsoOfFin rfl).symm ⟨j,hj⟩

theorem locate_apply (p : Matching w) (j : Fin l) (hj : j ∈ unused p) :
    freeLabel p (locate p j hj) = j :=
  congrArg Subtype.val (((unused p).orderIsoOfFin rfl).apply_symm_apply ⟨j,hj⟩)

def selectedFree : Fin (unused q).card ↪o Fin (unused (includeMatching q).val).card :=
  OrderEmbedding.ofStrictMono (fun i =>
    locate _ _ ((section_unused q _).mpr (freeLabel_mem q i))) (by
      intro i j hij
      apply (freeLabel (includeMatching q).val).lt_iff_lt.mp
      rw [locate_apply,locate_apply]
      exact (sectionLabel w B).strictMono ((freeLabel q).strictMono hij))

theorem selectedFree_apply (i) :
    freeLabel (includeMatching q).val (selectedFree q i) =
      sectionLabel w B (freeLabel q i) := locate_apply _ _ _

def exteriorFree : Fin (sectionSet w Bᶜ).card ↪o Fin (unused (includeMatching q).val).card :=
  OrderEmbedding.ofStrictMono (fun i => locate _ _ (exterior_unused q i)) (by
    intro i j hij
    apply (freeLabel (includeMatching q).val).lt_iff_lt.mp
    rw [locate_apply,locate_apply]
    exact (sectionLabel w Bᶜ).strictMono hij)

theorem exteriorFree_apply (i) :
    freeLabel (includeMatching q).val (exteriorFree q i) =
      sectionLabel w Bᶜ i := locate_apply _ _ _

theorem selected_owner (i) : freeOwner (includeMatching q).val (selectedFree q i) =
    B.orderEmbOfFin rfl (Fin.cast hB.symm (freeOwner q i)) := by
  simp only [freeOwner, Function.comp_apply, selectedFree_apply,section_owner]

theorem selected_range (i) :
    i ∈ Set.range (selectedFree q) ↔ freeOwner (includeMatching q).val i ∈ B := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [selected_owner]
    exact B.orderEmbOfFin_mem rfl _
  · intro hi
    obtain ⟨j,hj⟩ := section_surj w B hi
    have hu := freeLabel_mem (includeMatching q).val i
    rw [← hj,section_unused] at hu
    obtain ⟨a,rfl⟩ := freeLabel_surj q hu
    exact ⟨a,(freeLabel _).injective ((selectedFree_apply q a).trans hj)⟩

theorem selected_slots (j) :
    places (includeMatching q).val (sectionLabel w B j) =
      along (include_card q).symm (selectedFree q) (places q j) := by
  apply (places (includeMatching q).val).symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨i,rfl⟩ := (places q).symm.surjective j
  rw [Equiv.apply_symm_apply]
  rcases i with i|i|i
  · exact (congrArg (fun e : Edge l => (ofLex e).1) (include_label q i)).symm
  · exact (congrArg (fun e : Edge l => (ofLex e).2) (include_label q i)).symm
  · exact (selectedFree_apply q i).symm

theorem exterior_slots (j) :
    places (includeMatching q).val (sectionLabel w Bᶜ j) = .inr (.inr (exteriorFree q j)) := by
  apply (places (includeMatching q).val).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (exteriorFree_apply q j).symm

/-- Place a polynomial on the inner letters and an independent one on
all exterior letters. -/
def together (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1)))
    (P : Jets (Fin (sectionSet w B).card) H) (Q : Jets (Fin (sectionSet w Bᶜ).card) H) :
    Jets (Fin l) H :=
  rename (Prod.map (sectionLabel w Bᶜ) id) Q * rename (Prod.map (sectionLabel w B) id) P

/-- Insert the polynomial on the free inner letters, leaving all
exterior derivatives untouched. -/
def substituteOutput (R : Jets (Fin (unused q).card) H)
    (Q : Jets (Fin (sectionSet w Bᶜ).card) H) :
    Jets (Fin (unused (includeMatching q).val).card) H :=
  rename (Prod.map (exteriorFree q) id) Q * rename (Prod.map (selectedFree q) id) R

theorem firstJet_together (T : ℕ) (P : Jets (Fin (sectionSet w B).card) H)
    (Q : Jets (Fin (sectionSet w Bᶜ).card) H) :
    firstJet B (includeMatching q) T (together w B P Q) =
      substituteOutput q (wickJet q T P) Q := by
  let x := includeMatching q
  have hin : arrange x.val (rename (Prod.map (sectionLabel w B) id) P) =
      rename (Prod.map (along (include_card q).symm (selectedFree q)) id) (arrange q P) := by
    rw [arrange, arrange, rename_rename, rename_rename]
    congr 2
    funext ⟨j,a⟩
    exact congrArg (fun z => (z,a)) (selected_slots q j)
  have hout : arrange x.val (rename (Prod.map (sectionLabel w Bᶜ) id) Q) =
      rename (fun i => (Sum.inr (Sum.inr i.1), i.2))
        (rename (Prod.map (exteriorFree q) id) Q) := by
    rw [arrange,rename_rename,rename_rename]
    congr 2
    funext ⟨j,a⟩
    exact congrArg (fun z => (z,a)) (exterior_slots q j)
  have hoff (i) (hi : i ∉ Set.range (selectedFree q).toEmbedding) :
      freeOwner x.val i ∉ Set.range (B.orderEmbOfFin rfl).toEmbedding := by
    rintro ⟨j,hj⟩
    apply hi
    apply (selected_range q i).mpr
    exact hj ▸ B.orderEmbOfFin_mem rfl j
  rw [firstJet,together,map_mul,hin,hout,onBlock_free,substituteOutput]
  exact congrArg (_ * ·) (onBlock_extend (graph q) (insideGraph B x)
    (B.orderEmbOfFin rfl).toEmbedding (freeOwner q) (freeOwner x.val)
    hB.symm (include_card q).symm (selectedFree q).toEmbedding
    (include_src q) (include_tgt q) (selected_owner q) hoff T (arrange q P))

end HTProof.Pairing
end
