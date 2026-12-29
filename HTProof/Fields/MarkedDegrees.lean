module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.OutputParity

/-!
# Degrees of the words in the two brackets

Layer F, statement F1. Read the numbers of odd fields from the
restricted word and from the exterior words after collapse. These
counts let the symmetry theorem apply to both operations.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n k l H T : ℕ} {ι : Type} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB)) (odd : ι → Bool)
  (a : Fin l → ι)

def nextLabels := a ∘ freeLabel (includeMatching q).val

def remainingDegree := (oddPlaces odd (a ∘ sectionLabel w B ∘ freeLabel q)).card

theorem section_count (hB : B.card = k+1) :
    count (oddPlaces odd (a ∘ sectionLabel w B)) (sectionOwner w hB) =
      count (oddPlaces odd a) w ∘ B.orderEmbOfFin hB := by
  funext v
  have he (i) : sectionOwner w hB i = v ↔ w (sectionLabel w B i) = B.orderEmbOfFin hB v := by
    rw [sectionOwner,OrderIso.symm_apply_eq,Subtype.ext_iff]
    rfl
  unfold count
  simp only [Function.comp_apply]
  refine Finset.card_bij (fun i _ => sectionLabel w B i) ?_ ?_ ?_
  · intro i hi
    simpa [oddPlaces,he] using hi
  · exact fun _ _ _ _ h => (sectionLabel w B).injective h
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    obtain ⟨i,rfl⟩ := section_surj w B (h.symm ▸ B.orderEmbOfFin_mem hB v)
    exact ⟨i,by simpa [oddPlaces,he] using hj,rfl⟩

theorem odd_mem (i : Fin l) : i ∈ oddPlaces odd a ↔ odd (a i) = true := by simp [oddPlaces]

theorem next_count :
    count (oddPlaces odd (nextLabels q a)) (nextOwner q) =
      finalWord (count (oddPlaces odd a) w ∘ Bᶜ.orderEmbOfFin rfl) (remainingDegree q odd a) := by
  funext v
  refine Fin.lastCases ?_ (fun j => ?_) v
  · rw [finalWord,Fin.snoc_last,remainingDegree,count]
    symm
    refine Finset.card_bij (fun i _ => selectedFree q i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter,nextOwner,Function.comp_apply,collapse_last,← selected_range]
      exact ⟨by simpa only [odd_mem,nextLabels,Finset.mem_filter,Function.comp_apply,selectedFree_apply] using hi,⟨i,rfl⟩⟩
    · exact fun _ _ _ _ h => (selectedFree q).injective h
    · intro i hi
      obtain ⟨ho,hv⟩ := Finset.mem_filter.mp hi
      rw [nextOwner,Function.comp_apply,collapse_last,← selected_range] at hv
      obtain ⟨i,rfl⟩ := hv
      exact ⟨i,by simpa only [odd_mem,nextLabels,Finset.mem_filter,Function.comp_apply,selectedFree_apply] using ho,rfl⟩
  · have he (i) : nextOwner q i = j.castSucc ↔
        w (freeLabel (includeMatching q).val i) = (outerVertex B j).val := by
      rw [nextOwner,Function.comp_apply,← collapse_outer B j,collapse_eq]
      simp [Finset.mem_compl.mp (outerVertex B j).prop,freeOwner]
    rw [finalWord,Fin.snoc_castSucc,Function.comp_apply,count,count]
    change _ = ((oddPlaces odd a).filter (fun i => w i = (outerVertex B j).val)).card
    refine Finset.card_bij (fun i _ => freeLabel (includeMatching q).val i) ?_ ?_ ?_
    · intro i hi
      simpa only [odd_mem,nextLabels,Finset.mem_filter,Function.comp_apply,he] using hi
    · exact fun _ _ _ _ h => (freeLabel _).injective h
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      obtain ⟨x,rfl⟩ := section_surj w Bᶜ (h.symm ▸ (outerVertex B j).prop)
      refine ⟨exteriorFree q x,?_,exteriorFree_apply q x⟩
      simpa only [odd_mem,nextLabels,Finset.mem_filter,Function.comp_apply,he,exteriorFree_apply] using hi

theorem next_total (G : Operator.PairingData ι H T) (t : Fin (n+1) → ℕ)
    (P : Jets (Fin (sectionSet w B).card) H) (hd : 0 < H+T)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hn : G.output (a ∘ sectionLabel w B) 1 q P ≠ 0) :
    TotalParity (count (oddPlaces G.odd (nextLabels q a)) (nextOwner q))
      (finalWord (t ∘ Bᶜ.orderEmbOfFin rfl) ((∑ v ∈ B, t v)+1)) (H+T) := by
  rw [next_count]
  intro v
  refine Fin.lastCases ?_ (fun j => ?_) v
  · rw [finalWord,finalWord,Fin.snoc_last,Fin.snoc_last,← add_assoc,pow_succ,
      remainingDegree,G.selected_parity a t q P hd hp hn,pow_succ,mul_assoc]
    simp
  · rw [finalWord,finalWord,Fin.snoc_castSucc,Fin.snoc_castSucc]
    exact hp _

end HTProof.Pairing
end
