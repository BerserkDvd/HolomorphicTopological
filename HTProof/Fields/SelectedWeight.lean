module

public import HTProof.Fields.OperatorBracket
public import HTProof.Fields.SelectedSlots
public import HTProof.Fields.SurvivorComposition

/-!
# The weight of the selected input word

Layer F, statement F1. The first contraction uses exactly the
ordinary Wick coefficient of the restricted input list. In
particular no exterior odd symbol is counted in that coefficient.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n k l H T : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner w hB))

theorem include_rank (i) :
    rankOf (includeMatching q).val (sectionLabel w B i) =
      Within.rankMap (Fin.castOrderIso (include_card q).symm).toEquiv (rankOf q i) := by
  rw [rankOf, selected_slots, rankOf]
  rcases places q i with j|j|j <;> simp [along, Within.rankMap]

theorem include_grouped (i j) :
    grouped (rankOf (includeMatching q).val) (sectionLabel w B i) (sectionLabel w B j) ↔
      grouped (rankOf q) i j := by
  have hm : StrictMono (Within.rankMap (Fin.castOrderIso (include_card q).symm).toEquiv) := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact fun h => ((Fin.le_last b).not_gt h).elim
    refine Fin.lastCases ?_ (fun b => ?_) b <;> simp [Within.rankMap, Fin.castSucc_lt_last]
  simp only [grouped,include_rank, hm.lt_iff_lt,hm.injective.eq_iff,(sectionLabel w B).lt_iff_lt]

variable {ι : Type} (G : Operator.PairingData ι H T) (a : Fin l → ι)

theorem section_odd (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1))) :
    (oddPlaces G.odd a).filter (fun j => w j ∈ B) =
      (oddPlaces G.odd (a ∘ sectionLabel w B)).map (sectionLabel w B).toEmbedding := by
  ext i
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hi,hw⟩
    obtain ⟨j,rfl⟩ := section_surj w B hw
    exact ⟨j,by simpa [oddPlaces] using hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by simpa [oddPlaces] using hj,section_mem w B _⟩

theorem firstSign_eq (hm : Monotone w) :
    firstSign (oddPlaces G.odd a) B (includeMatching q) =
      signs (oddPlaces G.odd (a ∘ sectionLabel w B))
        (grouped (sectionOwner w hB)) (grouped (rankOf q)) := by
  rw [firstSign, section_odd, signs, signs]
  simp only [Finset.prod_map,show ∀ i, (sectionLabel w B).toEmbedding i = sectionLabel w B i
    from fun _ => rfl, grouped_mono hm, grouped_mono (section_mono w hB hm),
    (sectionLabel w B).lt_iff_lt,include_grouped]

theorem firstFactor_eq (hm : Monotone w) :
    firstFactor (oddPlaces G.odd a) (G.fields.coeff a) B (includeMatching q) (H+T) =
      diagonal (H+T) (k+1) * wickFactor (oddPlaces G.odd (a ∘ sectionLabel w B))
        (G.fields.coeff (a ∘ sectionLabel w B)) q := by
  have hp : ∏ e ∈ (includeMatching q).val.val, G.fields.coeff a e =
      ∏ e ∈ q.val, G.fields.coeff (a ∘ sectionLabel w B) e := by
    rw [show (includeMatching q).val.val = q.val.map (embedEdge (sectionLabel w B)).toEmbedding
      from rfl, Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ => ?_
    change G.fields.coeff a (toLex (sectionLabel w B (ofLex e).1, sectionLabel w B (ofLex e).2)) = _
    simp [Fields.coeff]
  rw [firstFactor, firstSign_eq q G a hm, hp, wickFactor, mul_assoc]
  exact congrArg (fun m => diagonal (H+T) m * _) hB

theorem allowed_include :
    allowedFirst B (includeMatching q) H T ↔ q.val.Nonempty ∧ (graph q).Laman H T := by
  have he {N M : ℕ} (F : Graph N M) (c : k+1 = N) (e : q.val.card = M)
      (hs : ∀ i, F.src (Fin.cast e i) = Fin.cast c ((graph q).src i))
      (ht : ∀ i, F.tgt (Fin.cast e i) = Fin.cast c ((graph q).tgt i)) :
      F.Laman H T ↔ (graph q).Laman H T := by
    subst N M
    have h₁ : F.src = (graph q).src := funext hs
    have h₂ : F.tgt = (graph q).tgt := funext ht
    have h : F = graph q := by cases F; simp only at h₁ h₂; subst_vars; rfl
    rw [h]
  rw [allowedFirst, he _ hB.symm (include_card q).symm (include_src q) (include_tgt q)]
  exact and_congr (by rw [← Finset.card_pos,include_card,Finset.card_pos]) Iff.rfl

theorem surviving_include :
    (∃ i ∈ unused (includeMatching q).val, w i ∈ B) ↔ (unused q).Nonempty := by
  constructor
  · rintro ⟨i,hi,hw⟩
    obtain ⟨j,rfl⟩ := section_surj w B hw
    exact ⟨_,(section_unused q j).mp hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,(section_unused q j).mpr hj,section_mem w B j⟩

end HTProof.Pairing
end
