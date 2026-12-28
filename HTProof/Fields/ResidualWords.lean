module

public import HTProof.Fields.WordRestriction
public import HTProof.Fields.WordPermutation

/-!
# The marked word and the ordinary outer inputs

Layers F and D, statements F1 and D1. Put a derivative monomial
on the surviving inner letters. The product in the free variables
is the polynomial used in slot insertion. Regrouping these very
same letters gives the consecutive words of the outer bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.JetWord

open Graph Koszul MvPolynomial
open scoped Classical

variable {ι : Type} {n k l H : ℕ} {w : Fin l → Fin (n+1)}
  (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ) {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (v : Fin (unused q).card → MvPolynomial (Fin H) ℂ)

def residual (j : Fin (unused (includeMatching q).val).card) :=
  if h : j ∈ Set.range (selectedFree q) then v h.choose
  else u (freeLabel (includeMatching q).val j)

theorem residual_selected (i) : residual u q v (selectedFree q i) = v i := by
  have h : selectedFree q i ∈ Set.range (selectedFree q) := ⟨i,rfl⟩
  rw [residual,dite_eq_left h,(selectedFree q).injective h.choose_spec]

theorem residual_exterior (i) :
    residual u q v (exteriorFree q i) = u (sectionLabel w Bᶜ i) := by
  have h : exteriorFree q i ∉ Set.range (selectedFree q) :=
    fun he => ((exterior_range q _).mp ⟨i,rfl⟩) ((selected_range q _).mp he)
  rw [residual,dite_eq_right h,exteriorFree_apply]

theorem residual_tensor :
    substituteOutput q (tensorJets v) (tensorJets (u ∘ sectionLabel w Bᶜ)) =
      tensorJets (residual u q v) := by
  let A := Finset.univ.filter fun j => freeOwner (includeMatching q).val j ∈ B
  rw [substituteOutput,tensorJets,tensorJets,tensorJets,map_prod,map_prod,mul_comm,
    ← Finset.prod_mul_prod_compl A]
  congr 1
  · refine Finset.prod_bij (fun i _ => selectedFree q i) ?_ (fun _ _ _ _ he =>
      (selectedFree q).injective he) ?_ ?_
    · exact fun i _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(selected_range q _).mp ⟨i,rfl⟩⟩
    · intro j hj
      obtain ⟨i,hi⟩ := (selected_range q j).mpr (Finset.mem_filter.mp hj).2
      exact ⟨i,Finset.mem_univ _,hi⟩
    · intro i _
      rw [rename_rename,residual_selected]
      rfl
  · refine Finset.prod_bij (fun i _ => exteriorFree q i) ?_ (fun _ _ _ _ he =>
      (exteriorFree q).injective he) ?_ ?_
    · intro i _
      simpa [A] using (exterior_range q _).mp (show exteriorFree q i ∈ Set.range
        (exteriorFree q) from ⟨i,rfl⟩)
    · intro j hj
      obtain ⟨i,hi⟩ := (exterior_range q j).mpr (by simpa [A] using hj)
      exact ⟨i,Finset.mem_univ _,hi⟩
    · intro i _
      rw [rename_rename,residual_exterior]
      rfl

def survivingWord {m : ℕ} (d : Fin m → ι) (p : 0 < m)
    (z : Fin m → MvPolynomial (Fin H) ℂ) : JetWord ι H := ⟨m,p,d,z⟩

theorem reads_residual (x : Fin (n+1) → JetWord ι H) (hr : ∀ i, Reads w a u i (x i))
    (p : 0 < (unused q).card) (i) :
    Reads (nextOwner q) (nextLabels q a) (residual u q v) i
      (finalWord (x ∘ Bᶜ.orderEmbOfFin rfl)
        (survivingWord (a ∘ sectionLabel w B ∘ freeLabel q) p v) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finalWord,Fin.snoc_last]
    refine ⟨selectedFree q,(selectedFree q).strictMono,?_,?_,residual_selected u q v,?_⟩
    · intro j
      rw [nextOwner,Function.comp_apply,collapse_last,← selected_range]
      exact ⟨j,rfl⟩
    · simp [nextLabels,selectedFree_apply,survivingWord]
    · intro j hj
      rw [nextOwner,Function.comp_apply,collapse_last,← selected_range] at hj
      exact hj
  · rw [finalWord,Fin.snoc_castSucc]
    exact reads_exterior q j (hr _) _ (residual_exterior u q v)

end HTProof.Pairing.Operator.JetWord
end
