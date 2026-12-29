module

public import HTProof.Fields.ModeVolume
public import HTProof.Fields.ProbeTags

/-!
# One test field with a separate parameter block for each letter

Layer F, F3. A component is supported on its prescribed label,
even when that label occurs several times. Use either one or two
odd generators in each block to give it the required parity.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Grassmann Koszul Operator
open scoped Classical

variable {ι : Type} {k H T : ℕ}

abbrev Tags (k : ℕ) := Fin k ×ₗ Fin 2

def forms (H T : ℕ) (i : Fin (k+1)) : Finset (Directions H T) :=
  if i = 0 then Finset.univ else ∅

variable (odd : ι → Bool) (a : Fin (k+1) → ι)

def tags (H T : ℕ) (i : Fin (k+1)) : Finset (Tags (k+1)) :=
  if (-1 : ℂ)^(forms H T i).card = (-1 : ℂ)^(odd (a i)).toNat then
    {toLex (i,0),toLex (i,1)} else {toLex (i,0)}

theorem tags_parity (i : Fin (k+1)) :
    (-1 : ℂ)^((forms H T i).card + (tags odd a H T i).card) = (-1 : ℂ)^(odd (a i)).toNat := by
  rw [tags,pow_add]
  split
  · rename_i h
    rw [h]
    simp
  · rename_i h
    rcases neg_one_pow_eq_or ℂ (forms H T i).card with h1|h1 <;>
      rcases neg_one_pow_eq_or ℂ (odd (a i)).toNat with h2|h2 <;> simp_all

theorem tags_disjoint : Pairwise fun i j => Disjoint (tags odd a H T i) (tags odd a H T j) := by
  intro i j h
  unfold tags
  split_ifs <;> simp [h,Ne.symm h]

theorem tags_mem (i j : Fin (k+1)) : toLex (i,(0 : Fin 2)) ∈ tags odd a H T j ↔ i = j := by
  unfold tags
  split <;> simp

def field (T : ℕ) (p : Fin (k+1) × Fin H → ℂ) :
    TestField odd H T (Tags (k+1)) (Fin (k+1)) where
  fn b i := if b = a i then testMode 0 p T i else 0
  smooth b i := by split; exact mode_smooth _ _ _; exact contDiff_const
  compact b i := by split; exact mode_compact _ _ _; exact HasCompactSupport.zero
  forms _ := forms H T
  params _ := tags odd a H T
  parity b i h := by
    by_cases he : b = a i
    · rw [he]
      exact tags_parity odd a i
    · exact (h (ite_eq_right he)).elim

theorem mode_nonzero (v : Fin k) (p : Fin k × Fin H → ℂ) (i : Fin k) :
    testMode v p T i ≠ 0 := by
  intro h
  have hz := congrFun h 0
  let f := if i = v then smallBump H T else largeBump H T
  have he : f 0 = 1 := f.eventuallyEq_one.eq_of_nhds
  simp [testMode,show (if i = v then smallBump H T else largeBump H T) 0 = 1 from he] at hz

private theorem volume_at_zero :
    monomial ((Finset.univ : Finset (Directions H T)).map
      (TestField.directionsAt (0 : Fin (k+1)))) = probeVolume 0 H T := by
  let l := fun i : Fin H => (Sum.inlₗ i : Directions H T)
  let r := fun j : Fin T => (Sum.inrₗ j : Directions H T)
  have hs : StrictMono (Fin.append l r) := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [l,r]
    · intro h
      exact Fin.lt_def.mpr (Fin.lt_def.mp h)
    · apply Fin.le_def.mpr
      simp
      omega
  let e := TestField.directionsAt (H := H) (T := T) (0 : Fin (k+1))
  let S := Finset.univ.map e
  have hc : S.card = H+T := by simp [S,Directions]
  have he : (fun i => e (Fin.append l r i)) = S.orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_map_of_mem _ (Finset.mem_univ _))
      (fun _ _ h => Prod.Lex.right _ (hs h))
  rw [monomial_eq_prod_θ _ hc,← he]
  let g := fun d => θ (e d)
  change (List.ofFn (g ∘ Fin.append l r)).prod = _
  rw [← List.map_ofFn,List.ofFn_fin_append,List.map_append,List.prod_append,
    List.map_ofFn,List.map_ofFn]
  rfl

private theorem monomial_empty : monomial (∅ : Finset (PosDir k H T)) = 1 := by
  rw [monomial_eq_prod_θ _ Finset.card_empty,List.ofFn_zero,List.prod_nil]

private theorem ordered_one (n : ℕ) :
    orderedProduct (fun _ : Fin n => (1 : Grassmann (PosDir k H T))) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orderedProduct,one_mul,ih]

theorem field_separated (p : Fin (k+1) × Fin H → ℂ) :
    (field odd a T p).separated a id = probeForm 0 p T := by
  have hh : (field odd a T p).differentials a id = probeVolume 0 H T := by
    rw [TestField.differentials,orderedProduct]
    simp only [field,id_eq,forms,ite_true,Fin.succ_ne_zero,ite_false,Finset.map_empty,
      monomial_empty,ordered_one,mul_one]
    exact volume_at_zero
  rw [TestField.separated,hh]
  simp [field,probeForm]

end HTProof.Pairing.Probe
end
