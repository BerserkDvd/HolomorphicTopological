module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Analysis.TopWedge

/-!
# Ordered products of generators

Layer A, for statement U6 of `SPEC.md` with a defect (section 7), where these lemmas give signs. The
ordered product `listProd l` of a list of generators of a Grassmann algebra is the monomial of its
elements if the list increases (`listProd_sorted`). In a product of blocks, each made of four parts,
the second and the fourth parts can be moved to the right of all others. The sign depends on the
number of the blocks which have these parts, and on the number of the pairs of such a block and a
later block (`listProd_split`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

section Count

variable {α β : Type*}

/-- The number of pairs of a marked entry and a later entry of a list. -/
def laterPairs (p : α → Prop) [DecidablePred p] : List α → ℕ
  | [] => 0
  | i :: l => (if p i then l.length else 0) + laterPairs p l

/-- The number of pairs of a marked entry and a later entry, for the image of a list. -/
theorem laterPairs_map (p : β → Prop) [DecidablePred p] (f : α → β) (l : List α) :
    laterPairs p (l.map f) = laterPairs (p ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, laterPairs, ih, List.length_map, Function.comp_apply]

/-- The number of pairs of a marked and a later index among `0, …, m-1` is the sum over the marked
indices of the number of larger indices. -/
theorem laterPairs_finRange {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    laterPairs p (List.finRange m) = ∑ i with p i, (Finset.Ioi i).card := by
  induction m with
  | zero => simp [laterPairs]
  | succ m ih =>
    rw [List.finRange_succ, laterPairs, laterPairs_map, ih, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_succ]
    simp [Fin.card_Ioi, Nat.sub_sub, add_comm]

end Count

variable {J : Type*} [LinearOrder J]

/-- The ordered product of a list of generators. -/
def listProd (l : List J) : Grassmann J := (l.map θ).prod

/-- The ordered product of two lists, one after the other, is the product of their ordered
products. -/
theorem listProd_append (l l' : List J) : listProd (l ++ l') = listProd l * listProd l' := by
  rw [listProd, List.map_append, List.prod_append, listProd, listProd]

/-- Two ordered products commute up to a sign, whose exponent is the product of the lengths of the
lists. -/
theorem listProd_comm (l l' : List J) :
    listProd l * listProd l' = (-1 : ℂ) ^ (l.length * l'.length) • (listProd l' * listProd l) :=
  commute_θ_lists l l'

/-- The product of an increasing list is the monomial of its elements. -/
theorem listProd_sorted [Fintype J] {l : List J} (hl : l.Pairwise (· < ·)) {S : Finset J}
    (hS : ∀ i, i ∈ S ↔ i ∈ l) : listProd l = monomial S := by
  rw [monomial_sorted, listProd]
  congr 2
  exact List.SortedLT.eq_of_mem_iff hl.sortedLT (Finset.sortedLT_sort _) fun i => by simp [hS]

/-- An injective map of the generators sends the ordered product of a list to the ordered product of
the image of the list. -/
theorem ext_listProd {J' : Type*} [LinearOrder J'] {f : J → J'} (hf : Function.Injective f)
    (l : List J) : ext f (listProd l) = listProd (l.map f) := by
  rw [listProd, listProd, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => ext_θ hf i)

/-- **Splitting a product of blocks.** The four parts of a block have the lengths `a`, `b`, `c` and
`e`, and only the marked blocks have the second and the fourth part. These two parts are moved to
the right of all blocks. The exponent of the sign is `b c` times the number of the marked blocks
plus `(b + e) (a + c)` times the number `laterPairs` of the pairs of a marked block and a later
block. -/
theorem listProd_split {α : Type*} (A B C E : α → List J) {p : α → Prop} [DecidablePred p]
    {a b c e : ℕ} (hA : ∀ i, (A i).length = a) (hB : ∀ i, (B i).length = if p i then b else 0)
    (hC : ∀ i, (C i).length = c) (hE : ∀ i, (E i).length = if p i then e else 0) (l : List α) :
    listProd (l.flatMap fun i => A i ++ B i ++ C i ++ E i) =
      (-1 : ℂ) ^ (b * c * (l.filter fun i => p i).length + (b + e) * (a + c) * laterPairs p l) •
        (listProd (l.flatMap fun i => A i ++ C i) * listProd (l.flatMap fun i => B i ++ E i)) := by
  induction l with
  | nil => simp [listProd, laterPairs]
  | cons i l ih =>
    have hl : (l.flatMap fun i => A i ++ C i).length = (a + c) * l.length := by
      simp [List.length_flatMap, hA, hC, mul_comm]
    have h1 := listProd_comm (B i) (C i)
    have h2 := listProd_comm (B i ++ E i) (l.flatMap fun i => A i ++ C i)
    simp only [List.flatMap_cons, listProd_append] at ih h2 ⊢
    rw [ih]
    calc listProd (A i) * listProd (B i) * listProd (C i) * listProd (E i) * _
      _ = (-1 : ℂ) ^ (b * c * (l.filter fun i => p i).length +
            (b + e) * (a + c) * laterPairs p l) •
          (listProd (A i) * (listProd (B i) * listProd (C i)) * listProd (E i) *
            (listProd (l.flatMap fun i => A i ++ C i) *
              listProd (l.flatMap fun i => B i ++ E i))) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : ℂ) ^ (b * c * (l.filter fun i => p i).length +
            (b + e) * (a + c) * laterPairs p l) •
          (-1 : ℂ) ^ ((B i).length * (C i).length) • (listProd (A i) * listProd (C i) *
            ((listProd (B i) * listProd (E i)) * listProd (l.flatMap fun i => A i ++ C i)) *
              listProd (l.flatMap fun i => B i ++ E i)) := by
        rw [h1]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
        rw [h2]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul, ← pow_add]
        congr 2
        rw [List.length_append, hB, hC, hE, hl, laterPairs, List.filter_cons]
        by_cases hi : p i <;> simp [hi]
        ring

/-- Let `S` be the union of the disjoint sets `A` and `B`. The coefficient of `S` in
`monomial A * x` is the coefficient of `B` in `x` times that of `S` in `monomial A * monomial B`. -/
theorem coeff_monomial_front [Fintype J] {A B S : Finset J} (hd : Disjoint A B)
    (hS : ∀ j, j ∈ S ↔ j ∈ A ∨ j ∈ B) (x : Grassmann J) :
    coeff S (monomial A * x) = coeff S (monomial A * monomial B) * coeff B x := by
  obtain rfl : S = A.disjUnion B hd := Finset.ext fun j => by rw [hS, Finset.mem_disjUnion]
  refine eq_mul_coeff_of_scale (coeff _ ∘ₗ LinearMap.mulLeft ℂ (monomial A)) B
    (fun κ hκ a => ?_) x
  have h := coeff_scale κ (A.disjUnion B hd) (monomial A * a)
  rw [map_mul, scale_monomial, smul_mul_assoc, map_smul, smul_eq_mul, Finset.prod_disjUnion,
    mul_assoc] at h
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hκ j) h

end HTProof.Grassmann
end
