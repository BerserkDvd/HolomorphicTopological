module

public import HTProof.Universal.IntrinsicWeight

/-!
# The sign of the volume form of the defect

Layer U, for section 7 of `SPEC.md`. In the limit of the boundary terms of a whole graph the test
form contributes the volume form of the defect, which stands in front of the propagators. The weight
of the graph is an integral over the positions modulo translations along the defect. As for a theory
without a defect, these are represented by the positions with the last vertex at zero along the
defect, and the differentials of this position are left out (`relativeList`). The others keep their
order: vertex by vertex, at a bulk vertex the `h+r` antiholomorphic and then the `t+s` topological
ones, at a defect vertex the `h` and the `t` along the defect.

The sign `σ(Γ)` of `SPEC.md` is `wholeSign`: the volume form moves from the front to the place of
the last vertex (`coeff_last`). Let `p = h+t` and `d = h+r+t+s` be the dimensions of the defect and
of the bulk. If the last vertex is on the defect, as in the order of `SPEC.md` with the bulk
vertices first, then for `a` defect vertices and `b` bulk vertices

  `σ(Γ) = (-1)^(p (p (a-1) + d b))`   (`wholeSign_last`),

and for a tight graph with `x` bulk edges `σ(Γ) = (-1)^(p (1 + (d-1) x))` (`wholeSign_tight`). For
`x = 0` this is the sign `(-1)^p` of statement U8(d) for the theory on the defect. If the last
vertex is a bulk vertex, there is a further factor `(-1)^(r t)` from the order of its own
coordinates.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical

variable {n m k h t r s : ℕ} (D : Finset (Fin (n+1)))

section Lists

/-- The differentials of the last vertex along the defect. -/
def lastList (m h t r s : ℕ) : List (Dir D m h t r s) :=
  (List.ofFn fun a : Fin h => leftDir D m h t r s (pos (Fin.last n) (Sum.inlₗ a))) ++
    List.ofFn fun a : Fin t => leftDir D m h t r s (pos (Fin.last n) (Sum.inrₗ a))

/-- The differentials of the positions modulo translations along the defect, in their order: those
of the last vertex along the defect are left out. -/
def relativeList (m h t r s : ℕ) : List (Dir D m h t r s) :=
  ((List.finRange n).flatMap fun v =>
    (List.ofFn fun a : Fin h => leftDir D m h t r s (pos v.castSucc (Sum.inlₗ a))) ++
      normalAt D m h t r s v.castSucc (fun a : Fin r => Sum.inlₗ a) ++
      (List.ofFn fun a : Fin t => leftDir D m h t r s (pos v.castSucc (Sum.inrₗ a))) ++
      normalAt D m h t r s v.castSucc (fun a : Fin s => Sum.inrₗ a)) ++
    (normalAt D m h t r s (Fin.last n) (fun a : Fin r => Sum.inlₗ a) ++
      normalAt D m h t r s (Fin.last n) (fun a : Fin s => Sum.inrₗ a))

/-- **The sign `σ(Γ)`.** The volume form of the defect, of degree `h+t`, moves from the front to the
place of the last vertex, past the differentials of the positions of all other vertices. If the last
vertex is a bulk vertex, its `t` topological differentials along the defect also pass its `r` normal
antiholomorphic ones. -/
def wholeSign (h t r s : ℕ) : ℂ :=
  (-1) ^ ((h + t) * ((h + t) * n + (r + s) * (Dᶜ.erase (Fin.last n)).card) +
    if Fin.last n ∈ D then 0 else r * t)

theorem positionList_last : positionList D m h t r s = ((List.finRange n).flatMap fun v =>
      (List.ofFn fun a : Fin h => leftDir D m h t r s (pos v.castSucc (Sum.inlₗ a))) ++
        normalAt D m h t r s v.castSucc (fun a : Fin r => Sum.inlₗ a) ++
        (List.ofFn fun a : Fin t => leftDir D m h t r s (pos v.castSucc (Sum.inrₗ a))) ++
        normalAt D m h t r s v.castSucc (fun a : Fin s => Sum.inrₗ a)) ++
    ((List.ofFn fun a : Fin h => leftDir D m h t r s (pos (Fin.last n) (Sum.inlₗ a))) ++
      normalAt D m h t r s (Fin.last n) (fun a : Fin r => Sum.inlₗ a) ++
      (List.ofFn fun a : Fin t => leftDir D m h t r s (pos (Fin.last n) (Sum.inrₗ a))) ++
      normalAt D m h t r s (Fin.last n) (fun a : Fin s => Sum.inrₗ a)) := by
  rw [positionList, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_singleton]

theorem relative_sublist : (relativeList D m h t r s).Sublist (positionList D m h t r s) := by
  rw [positionList_last, relativeList]
  refine (List.Sublist.refl _).append (List.Sublist.append ?_ (List.Sublist.refl _))
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem last_sublist : (lastList D m h t r s).Sublist (positionList D m h t r s) := by
  rw [positionList_last, lastList]
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  exact ((List.sublist_append_left _ _).append (List.Sublist.refl _)).trans
    (List.sublist_append_left _ _)

theorem last_perm : (lastList D m h t r s ++ relativeList D m h t r s).Perm
    (positionList D m h t r s) := by
  rw [positionList_last, lastList, relativeList]
  generalize (List.finRange n).flatMap _ = F
  generalize (List.ofFn fun a : Fin h => leftDir D m h t r s (pos (Fin.last n) (Sum.inlₗ a))) = A
  generalize (List.ofFn fun a : Fin t => leftDir D m h t r s (pos (Fin.last n) (Sum.inrₗ a))) = C
  generalize normalAt D m h t r s (Fin.last n) (fun a : Fin r => Sum.inlₗ a) = B
  generalize normalAt D m h t r s (Fin.last n) (fun a : Fin s => Sum.inrₗ a) = E
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

theorem mem_relative {j : Dir D m h t r s} : j ∈ relativeList D m h t r s ↔
    j ∈ positionList D m h t r s ∧ j ∉ lastList D m h t r s := by
  have hn : (lastList D m h t r s ++ relativeList D m h t r s).Nodup :=
    (last_perm D).nodup_iff.mpr ((positionList_pairwise D).imp fun h => h.ne)
  have hd := (List.nodup_append.mp hn).2.2
  rw [← (last_perm D).mem_iff, List.mem_append]
  exact ⟨fun hj => ⟨.inr hj, fun hl => hd j hl j hj rfl⟩, fun hj => hj.1.resolve_left hj.2⟩

/-- The volume form of the defect in front, and the other positions in their order. -/
theorem listProd_last : listProd (lastList D m h t r s) * listProd (relativeList D m h t r s) =
    wholeSign D h t r s • listProd (positionList D m h t r s) := by
  let F : List (Dir D m h t r s) := (List.finRange n).flatMap fun v =>
    (List.ofFn fun a : Fin h => leftDir D m h t r s (pos v.castSucc (Sum.inlₗ a))) ++
      normalAt D m h t r s v.castSucc (fun a : Fin r => Sum.inlₗ a) ++
      (List.ofFn fun a : Fin t => leftDir D m h t r s (pos v.castSucc (Sum.inrₗ a))) ++
      normalAt D m h t r s v.castSucc (fun a : Fin s => Sum.inrₗ a)
  let A := List.ofFn fun a : Fin h => leftDir D m h t r s (pos (Fin.last n) (Sum.inlₗ a))
  let B := normalAt D m h t r s (Fin.last n) (fun a : Fin r => Sum.inlₗ a)
  let C := List.ofFn fun a : Fin t => leftDir D m h t r s (pos (Fin.last n) (Sum.inrₗ a))
  let E := normalAt D m h t r s (Fin.last n) (fun a : Fin s => Sum.inrₗ a)
  have hF : F.length = (h + t) * n + (r + s) * (Dᶜ.erase (Fin.last n)).card := by
    have h1 : Dᶜ.erase (Fin.last n) =
        (Finset.univ.filter fun v : Fin n => v.castSucc ∉ D).map Fin.castSuccEmb := by
      ext v
      refine Fin.lastCases ?_ (fun i => ?_) v <;> simp [Fin.castSucc_ne_last]
    have h2 (v : Fin n) : h + (if v.castSucc ∉ D then r else 0) + t +
        (if v.castSucc ∉ D then s else 0) =
          (h + t) + (r + s) * if v.castSucc ∉ D then 1 else 0 := by
      split_ifs <;> ring
    simp only [F, List.length_flatMap, List.length_append, List.length_ofFn, normalAt_length]
    rw [← Fin.sum_univ_def, h1, Finset.card_map, Finset.card_filter]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  have hl : (A ++ C).length = h + t := by simp [A, C]
  have hB : B.length * C.length = if Fin.last n ∈ D then 0 else r * t := by
    simp only [B, C, normalAt_length, List.length_ofFn]
    split_ifs <;> simp_all
  have h1 := listProd_comm (A ++ C) F
  have h2 := listProd_comm C B
  rw [hl, hF] at h1
  rw [mul_comm C.length, hB] at h2
  rw [positionList_last, show lastList D m h t r s = A ++ C from rfl,
    show relativeList D m h t r s = F ++ (B ++ E) from rfl, listProd_append F, ← mul_assoc, h1]
  change _ = _ • listProd (F ++ (A ++ B ++ C ++ E))
  simp only [listProd_append, smul_mul_assoc, wholeSign, pow_add, mul_smul]
  congr 1
  calc listProd F * (listProd A * listProd C) * (listProd B * listProd E)
    _ = listProd F * listProd A * (listProd C * listProd B) * listProd E := by simp only [mul_assoc]
    _ = _ := by
      rw [h2]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- The differentials of the positions modulo translations along the defect and of the times in
`K`. -/
def relativeOutput (h t r s : ℕ) (K : Finset (Fin m)) : Finset (Dir D m h t r s) :=
  (output D h t r s K).filter fun j => j ∉ lastList D m h t r s

theorem relative_monomial (U : Finset (Fin m)) :
    listProd (relativeList D m h t r s) * Grassmann.ext (clockDir D h t r s) (monomial U) =
      monomial (relativeOutput D h t r s U) := by
  have hc := clockDir_strictMono D (h := h) (t := t) (r := r) (s := s) (m := m)
  have hp : (relativeList D m h t r s ++ U.sort.map (clockDir D h t r s)).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨(positionList_pairwise D).sublist (relative_sublist D),
      (Finset.sortedLT_sort U).pairwise.map _ fun _ _ h => hc h, fun i hi j hj => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hj
    exact lt_clockDir D ((mem_positions D).mpr
      ((mem_positionList D).mp ((relative_sublist D).subset hi))) e
  rw [monomial_sorted U, ← listProd, ext_listProd hc.injective, ← listProd_append]
  refine listProd_sorted hp fun j => ?_
  rw [relativeOutput, Finset.mem_filter, mem_output, List.mem_append, List.mem_append, mem_relative]
  constructor
  · rintro ⟨hj | hj, hl⟩
    · exact .inl ⟨hj, hl⟩
    · exact .inr hj
  · rintro (⟨hj, hl⟩ | hj)
    · exact ⟨.inl hj, hl⟩
    · refine ⟨.inr hj, fun hl => ?_⟩
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hj
      exact (mem_positionList D).mp ((last_sublist D).subset hl) e rfl

/-- **The volume form of the defect in front** leaves the positions modulo translations, with the
sign `σ(Γ)`. -/
theorem coeff_last (K : Finset (Fin m)) (x : Grassmann (Dir D m h t r s)) :
    coeff (output D h t r s K) (listProd (lastList D m h t r s) * x) =
      wholeSign D h t r s * coeff (relativeOutput D h t r s K) x := by
  let A : Finset (Dir D m h t r s) :=
    (output D h t r s K).filter fun j => j ∈ lastList D m h t r s
  have hA : listProd (lastList D m h t r s) = monomial A := by
    refine listProd_sorted ((positionList_pairwise D).sublist (last_sublist D)) fun j => ?_
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => absurd (Subtype.ext he)
      ((mem_positionList D).mp ((last_sublist D).subset hj) e)⟩
  have hd : Disjoint A (relativeOutput D h t r s K) := Finset.disjoint_left.mpr fun j h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS (j : Dir D m h t r s) :
      j ∈ output D h t r s K ↔ j ∈ A ∨ j ∈ relativeOutput D h t r s K := by
    simp only [A, relativeOutput, Finset.mem_filter]
    tauto
  rw [hA, coeff_monomial_front hd hS, ← hA, ← relative_monomial, ← mul_assoc, listProd_last,
    smul_mul_assoc, listProd_monomial, map_smul, smul_eq_mul]
  simp [coeff]

theorem leftTest_last : leftTest D m r s (lastSet n h t) = listProd (lastList D m h t r s) := by
  have hi : Function.Injective fun i : PosDir (n+1) h t =>
      (Sum.inlₗ i : GraphDir (n+1) m h t) := fun _ _ hij => Sum.inl.inj (toLex.injective hij)
  have h1 : monomial (lastSet n h t) =
      listProd ((List.ofFn fun a : Fin h => fullTip (Fin.last n) h t (Sum.inlₗ a)) ++
        List.ofFn fun a : Fin t => fullTip (Fin.last n) h t (Sum.inrₗ a)) := by
    refine (listProd_sorted ?_ fun i => ?_).symm
    · refine List.pairwise_append.mpr ⟨List.pairwise_ofFn.mpr fun i j hij => ?_,
        List.pairwise_ofFn.mpr fun i j hij => ?_, fun i hi j hj => ?_⟩
      · exact Prod.Lex.right _ (Sum.Lex.inl hij)
      · exact Prod.Lex.right _ (Sum.Lex.inr hij)
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hi
        obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hj
        exact Prod.Lex.right _ (Sum.Lex.sep _ _)
    · simp only [lastSet, Finset.mem_map, Finset.mem_univ, true_and, List.mem_append,
        List.mem_ofFn]
      constructor
      · rintro ⟨a, rfl⟩
        revert a
        refine Lex.rec ?_
        rintro (a | a)
        · exact .inl ⟨a, rfl⟩
        · exact .inr ⟨a, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact ⟨_, rfl⟩
  rw [leftTest, h1, posEmbed_eq_ext, ext_listProd hi, ext_listProd (left_inj D), List.map_map,
    List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

end Lists

section Sign

variable {D}

/-- **The sign `σ(Γ)`** if the last vertex is on the defect. The exponent is `p` times the number of
the other position directions, `p (a-1) + d b` for `a` defect and `b` bulk vertices. -/
theorem wholeSign_last (hD : Fin.last n ∈ D) :
    wholeSign D h t r s = (-1) ^ ((h + t) * ((h + t) * (D.card - 1) + (h+r+(t+s)) * Dᶜ.card)) := by
  have h1 : Dᶜ.erase (Fin.last n) = Dᶜ := Finset.erase_eq_of_notMem (by simpa using hD)
  have h2 : D.card - 1 + Dᶜ.card = n := by
    have h3 := Finset.card_add_card_compl D
    have h4 := Finset.card_pos.mpr ⟨_, hD⟩
    rw [Fintype.card_fin] at h3
    omega
  rw [wholeSign, h1, ite_eq_left hD, add_zero]
  congr 2
  nth_rewrite 1 [← h2]
  ring

/-- **The sign `σ(Γ)` of a tight graph** if the last vertex is on the defect: it is
`(-1)^(p (1 + (d-1) x))` for `x` bulk edges. -/
theorem wholeSign_tight {G : Graph (n+1) (m+1)} (hD : Fin.last n ∈ D)
    (hl : Laman D G (G.edgeSet D) h t r s) :
    wholeSign D h t r s =
      (-1) ^ ((h + t) * (1 + (h+r+(t+s) - 1) * (G.edgeSet D)ᶜ.card)) := by
  have h1 : Dᶜ.erase (Fin.last n) = Dᶜ := Finset.erase_eq_of_notMem (by simpa using hD)
  have h2 := balanced ⟨_, hD⟩ hl
  rw [wholeSign, h1, ite_eq_left hD, add_zero]
  unfold Balanced at h2
  generalize Dᶜ.card = b at *
  generalize (G.edgeSet D)ᶜ.card = x at *
  rcases Nat.eq_zero_or_pos (h+t) with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [show h+r+(t+s) - 1 = p + (r+s) by omega]
  generalize r+s = q at *
  rw [hp] at h2 ⊢
  generalize (p.succ * n + q * b) = w at *
  have h3 : Even ((m+1) * p.succ + x * q) ↔ Even (w + m) := by rw [h2]
  refine neg_one_pow_congr ?_
  simp only [Nat.succ_eq_add_one, Nat.even_add, Nat.even_mul, Nat.not_even_one] at h3 ⊢
  tauto

theorem wholeSign_sq : wholeSign D h t r s * wholeSign D h t r s = 1 := by
  rw [wholeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

end Sign

end HTProof.Graph.Defect.Intrinsic
end
