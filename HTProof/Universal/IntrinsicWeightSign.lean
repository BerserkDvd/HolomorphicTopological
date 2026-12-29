module

public import HTProof.Universal.IntrinsicPlane
public import HTProof.Analysis.ListProducts
public import HTProof.Universal.GraphSplitBerezin
public import HTProof.Universal.IntrinsicWickAmplitude

/-!
# The order of the positions for a graph with bulk and defect vertices

Layer U, for section 7 of `SPEC.md`. At a bulk vertex the differentials of the position are the
tangential and the normal ones, at a defect vertex only the tangential ones. The vertices and, at
each vertex, the coordinates are in their order (`positionList`). The proof of convergence splits
the form of a graph into the form of the tangential positions of all vertices and that of the normal
positions of the bulk vertices. This file computes the signs of the two orders.

* `positionList_split`: the shuffle of the tangential and the normal positions. Its exponent is
  `r t |Dᶜ| + (r+s) (h+t) ∑ v ∈ Dᶜ, #{w > v}`.
* `phase_eq`: the shuffle of the tangential and the normal one-forms of the edges. Its exponent is
  the same expression with the bulk edges in place of the bulk vertices.
* `sum_factor`: the integral over all differentials of the positions of a product of a form in the
  tangential and a form in the normal frame is the wedge of the two integrals, with the first sign.
* `Diagram.faceSign_eq`: the sign of the face `e` of the box is `(-1)^e`, as in statement U6.
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann GraphDir

variable {n m H T : ℕ}

/-- The integral over the differentials of the positions, for their ordered product times a form `X`
in the times, is `π^(-H n)` times `X`. -/
theorem fibreMap_listProd (X : Grassmann (Fin m)) :
    fibreMap n m H T (listProd posList * Grassmann.ext time X) =
      ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) • X := by
  rw [fibreMap_apply, listProd, Grassmann.berezin_prod_θ_mul _ posList_nodup _ fun i hi =>
    Grassmann.contract_ext_of_notMem _ (fun e he => time_notMem_posList e (he ▸ hi)) _,
    timePart_ext_time]

end HTProof

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n))

section Positions

/-- A generator belongs to a tangential position, to a normal position of a bulk vertex or to a
time. -/
theorem mem_leftDir {j : Dir D m h t r s} : (∃ v i, j = leftDir D m h t r s (pos v i)) ∨
    (∃ v i, j = rightDir D m h t r s (pos v i)) ∨ ∃ e, j = clockDir D h t r s e := by
  obtain ⟨j, hj⟩ := j
  rcases GraphDir.cases j with ⟨v, i, rfl⟩ | ⟨e, rfl⟩
  · rcases split_dir i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨v, toLex a, Subtype.ext rfl⟩
    · have hv : v ∉ D := fun hv => hj v hv b rfl
      obtain ⟨w, hw⟩ := (outerVertex D).surjective ⟨v, Finset.mem_compl.mpr hv⟩
      obtain rfl : (outerVertex D w).val = v := congrArg Subtype.val hw
      exact .inr (.inl ⟨w, toLex b, Subtype.ext rfl⟩)
  · exact .inr (.inr ⟨e, Subtype.ext rfl⟩)

/-- The normal generators `f a` at a vertex: none on the defect. -/
def normalAt (m h t r s : ℕ) (v : Fin n) {k : ℕ} (f : Fin k → Fin r ⊕ₗ Fin s) :
    List (Dir D m h t r s) :=
  if hv : v ∈ D then [] else List.ofFn fun a =>
    ⟨pos v (normal h t r s (ofLex (f a))), fun _ hw _ he => hv ((pos_inj.mp he).1 ▸ hw)⟩

theorem normalAt_length (v : Fin n) {k : ℕ} (f : Fin k → Fin r ⊕ₗ Fin s) :
    (normalAt D m h t r s v f).length = if v ∉ D then k else 0 := by
  by_cases hv : v ∈ D <;> simp [normalAt, hv]

theorem normalAt_outer (w : Fin Dᶜ.card) {k : ℕ} (f : Fin k → Fin r ⊕ₗ Fin s) :
    normalAt D m h t r s (outerVertex D w) f =
      List.ofFn fun a => rightDir D m h t r s (pos w (f a)) := by
  rw [normalAt, dite_eq_right (Finset.mem_compl.mp (outerVertex D w).prop)]
  rfl

/-- The differentials of the positions in increasing order: vertex by vertex, and at each vertex the
holomorphic and then the topological ones, the tangential before the normal ones. -/
def positionList (m h t r s : ℕ) : List (Dir D m h t r s) :=
  (List.finRange n).flatMap fun v =>
    (List.ofFn fun a : Fin h => leftDir D m h t r s (pos v (Sum.inlₗ a))) ++
      normalAt D m h t r s v (fun a : Fin r => Sum.inlₗ a) ++
      (List.ofFn fun a : Fin t => leftDir D m h t r s (pos v (Sum.inrₗ a))) ++
      normalAt D m h t r s v (fun a : Fin s => Sum.inrₗ a)

/-- **The shuffle of the tangential and the normal positions.** -/
theorem positionList_split :
    listProd (positionList D m h t r s) =
      (-1 : ℂ) ^ (r * t * Dᶜ.card + (r + s) * (h + t) * ∑ v ∈ Dᶜ, (Finset.Ioi v).card) •
        (listProd (posList.map (leftDir D m h t r s)) *
          listProd (posList.map (rightDir D m h t r s))) := by
  have hf : ((List.finRange n).filter fun i => i ∉ D) =
      (List.finRange Dᶜ.card).map fun i => (outerVertex D i).val := by
    rw [outerVertex, ← sorted_filter]
    exact List.filter_congr fun i _ => by simp
  have hs := listProd_split
    (fun v => List.ofFn fun a : Fin h => leftDir D m h t r s (pos v (Sum.inlₗ a)))
    (fun v => normalAt D m h t r s v (fun a : Fin r => Sum.inlₗ a))
    (fun v => List.ofFn fun a : Fin t => leftDir D m h t r s (pos v (Sum.inrₗ a)))
    (fun v => normalAt D m h t r s v (fun a : Fin s => Sum.inrₗ a)) (p := fun v => v ∉ D)
    (fun v => List.length_ofFn) (fun v => normalAt_length D v _)
    (fun v => List.length_ofFn) (fun v => normalAt_length D v _) (List.finRange n)
  rw [positionList, hs, hf, List.length_map, List.length_finRange, laterPairs_finRange]
  congr 3
  · refine congrArg (_ * ·) (Finset.sum_congr ?_ fun _ _ => rfl)
    ext v
    simp
  · simp only [posList, List.map_flatMap, List.map_append, List.map_ofFn, Function.comp_def]
  · have he (l : List (Fin n)) : (l.flatMap fun v =>
        normalAt D m h t r s v (fun a : Fin r => Sum.inlₗ a) ++
          normalAt D m h t r s v (fun a : Fin s => Sum.inrₗ a)) =
        (l.filter fun i => i ∉ D).flatMap fun v =>
          normalAt D m h t r s v (fun a : Fin r => Sum.inlₗ a) ++
            normalAt D m h t r s v (fun a : Fin s => Sum.inrₗ a) := by
      induction l with
      | nil => rfl
      | cons v l ih =>
        by_cases hv : v ∈ D
        · rw [List.flatMap_cons, ih, List.filter_cons_of_neg (by simpa using hv)]
          simp [normalAt, hv]
        · rw [List.flatMap_cons, ih, List.filter_cons_of_pos (by simpa using hv), List.flatMap_cons]
    rw [he, hf, List.flatMap_map]
    simp only [normalAt_outer, posList, List.map_flatMap, List.map_append, List.map_ofFn,
      Function.comp_def]

theorem positionList_pairwise : (positionList D m h t r s).Pairwise (· < ·) := by
  have hs : ((positionList D m h t r s).map Subtype.val).Sublist
      (posList : List (GraphDir n m (h+r) (t+s))) := by
    rw [positionList, posList, List.map_flatMap]
    refine List.Sublist.flatMap_right _ fun v _ => ?_
    rw [List.ofFn_add, List.ofFn_add, List.append_assoc, List.append_assoc, List.map_append,
      List.map_append, List.map_append, List.append_assoc]
    have hn {k : ℕ} (f : Fin k → Fin r ⊕ₗ Fin s) (g : Fin k → GraphDir n m (h+r) (t+s))
        (hg : ∀ a, g a = pos v (normal h t r s (ofLex (f a)))) :
        ((normalAt D m h t r s v f).map Subtype.val).Sublist (List.ofFn g) := by
      by_cases hv : v ∈ D
      · simp [normalAt, hv]
      · rw [normalAt, dite_eq_right hv, List.map_ofFn, show g = _ from funext hg]
        exact List.Sublist.refl _
    refine List.Sublist.append ?_ (List.Sublist.append (hn _ _ fun a => rfl)
      (List.Sublist.append ?_ (hn _ _ fun a => rfl)))
    · rw [List.map_ofFn]
      exact List.Sublist.refl _
    · rw [List.map_ofFn]
      exact List.Sublist.refl _
  exact (List.pairwise_map (f := Subtype.val) (R := (· < ·))).mp (posList_pairwise.sublist hs)

theorem mem_positionList {j : Dir D m h t r s} :
    j ∈ positionList D m h t r s ↔ ∀ e, j ≠ clockDir D h t r s e := by
  constructor
  · rintro hj e rfl
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hj
    simp only [List.mem_append, List.mem_ofFn, normalAt] at hv
    rcases hv with ((⟨a, ha⟩ | hv) | ⟨a, ha⟩) | hv
    · exact pos_ne_time _ _ _ (congrArg Subtype.val ha)
    · split at hv
      · simp at hv
      · obtain ⟨a, ha⟩ := List.mem_ofFn.mp hv
        exact pos_ne_time _ _ _ (congrArg Subtype.val ha)
    · exact pos_ne_time _ _ _ (congrArg Subtype.val ha)
    · split at hv
      · simp at hv
      · obtain ⟨a, ha⟩ := List.mem_ofFn.mp hv
        exact pos_ne_time _ _ _ (congrArg Subtype.val ha)
  · intro hj
    rcases mem_leftDir D (j := j) with ⟨v, i, rfl⟩ | ⟨w, i, rfl⟩ | ⟨e, rfl⟩
    · refine List.mem_flatMap.mpr ⟨v, List.mem_finRange _, ?_⟩
      simp only [List.mem_append, List.mem_ofFn]
      revert i
      refine Lex.rec ?_
      rintro (a | a) _
      · exact .inl (.inl (.inl ⟨a, rfl⟩))
      · exact .inl (.inr ⟨a, rfl⟩)
    · refine List.mem_flatMap.mpr ⟨outerVertex D w, List.mem_finRange _, ?_⟩
      simp only [List.mem_append, normalAt_outer, List.mem_ofFn]
      revert i
      refine Lex.rec ?_
      rintro (a | a) _
      · exact .inl (.inl (.inr ⟨a, rfl⟩))
      · exact .inr ⟨a, rfl⟩
    · exact absurd rfl (hj e)

theorem positionList_length : (positionList D m h t r s).length = totalWidth D h t r s := by
  rw [← card_positions (m := m), ← List.toFinset_card_of_nodup
    ((positionList_pairwise D).imp fun h => h.ne)]
  congr 1
  ext j
  rw [List.mem_toFinset, mem_positionList, mem_positions]

end Positions

section Coefficients

theorem mem_output {U : Finset (Fin m)} {j : Dir D m h t r s} : j ∈ output D h t r s U ↔
    j ∈ positionList D m h t r s ++ U.sort.map (clockDir D h t r s) := by
  rw [List.mem_append, mem_positionList]
  simp only [List.mem_map, Finset.mem_sort, output, Finset.mem_filter, Finset.mem_univ, true_and]
  symm
  constructor
  · rintro (hj | ⟨e, he, rfl⟩) i hi
    · exact absurd (Subtype.ext hi) (hj i)
    · rwa [← time_inj.mp hi]
  · intro hj
    by_cases he : ∃ e, j = clockDir D h t r s e
    · obtain ⟨e, rfl⟩ := he
      exact .inr ⟨e, hj e rfl, rfl⟩
    · exact .inl (not_exists.mp he)

/-- The differentials of the positions come before those of the times. -/
theorem listProd_monomial (U : Finset (Fin m)) :
    listProd (positionList D m h t r s) * Grassmann.ext (clockDir D h t r s) (monomial U) =
      monomial (output D h t r s U) := by
  have hc := clockDir_strictMono D (h := h) (t := t) (r := r) (s := s) (m := m)
  have hp : (positionList D m h t r s ++ U.sort.map (clockDir D h t r s)).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨positionList_pairwise D,
      (Finset.sortedLT_sort U).pairwise.map _ fun _ _ h => hc h, fun i hi j hj => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hj
    exact lt_clockDir D ((mem_positions D).mpr ((mem_positionList D).mp hi)) e
  rw [monomial_sorted U, ← listProd, ext_listProd hc.injective, ← listProd_append]
  exact listProd_sorted hp fun j => mem_output D

/-- Remove the differentials of the positions from the front. -/
theorem coeff_positionList (K : Finset (Fin m)) (Z : Grassmann (Fin m)) :
    coeff (output D h t r s K) (listProd (positionList D m h t r s) *
      Grassmann.ext (clockDir D h t r s) Z) = coeff K Z := by
  suffices h : coeff (output D h t r s K) ∘ₗ
      LinearMap.mulLeft ℂ (listProd (positionList D m h t r s)) ∘ₗ
      (Grassmann.ext (clockDir D h t r s)).toLinearMap = coeff K from DFunLike.congr_fun h Z
  refine monomial.ext fun U => ?_
  have hi : output D h t r s U = output D h t r s K ↔ U = K := by
    refine ⟨fun hUK => Finset.ext fun e => ?_, fun h => h ▸ rfl⟩
    have h1 (V : Finset (Fin m)) : clockDir D h t r s e ∈ output D h t r s V ↔ e ∈ V := by
      simp only [output, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv => hv e rfl, fun hv i hi => time_inj.mp hi ▸ hv⟩
    rw [← h1 U, ← h1 K, hUK]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    listProd_monomial]
  simp only [coeff, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hi]

variable {b κ : ℕ} (j : Fin b ↪ Fin m)

theorem map_normalDir : (posList : List (GraphDir Dᶜ.card b r s)).map (normalDir D j h t r s) =
    (posList : List (GraphDir Dᶜ.card m r s)).map (rightDir D m h t r s) := by
  simp only [posList, List.map_flatMap, List.map_append, List.map_ofFn]
  rfl

/-- **The wedge of the two fibre integrals.** For a form `X` in all times and a form `Y` in the
times of the bulk edges, the sum over the monomials of the two frames is the coefficient of the
wedge of `X` and `Y`, up to the sign of the shuffle of the positions and the normalization. The last
part of the sign moves the times of `X` past the normal positions. -/
theorem sum_factor {X : Grassmann (Fin m)} (hX : HasParity κ X) (Y : Grassmann (Fin b))
    (K : Finset (Fin m)) :
    normalization D h r * ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s)
        (normalDir D j h t r s) M N * (coeff (Defect.clocks M) X * coeff (Defect.clocks N) Y) =
      (-1 : ℂ) ^ (r * t * Dᶜ.card + (r + s) * (h + t) * ∑ v ∈ Dᶜ, (Finset.Ioi v).card +
        κ * ((r + s) * Dᶜ.card)) * coeff K (X * Grassmann.ext j Y) := by
  have he := expand (j := j) (S := output D h t r s K) (left_inj D) (normal_injective D j)
    (output_left D K) (fun v i => output_right D K v i)
    (fun v i k => left_pos D v i (includeTimes j k)) (right_pos D) (fun _ => rfl)
    (listProd posList * Grassmann.ext GraphDir.time X)
    (listProd posList * Grassmann.ext GraphDir.time Y)
  have hc := (clockDir_strictMono D (h := h) (t := t) (r := r) (s := s) (m := m)).injective
  have hn : normalization D h r = ((Real.pi ^ (-((h * n : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((Real.pi ^ (-((r * Dᶜ.card : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [normalization, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
    push_cast
    congr 2
    ring
  have h1 : Grassmann.ext (leftDir D m h t r s) (listProd posList *
        Grassmann.ext GraphDir.time X) =
      listProd (posList.map (leftDir D m h t r s)) * Grassmann.ext (clockDir D h t r s) X := by
    rw [map_mul, ext_listProd (left_inj D), ext_comp_injective (fun _ _ h => time_inj.mp h) (left_inj D)]
    rfl
  have h2 : Grassmann.ext (normalDir D j h t r s) (listProd posList *
        Grassmann.ext GraphDir.time Y) =
      listProd (posList.map (rightDir D m h t r s)) *
        Grassmann.ext (clockDir D h t r s) (Grassmann.ext j Y) := by
    rw [map_mul, ext_listProd (normal_injective D j), map_normalDir,
      ext_comp_injective (fun _ _ h => time_inj.mp h) (normal_injective D j), ext_comp_injective j.injective hc]
    rfl
  have h3 := ((hX.map (extLin (clockDir D h t r s))).comm
    (hasParity_θprod (posList.map (rightDir D m h t r s))))
  rw [List.length_map, posList_length, ← Grassmann.ext, ← listProd] at h3
  have hs := positionList_split (m := m) (h := h) (t := t) (r := r) (s := s) D
  have hq (e : ℕ) : (-1 : ℂ) ^ e * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  have h4 : listProd (posList.map (leftDir D m h t r s)) *
        listProd (posList.map (rightDir D m h t r s)) =
      (-1 : ℂ) ^ (r * t * Dᶜ.card + (r + s) * (h + t) * ∑ v ∈ Dᶜ, (Finset.Ioi v).card) •
        listProd (positionList D m h t r s) := by
    rw [hs, smul_smul, hq, one_smul]
  have hm {R : Type} [Ring R] [Algebra ℂ R] {A B U V : R} {c : ℂ} (hc : U * B = c • (B * U)) :
      A * U * (B * V) = c • (A * B * (U * V)) := by
    rw [mul_assoc, ← mul_assoc U, hc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc]
  simp only [LinearMap.comp_apply, fibreMap_listProd, map_smul, smul_eq_mul] at he
  calc _ = ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s) (normalDir D j h t r s) M N *
        ((((Real.pi ^ (-((h * n : ℕ) : ℝ)) : ℝ) : ℂ) * coeff (Defect.clocks M) X) *
          (((Real.pi ^ (-((r * Dᶜ.card : ℕ) : ℝ)) : ℝ) : ℂ) * coeff (Defect.clocks N) Y)) := by
        rw [hn]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => by ring
    _ = _ := by
        rw [← he, h1, h2, hm h3, h4, ← map_mul, smul_mul_assoc, map_smul, map_smul,
          coeff_positionList, smul_eq_mul, smul_eq_mul, pow_add _ _ (κ * _)]
        ring

end Coefficients

section Edges

/-- **The shuffle of the one-forms of the edges.** The normal one-forms of the bulk edges are moved
to the right of all tangential ones. -/
theorem phase_eq (G : Graph n m) :
    phase D G h t r s (List.finRange m) = (-1) ^ (r * t * (G.edgeSet D)ᶜ.card +
      (r + s) * (h + t) * ∑ e ∈ (G.edgeSet D)ᶜ, (Finset.Ioi e).card) := by
  have h1 (l : List (Fin m)) : phase D G h t r s l =
      (-1) ^ (r * t * (l.filter fun e => e ∉ G.edgeSet D).length +
        (r + s) * (h + t) * laterPairs (fun e => e ∉ G.edgeSet D) l) := by
    induction l with
    | nil => simp [phase, laterPairs]
    | cons e l ih =>
      rw [phase, ih, laterPairs, List.filter_cons]
      by_cases he : e ∈ G.edgeSet D
      · simp [he]
      · simp only [he, ↓reduceIte, not_false_eq_true, decide_true, List.length_cons, ← pow_add]
        congr 1
        ring
  rw [h1, laterPairs_finRange, filter_bulk, List.length_map, List.length_finRange]
  congr 3
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **The orientation of a face of the box** is that of the coefficient of `dt_e`. -/
theorem Diagram.faceSign_eq (d : Diagram h t r s) (e : Fin (d.m+1)) :
    d.faceSign e = (-1) ^ e.val := by
  have hc := (clockDir_strictMono d.D (h := h) (t := t) (r := r) (s := s) (m := d.m+1)).injective
  have h1 := listProd_comm [clockDir d.D h t r s e] (positionList d.D (d.m+1) h t r s)
  have hw : totalWidth d.D h t r s = d.positionDegree := rfl
  rw [List.length_singleton, one_mul, positionList_length, hw,
    show listProd [clockDir d.D h t r s e] = Grassmann.ext (clockDir d.D h t r s) (θ e) by
      simp [listProd, ext_θ hc]] at h1
  have h2 : θ (d.dt e) * monomial (Finset.univ.erase (d.dt e)) = (-1 : ℂ) ^ d.positionDegree •
      (listProd (positionList d.D (d.m+1) h t r s) * Grassmann.ext (clockDir d.D h t r s)
        (θ e * monomial (Finset.univ.erase e))) := by
    rw [← d.erase e, ← listProd_monomial, ← mul_assoc, map_mul, ← mul_assoc,
      show θ (d.dt e) = Grassmann.ext (clockDir d.D h t r s) (θ e) from (ext_θ hc e).symm, h1,
      smul_mul_assoc]
  have h3 := coeff_positionList d.D (h := h) (t := t) (r := r) (s := s) Finset.univ
    (θ e * monomial (Finset.univ.erase e))
  rw [output_top] at h3
  rw [Diagram.faceSign, h2, map_smul, h3, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul, coeff_univ_θ_mul_eq]
  simp [coeff]

end Edges

end HTProof.Graph.Defect.Intrinsic
end
