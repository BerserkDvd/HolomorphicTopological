module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Universal.GraphCollisionForms
public import HTProof.Universal.GraphSplitBerezin

/-!
# The diagonal volume in the whole-graph collision

Layer U, statement U8(d). Separate the last vertex from the relative
coordinates in the Berezin integral. The test precedes the graph form,
so the last block of position differentials must cross all earlier blocks.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T : ℕ}

namespace Collision

open GraphDir

/-- The generators on the common position, with no time variables. -/
def root (j : GraphDir 1 0 H T) : GraphDir (n + 1) m H T :=
  Sum.elim (fun p => pos (Fin.last n) (ofLex p).2) Fin.elim0 (ofLex j)

/-- The non-root position generators and all time generators. -/
def rel (j : GraphDir n m H T) : GraphDir (n + 1) m H T :=
  Sum.elim (fun p => pos (ofLex p).1.castSucc (ofLex p).2) time (ofLex j)

theorem root_pos (i : Fin 1) (c : Fin H ⊕ₗ Fin T) :
    (root (pos i c) : GraphDir (n + 1) m H T) = pos (Fin.last n) c := rfl

theorem rel_pos (i : Fin n) (c : Fin H ⊕ₗ Fin T) :
    (rel (pos i c) : GraphDir (n + 1) m H T) = pos i.castSucc c := rfl

theorem rel_time (e : Fin m) :
    (rel (time e) : GraphDir (n + 1) m H T) = time e := rfl

theorem root_injective : Function.Injective (root (n := n) (m := m) (H := H) (T := T)) := by
  intro i j
  rcases GraphDir.cases i with ⟨v, c, rfl⟩ | ⟨e, _⟩
  · rcases GraphDir.cases j with ⟨w, d, rfl⟩ | ⟨e, _⟩
    · simp only [root_pos, pos_inj]
      exact fun h => ⟨Subsingleton.elim _ _, h.2⟩
    · exact Fin.elim0 e
  · exact Fin.elim0 e

theorem rel_injective : Function.Injective (rel (n := n) (m := m) (H := H) (T := T)) := by
  intro i j
  rcases GraphDir.cases i with ⟨v, c, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases GraphDir.cases j with ⟨w, d, rfl⟩ | ⟨e', rfl⟩ <;>
    simp [rel_pos, rel_time, pos_inj, time_inj, pos_ne_time, Ne.symm (pos_ne_time _ _ _)]

theorem disjoint (i : GraphDir 1 0 H T) (j : GraphDir n m H T) : root i ≠ rel j := by
  rcases GraphDir.cases i with ⟨v, c, rfl⟩ | ⟨e, _⟩
  · rcases GraphDir.cases j with ⟨w, d, rfl⟩ | ⟨e, rfl⟩
    · exact fun h => (Fin.castSucc_lt_last w).ne (pos_inj.mp h).1.symm
    · exact pos_ne_time _ _ _
  · exact Fin.elim0 e

theorem mem_root (K : Finset (Fin m)) (j : GraphDir 1 0 H T) :
    j ∈ fibreSet ∅ ↔ (root j : GraphDir (n + 1) m H T) ∈ fibreSet K := by
  rcases GraphDir.cases j with ⟨v, c, rfl⟩ | ⟨e, _⟩
  · exact iff_of_true (pos_mem_fibreSet _ _ _) (pos_mem_fibreSet _ _ _)
  · exact Fin.elim0 e

theorem mem_rel (K : Finset (Fin m)) (j : GraphDir n m H T) :
    j ∈ fibreSet K ↔ rel j ∈ fibreSet K := by
  rcases GraphDir.cases j with ⟨v, c, rfl⟩ | ⟨e, rfl⟩
  · exact iff_of_true (pos_mem_fibreSet _ _ _) (pos_mem_fibreSet _ _ _)
  · rw [rel_time, time_mem_fibreSet, time_mem_fibreSet]

theorem posList_rel :
    (posList : List (GraphDir (n + 1) m H T)) =
      (posList : List (GraphDir n m H T)).map rel ++
      (posList : List (GraphDir 1 0 H T)).map root := by
  simp only [posList, List.finRange_succ_last, List.finRange_zero, List.map_nil,
    List.nil_append, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_ofFn]
  rfl

private theorem ext_θ_prod {J J' : Type*} [LinearOrder J] [LinearOrder J'] {f : J → J'}
    (hf : Function.Injective f) (l : List J) :
    Grassmann.ext f (l.map Grassmann.θ).prod =
      ((l.map f).map Grassmann.θ).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, Grassmann.ext_θ hf]

private theorem θ_prod_comm {J : Type*} [LinearOrder J] (l l' : List J) :
    (l.map Grassmann.θ).prod * (l'.map Grassmann.θ).prod =
      (-1 : ℂ) ^ (l.length * l'.length) •
        ((l'.map Grassmann.θ).prod * (l.map Grassmann.θ).prod) := by
  unfold Grassmann.θ
  simpa only [List.map_map, List.length_map, Function.comp_def] using
    Grassmann.prod_mul_prod_comm (l.map fun j => Pi.single j (1 : ℂ))
      (l'.map fun j => Pi.single j (1 : ℂ))

theorem ext_rel_time (x : Grassmann (Fin m)) :
    Grassmann.ext (rel (n := n) (H := H) (T := T)) (Grassmann.ext time x) =
      Grassmann.ext time x := by
  have h : (Grassmann.ext (rel (n := n) (H := H) (T := T))).comp
      (Grassmann.ext (time (m := m))) = Grassmann.ext time := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ (Fin m)).ext fun e => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Pi.basisFun_apply, Grassmann.ext_ι, Grassmann.extLin_single rel_injective,
      Grassmann.extLin_single (show Function.Injective (time (n := n) (m := m) (H := H)
        (T := T)) from fun _ _ h => time_inj.mp h)]
    rw [Grassmann.extLin_single (fun _ _ h => time_inj.mp h)]
    rfl
  exact DFunLike.congr_fun h x

theorem root_mul_rel_refElt (K : Finset (Fin m)) :
    Grassmann.ext root (refElt 1 H T (∅ : Finset (Fin 0))) * Grassmann.ext rel (refElt n H T K)
      = (-1 : ℂ) ^ ((H + T) * ((H + T) * n)) • refElt (n + 1) H T K := by
  have h0 : Grassmann.monomial (∅ : Finset (Fin 0)) = 1 := by
    rw [Grassmann.monomial_eq_prod_θ _ Finset.card_empty, List.ofFn_zero, List.prod_nil]
  unfold refElt
  rw [h0, map_one, mul_one, ext_θ_prod root_injective, map_mul (Grassmann.ext rel),
    ext_θ_prod rel_injective, ext_rel_time, ← mul_assoc, θ_prod_comm, List.length_map,
    List.length_map, posList_length, posList_length, mul_one,
    posList_rel (n := n) (m := m), List.map_append,
    List.prod_append, smul_mul_assoc]

theorem coeff_root_mul_rel (K : Finset (Fin m)) (x : Grassmann (GraphDir 1 0 H T))
    (y : Grassmann (GraphDir n m H T)) :
    (Grassmann.coeff K ∘ₗ fibreMap (n + 1) m H T) (Grassmann.ext root x * Grassmann.ext rel y) =
      (-1 : ℂ) ^ ((H + T) * ((H + T) * n)) * ((Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T) x *
        (Grassmann.coeff K ∘ₗ fibreMap n m H T) y) := by
  have h := Grassmann.apply_ext_mul_ext root_injective rel_injective disjoint
    (Grassmann.coeff K ∘ₗ fibreMap (n + 1) m H T) (fibreSet K)
    (fun κ _ η => coeff_fibreMap_scale K κ η)
    (Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T) (fibreSet ∅)
    (fun κ _ η => coeff_fibreMap_scale ∅ κ η) (mem_root K)
    (Grassmann.coeff K ∘ₗ fibreMap n m H T) (fibreSet K)
    (fun κ _ η => coeff_fibreMap_scale K κ η) (mem_rel K)
    x (refElt 1 H T ∅) y (refElt n H T K)
  rw [coeff_fibreMap_refElt, coeff_fibreMap_refElt, root_mul_rel_refElt, map_smul,
    smul_eq_mul, coeff_fibreMap_refElt] at h
  have hπ : ((Real.pi ^ (-((H * 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((Real.pi ^ (-((H * (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
    congr 2
    push_cast
    ring
  rw [hπ] at h
  refine mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos Real.pi_pos (-((H * (n + 1) : ℕ) : ℝ))).ne') ?_
  rw [h]
  ring

theorem card_fibreSet (K : Finset (Fin m)) :
    (fibreSet K : Finset (GraphDir n m H T)).card = (H + T) * n + K.card := by
  have hdisj : Disjoint (posList : List (GraphDir n m H T)).toFinset (K.image time) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hj'
    exact time_notMem_posList e (List.mem_toFinset.mp hj)
  rw [fibreSet, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup posList_nodup,
    posList_length, Finset.card_image_of_injective _ (fun _ _ h => time_inj.mp h)]

theorem project_rel (K : Finset (Fin m)) (x : Grassmann (GraphDir 1 0 H T))
    {ι : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (hlen : l.length = (H + T) * n + K.card)
    (u : ι → GraphDir (n + 1) m H T → ℂ) (w : ι → GraphDir n m H T → ℂ)
    (hw : ∀ i j, u i (rel j) = w i j) :
    (Grassmann.coeff K ∘ₗ fibreMap (n + 1) m H T)
      (Grassmann.ext root x * (l.map fun i => ExteriorAlgebra.ι ℂ (u i)).prod) =
    (Grassmann.coeff K ∘ₗ fibreMap (n + 1) m H T)
      (Grassmann.ext root x * Grassmann.ext rel (l.map fun i => ExteriorAlgebra.ι ℂ (w i)).prod) := by
  let L := (Grassmann.coeff K ∘ₗ fibreMap (n + 1) m H T) ∘ₗ LinearMap.mulLeft ℂ
    (Grassmann.ext root x)
  refine Grassmann.apply_prod_project rel_injective L l hl (fun s y => ?_) u w hw
  let κ := Function.extend rel (fun _ => s) (1 : GraphDir (n + 1) m H T → ℂ)
  have hκ : κ ∘ root = (1 : GraphDir 1 0 H T → ℂ) := by
    funext j
    exact Function.extend_apply' (f := rel (n := n) (m := m) (H := H) (T := T))
      (fun _ => s) (1 : GraphDir (n + 1) m H T → ℂ) (root j) fun ⟨i, hi⟩ => disjoint j i hi.symm
  have hx : Grassmann.scale κ (Grassmann.ext root x) = Grassmann.ext root x := by
    rw [Grassmann.scale_ext root_injective, hκ, Grassmann.scale_one]
  have h := coeff_fibreMap_scale K κ (Grassmann.ext root x * y)
  rw [map_mul, hx, Grassmann.prod_extend_one rel_injective _ _ _ (mem_rel K),
    Finset.prod_const, card_fibreSet, ← hlen] at h
  exact h

/-- Pull a position form back to one common position. -/
noncomputable def pull : Grassmann (PosDir (n + 1) H T) →ₐ[ℂ] Grassmann (GraphDir 1 0 H T) :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (PosDir (n + 1) H T)).constr ℂ
    fun j => Pi.single (pos 0 (ofLex j).2) (1 : ℂ))

theorem pull_θ (j : PosDir (n + 1) H T) :
    pull (Grassmann.θ j) = Grassmann.θ (pos 0 (ofLex j).2) := by
  rw [pull, Grassmann.θ, ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  rfl

theorem posEmbed_identify (x : Grassmann (PosDir (n + 1) H T)) :
    posEmbed (m := m) (Grassmann.identify diagDir x) = Grassmann.ext root (pull x) := by
  have h : (posEmbed (m := m) (n := n + 1) (H := H) (T := T)).comp
      (Grassmann.identify diagDir) = (Grassmann.ext root).comp pull := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change posEmbed (m := m) (Grassmann.identify diagDir (Grassmann.θ j)) =
      Grassmann.ext root (pull (Grassmann.θ j))
    rw [Grassmann.identify_θ, posEmbed_θ, pull_θ, Grassmann.ext_θ root_injective]
    rfl
  exact DFunLike.congr_fun h x

theorem posE_rel (G : Graph (n + 1) m) (e : Fin m) (c : Fin H ⊕ Fin T)
    (j : GraphDir n m H T) : G.lift.posE e c (rel j) = G.posE e c j := by
  have hroot : posVec (Fin.last n) (toLex c) (rel j) = 0 := by
    exact Pi.single_eq_of_ne (show rel j ≠ root (pos (0 : Fin 1) (toLex c)) from
      (disjoint _ _).symm) _
  rw [Graph.posE, Graph.posE, Fin.sum_univ_castSucc, Pi.add_apply, Pi.smul_apply, hroot,
    smul_zero, add_zero, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hinc : G.lift.incidence e v.castSucc = G.incidence e v := by simp [Graph.incidence, Graph.lift]
  have hp : Grassmann.extLin rel (posVec v (toLex c) : GraphDir n m H T → ℂ) =
      posVec v.castSucc (toLex c) := Grassmann.extLin_single rel_injective _ _
  rw [Pi.smul_apply, Pi.smul_apply, hinc, ← hp, Grassmann.extLin_apply rel_injective]

theorem timeVec_rel (e : Fin m) (j : GraphDir n m H T) : timeVec e (rel j) = timeVec e j := by
  have ht : Grassmann.extLin rel (timeVec e : GraphDir n m H T → ℂ) =
      timeVec e := Grassmann.extLin_single rel_injective _ _
  rw [← ht, Grassmann.extLin_apply rel_injective]

end Collision

/-- The volume coefficient of the diagonal pullback of a test monomial.
The sign moves the diagonal block past the relative positions. -/
noncomputable def diagonalVolume (I : Finset (PosDir (n + 1) H T)) : ℂ :=
  (-1 : ℂ) ^ ((H + T) * ((H + T) * n)) *
    (Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T) (Collision.pull (Grassmann.monomial I))

theorem Graph.lift_slotConst_diag (G : Graph (n + 1) (m + 1)) (hl : G.Laman H T)
    (e : Fin (m + 1)) (I : Finset (PosDir (n + 1) H T)) (D : Finset (Slot (m + 1) H T)) :
    G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D =
      diagonalVolume I * G.slotConst
        (Grassmann.coeff (Finset.univ.erase e) ∘ₗ fibreMap n (m + 1) H T) D := by
  let K := Finset.univ.erase e
  let u := fun i : Slot (m + 1) H T =>
    if i ∈ D then (timeVec i.1 : GraphDir (n + 1) (m + 1) H T → ℂ) else G.lift.posE i.1 i.2
  let w := fun i : Slot (m + 1) H T =>
    if i ∈ D then (timeVec i.1 : GraphDir n (m + 1) H T → ℂ) else G.posE i.1 i.2
  have hlen : (slotList (m + 1) H T).length = (H + T) * n + K.card := by
    rw [← List.toFinset_card_of_nodup slotList_nodup, slotList_toFinset]
    simp only [K, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, Fintype.card_prod, Fintype.card_sum, G.laman_slot_count hl]
  have hw : ∀ i j, u i (Collision.rel j) = w i j := by
    intro i j
    unfold u w
    split_ifs
    · exact Collision.timeVec_rel _ _
    · exact Collision.posE_rel G _ _ _
  have h := G.lift_slotForm_diag hl e D (Grassmann.monomial I)
  have hp := Collision.project_rel K (Collision.pull (Grassmann.monomial I))
    _ slotList_nodup hlen u w hw
  rw [Collision.coeff_root_mul_rel, ← mul_assoc] at hp
  simp only [testAgainst, Graph.slotForm, Graph.slotConst, testFunctional, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    Collision.posEmbed_identify, diagonalVolume, u, w, K] at h hp ⊢
  exact h.trans hp

end HTProof
