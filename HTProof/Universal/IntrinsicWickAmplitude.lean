module

public import HTProof.Universal.IntrinsicWickOrder
public import HTProof.Universal.ParametrixHeatBase
public import HTProof.Universal.WickOrderSigns

/-!
# Mixed graphs in the order of Wick's theorem

Layer U, for section 7 of `SPEC.md`. A graph has bulk and defect vertices. Let `N` be the number of
its position directions. The form of an edge is `𝒫_e = K_e + dt_e P_e`, where `K_e` is the heat
kernel and `P_e` the propagator at a fixed time, of the bulk or of the defect (`edge_parts`,
`parts_bulk`, `parts_defect`). Let `r_e` be the degree of `P_e`, one less than the dimension of the
bulk or of the defect.

The integrand of the raw amplitude is the coefficient of all the differentials in `a 𝒫_1 ⋯ 𝒫_m`.
With the sign `mixedOrder` it is the coefficient of the differentials of the positions in

  `P_1 ⋯ P_m a`   (`mixedOrder_density`).

With the sign `mixedMaster` the integrand of the anomaly, that is, of the upper faces and the term
with `da`, is `(-1)^N` times the same coefficient in

  `∑_e (-1)^(∑_{j<e} r_j) P_1 ⋯ K_e ⋯ P_m a + (-1)^(∑_j r_j) P_1 ⋯ P_m da`

(`Diagram.mixedMaster_face`, `Diagram.mixedMaster_kinetic`; for the integrals
`Diagram.mixedMaster_anomalyAt`). So these are the signs of Wick's theorem for mixed graphs, as
`wickOrder` and `masterOrder` are for bulk graphs. They agree with these for graphs without defect
vertices (`mixedSigns_bulk`), and with those of the dimension of the defect for graphs without bulk
vertices (`mixedSigns_defect`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann
open scoped Classical

variable {J : Type} [LinearOrder J]

/-- The algebra map which sets the generator `θ j` to zero. -/
def without (j : J) : Grassmann J →ₐ[ℂ] Grassmann J := scale fun i => if i = j then 0 else 1

theorem without_θ {i j : J} (hij : i ≠ j) : without i (θ j) = θ j := by
  rw [without, θ, scale_ι, mul_single, map_smul, ite_eq_right hij.symm, one_smul]

theorem contract_without {j : J} {x : Grassmann J} (hx : without j x = x) : contract j x = 0 := by
  rw [← hx, without, contract_scale, ite_eq_left rfl, zero_smul]

variable [Fintype J]

/-- A form without the generator `θ j` has no coefficient at a monomial which contains it. -/
theorem coeff_without {j : J} {x : Grassmann J} (hx : without j x = x) {S : Finset J}
    (hj : j ∈ S) : coeff S x = 0 := by
  rw [← hx, without, coeff_scale, Finset.prod_eq_zero hj (by simp), zero_mul]

/-- The coefficient at a monomial with the last generator `θ j`. -/
theorem coeff_mul_θ {S : Finset J} {j : J} (hj : ∀ i ∈ S, i < j) (x : Grassmann J) :
    coeff (insert j S) (x * θ j) = coeff S x := by
  have hs : (insert j S).sort = S.sort ++ [j] := by
    refine (Finset.sortedLT_sort _).eq_of_mem_iff ?_ fun i => by simp [or_comm]
    refine (List.pairwise_append.mpr ⟨(Finset.sortedLT_sort _).pairwise, by simp, ?_⟩).sortedLT
    simpa using hj
  have hm : monomial S * θ j = monomial (insert j S) := by
    simp [monomial_sorted, hs]
  have h := eq_mul_coeff_of_scale (coeff (insert j S) ∘ₗ LinearMap.mulRight ℂ (θ j)) S
    (fun κ hκ a => by
      have h := coeff_scale κ (insert j S) (a * θ j)
      rw [map_mul, θ, scale_ι, mul_single, map_smul, mul_smul_comm, map_smul, smul_eq_mul,
        Finset.prod_insert fun h => lt_irrefl _ (hj j h), mul_assoc] at h
      exact mul_left_cancel₀ (hκ j) h) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h
  rw [h, hm]
  simp [coeff]

/-- **Extraction of the generators `θ (w k)`** from an ordered product of factors
`Z k + θ (w k) Y k`. The forms `Y k`, in their order, come in front of the remaining factor `A`. -/
theorem coeff_extract {m : ℕ} {w : Fin m → J} (hw : StrictMono w) {Z Y : Fin m → Grassmann J}
    {r : Fin m → ℕ} (hZ : ∀ i k, without (w i) (Z k) = Z k)
    (hY : ∀ i k, without (w i) (Y k) = Y k) (hr : ∀ k, HasParity (r k) (Y k)) {S T : Finset J}
    (hS : ∀ j ∈ S, ∀ i, j < w i) (hT : ∀ j, j ∈ T ↔ j ∈ S ∨ ∃ i, j = w i) {A : Grassmann J}
    (hA : ∀ i, without (w i) A = A) :
    coeff T (A * (List.ofFn fun k => Z k + θ (w k) * Y k).prod) =
      (-1 : ℂ) ^ (∑ k, r k * (S.card + k)) * coeff S ((List.ofFn Y).prod * A) := by
  induction m generalizing S A with
  | zero =>
    rw [show T = S from Finset.ext fun j => by simp [hT]]
    simp
  | succ m ih =>
    have h0 : ∀ j ∈ S, j < w 0 := fun j hj => hS j hj 0
    -- the factor `0`, after the generators of the other factors have been extracted
    have h1 (B : Grassmann J) (hB : without (w 0) B = B) :
        coeff (insert (w 0) S) (B * (Z 0 + θ (w 0) * Y 0)) =
          (-1 : ℂ) ^ (r 0 * S.card) * coeff S (Y 0 * B) := by
      rw [mul_add, map_add, coeff_without (by rw [map_mul, hB, hZ]) (Finset.mem_insert_self _ S),
        zero_add, θ_mul, (hr 0).involute_eq, smul_mul_assoc, mul_smul_comm, ← mul_assoc, map_smul,
        coeff_mul_θ h0, (hr 0).apply_comm (coeff_dilate (-1) S), smul_eq_mul, ← mul_assoc,
        ← pow_add]
      congr 1
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]
      tauto
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc,
      ih (w := fun k => w k.succ) (Z := fun k => Z k.succ) (Y := fun k => Y k.succ)
        (r := fun k => r k.succ) (S := insert (w 0) S)
        (fun i k h => hw (Fin.succ_lt_succ_iff.mpr h)) (fun i k => hZ _ _) (fun i k => hY _ _)
        (fun k => hr _) (fun j hj i => ?_)
        (fun j => by rw [hT, Fin.exists_fin_succ, Finset.mem_insert, or_left_comm, or_assoc])
        (fun i => ?_), ← mul_assoc, h1 _ ?_,
      Finset.card_insert_of_notMem fun h => lt_irrefl _ (h0 _ h), List.ofFn_succ, List.prod_cons,
      Fin.sum_univ_succ, ← mul_assoc, ← mul_assoc, ← pow_add]
    · congr 2
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Fin.val_succ]; ring
    · simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, hY, hA]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw (Fin.succ_pos i)
      · exact hS j hj _
    · simp only [map_mul, map_add, hA, hZ, hY, without_θ (hw.injective.ne (Fin.succ_ne_zero i))]

omit [Fintype J] in
/-- A generator in front of an ordered product is moved to the factor `e`. -/
theorem θ_mul_prod {m : ℕ} {P : Fin m → Grassmann J} {q : Fin m → ℕ}
    (hP : ∀ k, HasParity (q k) (P k)) (e : Fin m) (j : J) (A : Grassmann J) :
    θ j * (A * (List.ofFn P).prod) = (-1 : ℂ) ^ (∑ k ∈ Finset.Iio e, q k) •
      (involute A * (List.ofFn fun k => if k = e then θ j * P k else P k).prod) := by
  rw [← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  induction m generalizing A with
  | zero => exact e.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc A]
    refine Fin.cases ?_ (fun e => ?_) e
    · simp [List.ofFn_succ, ← mul_assoc, θ_mul j A]
    · rw [ih (fun k => hP k.succ) e, map_mul, (hP 0).involute_eq]
      simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.succ_pos, ite_true,
        Fin.succ_lt_succ_iff, Fin.succ_inj, (Fin.succ_ne_zero e).symm, ite_false, pow_add,
        mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, mul_comm ((-1 : ℂ) ^ q 0)]

end HTProof.Grassmann

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory
open scoped Classical

section Signs

/-- The number of even entries has the parity of the sum of the entries, each plus one. -/
theorem even_entries {m : ℕ} (d : Fin m → ℕ) :
    (-1 : ℂ) ^ (∑ k, if Even (d k) then 1 else 0) = (-1) ^ ∑ k, reduced d k := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => neg_one_pow_congr ?_
  by_cases hk : Even (d k) <;> simp [reduced, hk, Nat.even_add_one]

theorem phase_entries {m : ℕ} (d : Fin m → ℕ) :
    (-1 : ℂ) ^ (phaseCount (List.ofFn d) + (∑ k, if Even (d k) then 1 else 0).choose 2) =
      (-1) ^ ∑ k, reduced d k * k := by
  induction m with
  | zero => simp [phaseCount]
  | succ m ih =>
    have h1 : (List.ofFn fun k : Fin m => d k.succ).sum + m = ∑ k : Fin m, (d k.succ + 1) := by
      simp [List.sum_ofFn, Finset.sum_add_distrib]
    have h2 : ∑ k : Fin (m+1), reduced d k * k =
        ∑ k : Fin m, (d k.succ + 1) * k + ∑ k : Fin m, (d k.succ + 1) := by
      simp [Fin.sum_univ_succ, reduced, mul_add, Finset.sum_add_distrib]
    have h3 := ih fun k => d k.succ
    have h4 := even_entries fun k : Fin m => d k.succ
    simp only [reduced] at h3 h4
    rw [h2, pow_add _ _ (∑ k : Fin m, (d k.succ + 1)), ← h3, List.ofFn_succ, phaseCount,
      List.length_ofFn, h1, Fin.sum_univ_succ]
    by_cases h0 : Even (d 0)
    · rw [ite_eq_left h0, add_comm 1, Nat.choose_succ_succ, Nat.choose_one_right, ← h4, ← pow_add]
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul, h0]
      tauto
    · rw [ite_eq_right h0, zero_add, ← pow_add]
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul, h0]
      tauto

variable {n m : ℕ} (D : Finset (Fin n)) (E : Finset (Fin m)) (h t r s : ℕ)

theorem evenEdges_eq :
    evenEdges E h t r s = ∑ e, if Even (edgeDegree E h t r s e) then 1 else 0 := by
  have he (e : Fin m) : (if Even (edgeDegree E h t r s e) then 1 else 0) =
      if e ∈ E then if Even (h+t) then 1 else 0 else if Even (h+r+(t+s)) then 1 else 0 := by
    unfold edgeDegree
    split_ifs <;> rfl
  simp [he, evenEdges, Finset.sum_ite, ← Finset.compl_filter]

theorem oddVertices_parity :
    (-1 : ℂ) ^ oddVertices D h t r s = (-1) ^ totalWidth D h t r s := by
  have hn : totalWidth D h t r s = (h+t) * D.card + (h+r+(t+s)) * Dᶜ.card :=
    calc (h+t) * n + (r+s) * Dᶜ.card
      _ = (h+t) * (D.card + Dᶜ.card) + (r+s) * Dᶜ.card := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      _ = _ := by ring
  rw [hn, oddVertices]
  refine neg_one_pow_congr ?_
  rw [Nat.even_add (n := _ * _), Nat.even_mul, Nat.even_mul]
  generalize D.card = a, Dᶜ.card = b
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s)) <;> simp [hp, hd, Nat.even_add]

/-- The sign of the amplitude: the propagator of the edge `e`, whose degree has the parity of
`reduced`, passes the `N` differentials of the positions and the times of the `e` earlier edges. -/
theorem mixedOrder_eq : mixedOrder D E h t r s =
    (-1) ^ ∑ e, reduced (edgeDegree E h t r s) e * (totalWidth D h t r s + e) := by
  have h1 := even_entries (edgeDegree E h t r s)
  have h2 := phase_entries (edgeDegree E h t r s)
  rw [← evenEdges_eq] at h1 h2
  rw [List.ofFn_eq_map, ← degrees] at h2
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [mixedOrder, wickPhase, pow_add, ← mul_assoc, ← pow_add, h2, pow_mul, h1, ← pow_mul, pow_mul',
    oddVertices_parity, ← pow_mul', ← pow_add, add_comm]

/-- The sign of the anomaly in terms of the sign of the amplitude. -/
theorem mixedMaster_eq : mixedMaster D E h t r s =
    -((-1) ^ (∑ e, reduced (edgeDegree E h t r s) e) * mixedOrder D E h t r s) := by
  rw [← even_entries, ← evenEdges_eq, mixedMaster, mixedOrder, Nat.choose_succ_succ,
    Nat.choose_one_right]
  ring

/-- If the forms of all edges have degree `d` and the positions of all vertices have dimension `d`,
the signs are those of a theory in dimension `d`. -/
theorem mixedSigns_uniform {d : ℕ} (he : ∀ e, edgeDegree E h t r s e = d)
    (hN : totalWidth D h t r s = d * n) :
    mixedOrder D E h t r s = wickOrder d m ∧ mixedMaster D E h t r s = masterOrder d m := by
  have h1 : ∑ e : Fin m, reduced (edgeDegree E h t r s) e * (totalWidth D h t r s + e) =
      d * (d+1) * (m * n) + (d+1) * (m * (m-1) / 2) := by
    simp only [reduced, he, hN, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => i),
      Finset.sum_range_id]
    ring
  have h2 : mixedOrder D E h t r s = wickOrder d m := by
    rw [mixedOrder_eq, h1, pow_add, ((Nat.even_mul_succ_self d).mul_right _).neg_one_pow, one_mul,
      wickOrder]
  have h3 : m * (m+1) / 2 = m + m * (m-1) / 2 := by
    have hc := Nat.choose_succ_succ' m 1
    rwa [Nat.choose_one_right, Nat.choose_two_right, Nat.choose_two_right, Nat.add_sub_cancel,
      mul_comm (m+1)] at hc
  refine ⟨h2, ?_⟩
  rw [mixedMaster_eq, h2, wickOrder, masterOrder, h3, mul_add, pow_add]
  simp [reduced, he, mul_comm]

/-- For a graph without defect vertices the signs are those of the bulk theory. -/
theorem mixedSigns_bulk :
    mixedOrder (∅ : Finset (Fin n)) (∅ : Finset (Fin m)) h t r s = wickOrder (h+r+(t+s)) m ∧
      mixedMaster (∅ : Finset (Fin n)) (∅ : Finset (Fin m)) h t r s =
        masterOrder (h+r+(t+s)) m :=
  mixedSigns_uniform _ _ h t r s (fun e => by simp [edgeDegree]) (by simp [totalWidth]; ring)

/-- For a graph without bulk vertices and bulk edges they are those of the theory on the defect. -/
theorem mixedSigns_defect :
    mixedOrder (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin m)) h t r s =
        wickOrder (h+t) m ∧
      mixedMaster (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin m)) h t r s =
        masterOrder (h+t) m :=
  mixedSigns_uniform _ _ h t r s (fun e => by simp [edgeDegree]) (by simp [totalWidth])

end Signs

section Parts

variable {n m h t r s H T : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

/-- The propagator of the edge `e` at a fixed time: the coefficient of `dt_e` in its form, with
`dt_e` on the left as in `propagatorP`. -/
def propagatorPart (h t r s : ℕ) (e : Fin m) : Form (X n m h t r s) (Dir D m h t r s) := fun q =>
  Grassmann.contract (clockDir D h t r s e) (edge D G E h t r s e 0 q)

/-- The heat kernel of the edge `e` at a fixed time: the part of its form without `dt_e`, as in
`propagatorK`. -/
def heatPart (h t r s : ℕ) (e : Fin m) : Form (X n m h t r s) (Dir D m h t r s) := fun q =>
  edge D G E h t r s e 0 q - θ (clockDir D h t r s e) * propagatorPart D G E h t r s e q

/-- The form of an edge is its heat kernel plus `dt_e` times its propagator. -/
theorem edge_parts (e : Fin m) (q : X n m h t r s) : edge D G E h t r s e 0 q =
    heatPart D G E h t r s e q + θ (clockDir D h t r s e) * propagatorPart D G E h t r s e q :=
  (sub_add_cancel _ _).symm

theorem without_clockDir (i : Fin m) :
    without (clockDir D h t r s i) = scale (eraseTime i ∘ Subtype.val) := by
  refine congrArg scale (funext fun j => ?_)
  by_cases hj : j = clockDir D h t r s i <;>
    simp_all [eraseTime, clockDir, Subtype.ext_iff]

/-- The restriction of a form in the positions contains no `dt_i`. -/
theorem without_pullForm (i : Fin m) (y : Grassmann (PosDir n (h+r) (t+s))) :
    without (clockDir D h t r s i) (pullForm D m h t r s y) = pullForm D m h t r s y := by
  rw [without_clockDir]
  exact (relabel_scale Subtype.val _ (posEmbed y)).symm.trans (congrArg _ (erase_pos i y))

theorem without_tangentTest (i : Fin m) (y : Grassmann (PosDir n h t)) :
    without (clockDir D h t r s i) (tangentTest D m h t r s y) = tangentTest D m h t r s y := by
  have hp (a : PosDir n h t) : eraseTime i (leftDir D m h t r s (Sum.inlₗ a)).val = 1 :=
    ite_eq_right (GraphDir.pos_ne_time (H := h+r) (T := t+s) (ofLex a).1 _ i)
  rw [without_clockDir, tangentTest, AlgHom.comp_apply, scale_ext (left_inj D)]
  exact congrArg _ (scale_posEmbed _ hp y)

private theorem edge_formula {F : Grassmann (GraphDir n m H T) →ₐ[ℂ] Grassmann (Dir D m h t r s)}
    (hF : ∀ i y, without (clockDir D h t r s i) (F (posEmbed y)) = F (posEmbed y))
    (hθ : ∀ i, F (θ (GraphDir.time i)) = θ (clockDir D h t r s i))
    (x : Fin n → Space H T) {τ : Fin m → ℝ} {e : Fin m} (he : 0 < τ e) {q : X n m h t r s}
    (hq : edge D G E h t r s e 0 q = F (G.edgeProp x τ e)) :
    heatPart D G E h t r s e q =
        F (posEmbed (G.parametrixPull e (propagatorK (x (G.src e) - x (G.tgt e), τ e)))) ∧
      propagatorPart D G E h t r s e q =
        F (posEmbed (G.parametrixPull e (propagatorP (x (G.src e) - x (G.tgt e), τ e)))) := by
  rw [G.edgeProp_split x e he, ← G.parametrixPull_heatBase, ← G.parametrixPull_heat e _ he, map_add,
    map_mul, hθ] at hq
  have hp : propagatorPart D G E h t r s e q =
      F (posEmbed (G.parametrixPull e (propagatorP (x (G.src e) - x (G.tgt e), τ e)))) := by
    rw [propagatorPart, hq, map_add, contract_θ_mul, contract_without (hF e _),
      contract_without (hF e _), ite_eq_left rfl, one_smul, mul_zero, sub_zero, zero_add]
  exact ⟨by rw [heatPart, hp, hq, add_sub_cancel_right], hp⟩

variable {E} {e : Fin m} {q : X n m h t r s} (hq : 0 < q.2 e)

include hq

/-- On a bulk edge the two parts are the heat kernel and the propagator of the bulk, restricted to
the directions which are free on the defect. -/
theorem parts_bulk (he : e ∉ E) :
    heatPart D G E h t r s e q = pullForm D m h t r s (G.parametrixPull e
        (propagatorK (q.1 (G.src e) - q.1 (G.tgt e), q.2 e))) ∧
      propagatorPart D G E h t r s e q = pullForm D m h t r s (G.parametrixPull e
        (propagatorP (q.1 (G.src e) - q.1 (G.tgt e), q.2 e))) := by
  refine edge_formula D G E (F := ExteriorAlgebra.map (proj D m h t r s)) (without_pullForm D)
    (fun i => ?_) q.1 hq ?_
  · rw [θ, θ, ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    change (Pi.single (GraphDir.time i) 1 : J n m h t r s → ℂ) j.val = _
    simp only [Pi.single_apply, clockDir, Subtype.ext_iff]
    split_ifs <;> rfl
  · rw [edge, ite_eq_right he]
    exact Defect.edge D G e 0 hq

/-- On a defect edge the two parts are the heat kernel and the propagator of the defect. -/
theorem parts_defect (he : e ∈ E) :
    heatPart D G E h t r s e q = tangentTest D m h t r s (G.parametrixPull e
        (propagatorK ((tangentPoint q).1 (G.src e) - (tangentPoint q).1 (G.tgt e), q.2 e))) ∧
      propagatorPart D G E h t r s e q = tangentTest D m h t r s (G.parametrixPull e
        (propagatorP ((tangentPoint q).1 (G.src e) - (tangentPoint q).1 (G.tgt e), q.2 e))) := by
  refine edge_formula D G E (F := Grassmann.ext (leftDir D m h t r s)) (without_tangentTest D)
    (fun i => ext_θ (left_inj D) _) (tangentPoint q).1 hq ?_
  rw [edge, ite_eq_left he, Grassmann.ext, ← left_eq]
  exact tangent_edge D G e _ hq

/-- The two parts contain no `dt_i`: they do not change when it is set to zero. -/
theorem parts_without (i : Fin m) :
    without (clockDir D h t r s i) (heatPart D G E h t r s e q) = heatPart D G E h t r s e q ∧
      without (clockDir D h t r s i) (propagatorPart D G E h t r s e q) =
        propagatorPart D G E h t r s e q := by
  by_cases he : e ∈ E
  · rw [(parts_defect D G hq he).1, (parts_defect D G hq he).2]
    exact ⟨without_tangentTest D i _, without_tangentTest D i _⟩
  · rw [(parts_bulk D G hq he).1, (parts_bulk D G hq he).2]
    exact ⟨without_pullForm D i _, without_pullForm D i _⟩

theorem edge_vectors : ∃ (c : ℂ) (l : List (Dir D m h t r s → ℂ)),
    l.length = edgeDegree E h t r s e ∧
      edge D G E h t r s e 0 q = c • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  unfold edge edgeDegree
  split_ifs <;> exact ⟨_, _, vecsAlong_length _ _ q, propagatorAlong_apply _ _ _ (p := q) hq⟩

/-- The heat kernel of an edge has the parity of the degree of its form, and the propagator that of
the degree minus one. -/
theorem parts_parity : HasParity (edgeDegree E h t r s e) (heatPart D G E h t r s e q) ∧
    HasParity (reduced (edgeDegree E h t r s) e) (propagatorPart D G E h t r s e q) := by
  obtain ⟨c, l, hl, hc⟩ := edge_vectors D G (E := E) hq
  have he : HasParity (edgeDegree E h t r s e) (edge D G E h t r s e 0 q) := by
    rw [hc, ← hl]
    exact HasParity.smul (dilate_prod _ _) c
  have hp : HasParity (reduced (edgeDegree E h t r s) e) (propagatorPart D G E h t r s e q) :=
    (he.congr (by simp [reduced, Nat.even_add])).contract _
  exact ⟨he.sub (((hasParity_θ _).mul hp).congr (by simp [reduced, Nat.even_add])), hp⟩

/-- An edge of degree zero has no propagator. -/
theorem propagatorPart_eq_zero (h0 : edgeDegree E h t r s e = 0) :
    propagatorPart D G E h t r s e q = 0 := by
  obtain ⟨c, l, hl, hc⟩ := edge_vectors D G (E := E) hq
  rw [propagatorPart, hc, List.eq_nil_of_length_eq_zero (hl.trans h0), List.map_nil, List.prod_nil,
    map_smul, contract_one, smul_zero]

end Parts

section Coefficients

variable {n m h t r s : ℕ} (D : Finset (Fin n))

theorem clockDir_strictMono : StrictMono (clockDir D h t r s : Fin m → Dir D m h t r s) :=
  fun _ _ he => Sum.Lex.inr_strictMono he

theorem mem_positions {j : Dir D m h t r s} :
    j ∈ output D h t r s ∅ ↔ ∀ e, j ≠ clockDir D h t r s e := by
  simp [output, clockDir, Subtype.ext_iff]

/-- The position directions come before the times. -/
theorem lt_clockDir {j : Dir D m h t r s} (hj : j ∈ output D h t r s ∅) (i : Fin m) :
    j < clockDir D h t r s i := by
  obtain ⟨j, hk⟩ := j
  rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩
  · exact Sum.Lex.sep _ _
  · exact absurd rfl ((mem_positions D).mp hj e)

/-- The number of position directions. -/
theorem card_positions : (output D h t r s (∅ : Finset (Fin m))).card = totalWidth D h t r s := by
  have h1 : (output D h t r s (∅ : Finset (Fin m)))ᶜ =
      Finset.univ.map ⟨_, (clockDir_strictMono D).injective⟩ := by
    ext j
    simp [mem_positions, eq_comm]
  have h2 := congrArg Finset.card h1
  have h3 := Finset.card_add_card_compl (output D h t r s (∅ : Finset (Fin m)))
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h2
  rw [h2, dir_card] at h3
  exact Nat.add_right_cancel h3

/-- The coefficient of all the differentials, for a test form times an ordered product of factors
`Z k + dt_k Y k`. -/
theorem coeff_edges {Z Y : Fin m → Grassmann (Dir D m h t r s)} {q : Fin m → ℕ}
    (hZ : ∀ i k, without (clockDir D h t r s i) (Z k) = Z k)
    (hY : ∀ i k, without (clockDir D h t r s i) (Y k) = Y k) (hq : ∀ k, HasParity (q k) (Y k))
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    coeff Finset.univ (pullForm D m h t r s a *
        (List.ofFn fun k => Z k + θ (clockDir D h t r s k) * Y k).prod) =
      (-1) ^ (∑ k, q k * (totalWidth D h t r s + k)) *
        coeff (output D h t r s ∅) ((List.ofFn Y).prod * pullForm D m h t r s a) := by
  rw [← card_positions (m := m)]
  exact coeff_extract (clockDir_strictMono D) hZ hY hq (fun j hj => lt_clockDir D hj)
    (fun j => by simpa [mem_positions] using (em (∃ i, j = clockDir D h t r s i)).symm)
    fun i => without_pullForm D i a

variable (G : Graph n m) (E : Finset (Fin m)) {x : X n m h t r s} (hx : ∀ e, 0 < x.2 e)
  (a : Grassmann (PosDir n (h+r) (t+s)))

/-- The heat kernel on the edge `e` and the propagators on the other edges. -/
def facePart (h t r s : ℕ) (e j : Fin m) : Form (X n m h t r s) (Dir D m h t r s) :=
  if j = e then heatPart D G E h t r s j else propagatorPart D G E h t r s j

theorem product_parts (x : X n m h t r s) : product D G E h t r s 0 x =
    (List.ofFn fun e => heatPart D G E h t r s e x +
      θ (clockDir D h t r s e) * propagatorPart D G E h t r s e x).prod := by
  simp only [product, Pi.list_prod_apply, List.map_ofFn, Function.comp_def, Pi.zero_apply,
    ← edge_parts]

include hx

/-- The sign `mixedOrder` moves the propagators in front of the test form and the times out of the
product. -/
theorem mixedOrder_coeff : mixedOrder D E h t r s *
      coeff Finset.univ (pullForm D m h t r s a * product D G E h t r s 0 x) =
    coeff (output D h t r s ∅)
      ((List.ofFn fun e => propagatorPart D G E h t r s e x).prod * pullForm D m h t r s a) := by
  rw [product_parts, coeff_edges D (fun i k => (parts_without D G (hx k) i).1)
    (fun i k => (parts_without D G (hx k) i).2) (fun k => (parts_parity D G (hx k)).2),
    mixedOrder_eq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The same for the sign `mixedMaster` and the differential `dt_e` in front. When `dt_e` is moved
to the edge `e`, it leaves the heat kernel of this edge. -/
theorem mixedMaster_coeff (e : Fin m) : mixedMaster D E h t r s * ((-1) ^ totalWidth D h t r s *
      coeff Finset.univ (θ (clockDir D h t r s e) *
        (pullForm D m h t r s a * product D G E h t r s 0 x))) =
    (-1) ^ totalWidth D h t r s * ((-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t r s) j) *
      coeff (output D h t r s ∅) ((List.ofFn fun j => facePart D G E h t r s e j x).prod *
        pullForm D m h t r s a)) := by
  have hP (k : Fin m) : HasParity (edgeDegree E h t r s k) (heatPart D G E h t r s k x +
      θ (clockDir D h t r s k) * propagatorPart D G E h t r s k x) :=
    (parts_parity D G (hx k)).1.add (((hasParity_θ _).mul (parts_parity D G (hx k)).2).congr
      (by simp [reduced, Nat.even_add]))
  have hY (k : Fin m) : HasParity (reduced (edgeDegree E h t r s) k + if k = e then 1 else 0)
      (facePart D G E h t r s e k x) := by
    unfold facePart
    split_ifs
    · exact (parts_parity D G (hx k)).1.congr (by simp [reduced, Nat.even_add])
    · exact (parts_parity D G (hx k)).2
  have hZ (k : Fin m) : (if k = e then θ (clockDir D h t r s e) * (heatPart D G E h t r s k x +
        θ (clockDir D h t r s k) * propagatorPart D G E h t r s k x)
      else heatPart D G E h t r s k x + θ (clockDir D h t r s k) *
        propagatorPart D G E h t r s k x) = (if k = e then 0 else heatPart D G E h t r s k x) +
        θ (clockDir D h t r s k) * facePart D G E h t r s e k x := by
    unfold facePart
    split_ifs with hk
    · rw [hk, mul_add, ← mul_assoc, θ_mul_self, zero_mul, add_zero, zero_add]
    · rfl
  have ha : involute (pullForm D m h t r s a) = pullForm D m h t r s (involute a) := by
    rw [pullForm, AlgHom.comp_apply, AlgHom.comp_apply, posEmbed, involute_map, involute_map]
  rw [product_parts, θ_mul_prod hP e, funext hZ, ha, map_smul, smul_eq_mul, coeff_edges D ?_ ?_ hY,
    ← ha, (HasParity.prod hY).apply_involute (coeff_dilate (-1) _), card_positions, mixedMaster_eq,
    mixedOrder_eq]
  · have h1 : ∑ k : Fin m, (reduced (edgeDegree E h t r s) k + if k = e then 1 else 0) *
        (totalWidth D h t r s + k) = ∑ k : Fin m, reduced (edgeDegree E h t r s) k *
          (totalWidth D h t r s + k) + (totalWidth D h t r s + e) := by
      simp [add_mul, Finset.sum_add_distrib]
    have h2 : ∑ k ∈ Finset.Iio e, reduced (edgeDegree E h t r s) k =
        ∑ k ∈ Finset.Iio e, edgeDegree E h t r s k + e := by
      simp [reduced, Finset.sum_add_distrib]
    have h3 (j : ℕ) : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_univ e)]
    generalize ∑ k : Fin m, reduced (edgeDegree E h t r s) k * (totalWidth D h t r s + k) = i
    generalize ∑ k : Fin m, reduced (edgeDegree E h t r s) k = j
    generalize ∑ k ∈ Finset.Iio e, edgeDegree E h t r s k = l
    generalize totalWidth D h t r s = N
    generalize coeff (output D h t r s ∅) _ = c
    simp only [pow_add, pow_one]
    linear_combination ((-1) ^ N * (-1) ^ l * (-1) ^ e.val * c) *
      ((-1) ^ i * (-1) ^ i * ((-1) ^ N * (-1) ^ N) * h3 j + (-1) ^ N * (-1) ^ N * h3 i + h3 N)
  · intro i k
    split_ifs
    · exact map_zero _
    · exact (parts_without D G (hx k) i).1
  · intro i k
    unfold facePart
    split_ifs
    · exact (parts_without D G (hx k) i).1
    · exact (parts_without D G (hx k) i).2

end Coefficients

section Density

variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
  (a : TestForm n (h+r) (t+s))

/-- The integrand with the forms `f e` on the edges, in the order of the edges and in front of the
test form: the coefficient of the differentials of the positions. -/
def wickDensity (f : Fin m → Form (X n m h t r s) (Dir D m h t r s)) (z : Points D h t r s m) : ℂ :=
  normalization D h r * G.lift.zFactor u (ambient D z) * coeff (output D h t r s ∅)
    ((List.ofFn fun e => f e (ambient D z)).prod * pullForm D m h t r s (a (ambient D z).1))

/-- The signs may be written with the degrees minus one: if one of the degrees is zero, the
propagator of the edge vanishes. -/
theorem wickDensity_reduced (E S : Finset (Fin m))
    {f : Fin m → Form (X n m h t r s) (Dir D m h t r s)}
    (hf : ∀ e ∈ S, f e = propagatorPart D G E h t r s e)
    {z : Points D h t r s m} (hz : z.2 ∈ posTimes m) :
    (-1 : ℂ) ^ (∑ e ∈ S, reduced (edgeDegree E h t r s) e) * wickDensity D G u a f z =
      (-1) ^ (∑ e ∈ S, (edgeDegree E h t r s e - 1)) * wickDensity D G u a f z := by
  by_cases h0 : ∃ e ∈ S, edgeDegree E h t r s e = 0
  · obtain ⟨e, he, h0⟩ := h0
    have hp : (List.ofFn fun e => f e (ambient D z)).prod = 0 :=
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨e, by
        rw [hf e he]; exact propagatorPart_eq_zero D G (hz e) h0⟩)
    simp only [wickDensity, hp, zero_mul, map_zero, mul_zero]
  · push Not at h0
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.prod_congr rfl fun e he => neg_one_pow_congr ?_
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (h0 e he)
    simp [reduced, hi, Nat.even_add]

end Density

/-- **The amplitude in Wick's order.** With the sign `mixedOrder` the integrand of a graph with bulk
and defect vertices is the product of the propagators of the edges, in their order, followed by the
test form. -/
theorem mixedOrder_density {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n (m+1))
    (E : Finset (Fin (m+1))) (u : Fin k → Fin (m+1) × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    {z : Points D h t r s (m+1)} (hz : z.2 ∈ posTimes (m+1)) :
    mixedOrder D E h t r s * density D G E h t r s u a Finset.univ z =
      wickDensity D G u a (propagatorPart D G E h t r s) z := by
  rw [density, wickDensity, output_top, mul_left_comm, mixedOrder_coeff D G E (x := ambient D z) hz]

namespace Diagram

variable {h t r s : ℕ} (d : Diagram h t r s)

/-- **An upper face in Wick's order.** With the sign `mixedMaster` the integrand of the face of the
edge `e` has the heat kernel on this edge and the propagators on the other edges. -/
theorem mixedMaster_face (e : Fin (d.m+1)) {z : Points d.D h t r s (d.m+1)}
    (hz : z.2 ∈ posTimes (d.m+1)) :
    mixedMaster d.D d.E h t r s * (d.faceSign e *
        Intrinsic.density d.D d.G d.E h t r s d.q d.a (Finset.univ.erase e) z) =
      (-1) ^ d.positionDegree * ((-1) ^ (∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)) *
        wickDensity d.D d.G d.q d.a (facePart d.D d.G d.E h t r s e) z) := by
  have hf (x : Grassmann (Dir d.D (d.m+1) h t r s)) :
      d.faceSign e * coeff (output d.D h t r s (Finset.univ.erase e)) x =
        (-1) ^ totalWidth d.D h t r s * coeff Finset.univ (θ (clockDir d.D h t r s e) * x) := by
    rw [faceSign, d.erase, mul_assoc]
    refine congrArg (_ * ·) ?_
    rw [coeff_univ_θ_mul (clockDir d.D h t r s e)]
    congr!
  have hm := mixedMaster_coeff d.D d.G d.E (x := ambient d.D z) hz (d.a (ambient d.D z).1) e
  rw [← hf] at hm
  rw [← wickDensity_reduced d.D d.G d.q _ d.E (Finset.Iio e) (fun j hj => by
    rw [facePart, ite_eq_right (Finset.mem_Iio.mp hj).ne]) hz, Intrinsic.density, wickDensity]
  change _ = (-1) ^ totalWidth d.D h t r s * _
  linear_combination (normalization d.D h r * d.G.lift.zFactor d.q (ambient d.D z)) * hm

/-- **The kinetic term in Wick's order.** -/
theorem mixedMaster_kinetic {z : Points d.D h t r s (d.m+1)} (hz : z.2 ∈ posTimes (d.m+1)) :
    mixedMaster d.D d.E h t r s * (-(-1) ^ d.positionDegree * d.kinetic z) =
      (-1) ^ d.positionDegree * ((-1) ^ (∑ j, (edgeDegree d.E h t r s j - 1)) *
        wickDensity d.D d.G d.q (Form.d (posFrame _ _ _) d.a)
          (propagatorPart d.D d.G d.E h t r s) z) := by
  rw [← wickDensity_reduced d.D d.G d.q _ d.E Finset.univ (fun _ _ => rfl) hz,
    ← mixedOrder_density d.D d.G d.E d.q _ hz, mixedMaster_eq, kinetic]
  ring

/-- The regulated amplitude in Wick's order. -/
theorem mixedOrder_regulated {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    mixedOrder d.D d.E h t r s * regulated d.density L ε =
      regulated (wickDensity d.D d.G d.q d.a (propagatorPart d.D d.G d.E h t r s)) L ε := by
  simp only [regulated, integratePos, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun τ hτ => integral_congr_ae (.of_forall fun w =>
    mixedOrder_density d.D d.G d.E d.q d.a (z := (w, τ)) fun j => hε.trans_le (hτ.1 j))

/-- The upper face of the edge `e` at the times `x` of the other edges, integrated over the
positions. -/
theorem mixedMaster_upperDensity {L : ℝ} (hL : 0 < L) (e : Fin (d.m+1)) {x : Times d.m}
    (hx : x ∈ posTimes d.m) : mixedMaster d.D d.E h t r s * d.upperDensity L e x =
      (-1) ^ d.positionDegree * ((-1) ^ (∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)) *
        integratePos (wickDensity d.D d.G d.q d.a (facePart d.D d.G d.E h t r s e))
          (Fin.insertNth (α := fun _ => ℝ) e L x)) := by
  simp only [upperDensity, face, integratePos, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => d.mixedMaster_face e (z := (w, _))
    (insertNth_pos e hL hx))

/-- **The regulated anomaly in Wick's order**: the heat kernel on each of the edges in turn, and the
differential of the test form. The sign in front moves the integrals over the positions past the odd
parameter. -/
theorem mixedMaster_anomalyAt {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    mixedMaster d.D d.E h t r s * d.anomalyAt ε L = (-1) ^ d.positionDegree *
      (∑ e, (-1) ^ (∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)) *
          (∫ x in timeBox d.m ε L, integratePos (wickDensity d.D d.G d.q d.a
            (facePart d.D d.G d.E h t r s e)) (Fin.insertNth (α := fun _ => ℝ) e L x)) +
        (-1) ^ (∑ j, (edgeDegree d.E h t r s j - 1)) *
          regulated (wickDensity d.D d.G d.q (Form.d (posFrame _ _ _) d.a)
            (propagatorPart d.D d.G d.E h t r s)) L ε) := by
  rw [anomalyAt, sub_eq_add_neg, ← neg_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
      d.mixedMaster_upperDensity hL e fun j => hε.trans_le (hx.1 j)
  · simp only [regulated, integratePos, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun τ hτ => integral_congr_ae (.of_forall fun w =>
      d.mixedMaster_kinetic (z := (w, τ)) fun j => hε.trans_le (hτ.1 j))

end Diagram

end HTProof.Graph.Defect.Intrinsic
end
