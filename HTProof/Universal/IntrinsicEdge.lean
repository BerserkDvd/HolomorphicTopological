module

public import HTProof.Universal.IntrinsicWeight
public import HTProof.Universal.IntrinsicSurface
public import HTProof.Universal.GraphLoopVanish
public import HTProof.Universal.EdgePullbackRules

/-!
# The single edge between the bulk and the defect

Layer U, for D9 in section 7 of `SPEC.md`. The bulk has dimension `d = h+r+t+s` and the defect
dimension `p = h+t`, which can be zero. This file computes the weight of the smallest graph which
meets both, with one bulk vertex `u`, one defect vertex and one edge. It also shows that every other
tight graph with bulk and defect vertices has more bulk edges than bulk vertices, and that the
weights of these graphs vanish if there are two topological directions normal to the defect.

* `laman_single`: a connected tight graph with bulk and defect vertices which has at most as many
  bulk edges as bulk vertices has two vertices and one edge. If it had an edge on the defect, the
  condition `Sparse` for the set of all defect vertices would contradict `τ = 0`.
* `mixedPoly_edge`: the weight of the single edge, with the sign `(-1)^p mixedMaster` which it has
  in the vector field on the defect. If `u` is the first vertex and the edge starts at `u`, it is
  `(-1)^d π^(-h)` times a factor `-λ` for each holomorphic derivative on the edge, where `λ` is the
  momentum of `u` in the direction of the derivative. Reversing the edge multiplies the weight by
  `(-1)^d` and replaces `-λ` by `λ`. Exchanging the order of the two vertices multiplies it by
  `(-1)^(d p)`.
* `Defect.mixedPoly_edge`: the same for a defect without fields of its own. Its weights are those of
  the graphs without defect edges (`action_mixedPoly_empty`).
* `integralPoly_two`, `mixedPoly_two`: with two topological directions normal to the defect the
  weight of a graph with more bulk edges than bulk vertices is zero. The integral of the plane waves
  contains the form of the graph in which all defect vertices are identified, in the normal
  directions. This graph has a loop, and the form vanishes by `omegaD_loop`.

The weights are compared by their action on all test data. This action is integrated over the
defect. So it determines a polynomial in the momenta only up to total derivatives along the defect,
and `mixedPoly` is chosen among the polynomials with the right action.

For one edge there is no integral over the times. Without derivatives the boundary term at the scale
`L` is the integral of the test function times the heat kernel of the edge at time `L`. This kernel
is the product of the heat kernels of the relative position along the defect and of the normal
position of `u`, which concentrate on the diagonal (`heat_collapse`). The sign is the coefficient of
the differentials of the positions (`coeff_edge`). A derivative on the edge is moved to the test
data by the relation U4(b) at the vertex `u` (`localValue_derivative`).

**Sources.** For `H = 0`, `t ≥ 1` and `s ≥ 2` the vanishing is known. If every bulk vertex has at
least three edges, it follows by counting degrees: Lambrechts–Volić (arXiv:0808.0457, Lemma 10.2)
prove it for `s > t`, and Turchin–Willwacher (arXiv:1409.0163, Lemma 4) for all `s ≥ 2`. For bulk
vertices with one or two edges see Lemmas 9.10 and 9.11 of Lambrechts–Volić, the second with a
reflection which is credited there to Kontsevich. For only one vertex on the defect it is
Kontsevich's vanishing of loops (see `GraphLoopVanish.lean`), which is their Lemma 9.14. For a line
and `s ≥ 3` the vanishing is already in Cattaneo–Cotta-Ramusino–Longoni (math/9910139, Theorem A.6),
who follow Kontsevich and D. Thurston. See also Idrissi (arXiv:1809.07667, Corollary 5.15). In these
papers the weights are integrals over compactified configuration spaces. That they are the weights
of this file, up to signs and factors, is not formalized. In general Gaiotto–Kulp–Wu
(arXiv:2403.13049, section 5) have a form `α^∂_Γ` for each topological direction normal to a defect,
and leave the identities for its square to future work (end of section 5.4).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology

variable {H T h t r s : ℕ}

theorem heatRho_neg (τ : ℝ) (x : Space H T) : heatRho τ (-x) = heatRho τ x := by
  simp [heatRho]

/-- The heat kernel of a product of two spaces is the product of the heat kernels. -/
theorem heatRho_append (τ : ℝ) (x : Space h t) (y : Space r s) :
    heatRho τ ((Fin.append x.1 y.1, Fin.append x.2 y.2) : Space (h+r) (t+s)) =
      heatRho τ x * heatRho τ y := by
  have hp : Real.pi ^ (-((t+s : ℕ) : ℝ) / 2) =
      Real.pi ^ (-(t : ℝ) / 2) * Real.pi ^ (-(s : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    push_cast
    ring
  simp only [heatRho, Fin.prod_univ_add, Fin.append_left, Fin.append_right, hp]
  ring

theorem heatRho_scaled {a : ℝ} (ha : 0 < a) (x : Space H T) :
    heatRho (a^2) (a • x) = (a ^ (2*H+T))⁻¹ * heatRho 1 x := by
  have h := heatRho_smul (pow_pos ha 2) x
  rwa [Real.sqrt_sq ha.le] at h

/-- An integrable function of one of two positions times the heat kernel of their difference. -/
theorem integrable_pair {g : Space H T → ℝ} (hg : Integrable g) {τ : ℝ} (hτ : 0 < τ) (w : Fin 2) :
    Integrable fun x : Fin 2 → Space H T => g (x w) * heatRho τ (x 0 - x 1) := by
  have h1 := volume_preserving_finTwoArrow (Space H T)
  have h2 : ∀ w' : Fin 2, w' = 0 ∨ w' = 1 := by decide
  rcases h2 w with rfl | rfl
  · have h3 := (measurePreserving_prod_neg_add (volume : Measure (Space H T))
      (volume : Measure (Space H T))).comp h1
    refine (h3.integrable_comp_of_integrable (hg.mul_prod (heatRho_integrable hτ))).congr
      (.of_forall fun x => ?_)
    change g (x 0) * heatRho τ (-x 0 + x 1) = g (x 0) * heatRho τ (x 0 - x 1)
    rw [← heatRho_neg, neg_add, neg_neg, sub_eq_add_neg]
  · have h3 := (measurePreserving_prod_sub_swap (volume : Measure (Space H T))
      (volume : Measure (Space H T))).comp h1
    exact h3.integrable_comp_of_integrable (hg.mul_prod (heatRho_integrable hτ))

/-- **Concentration on the defect.** The heat kernels of the relative position of two points along
the defect and of a normal position concentrate on the diagonal in the defect as the time tends to
zero. The test function may depend on all positions. -/
theorem heat_collapse {p : ℕ} (hp : p = 1) (j : Fin p) (w : Fin 2)
    {f : (Fin 2 → Space h t) × (Fin p → Space r s) → ℂ} (hf : Continuous f) {g : Space h t → ℝ}
    (hg : Integrable g) (hb : ∀ x y, ‖f (x, y)‖ ≤ g (x w)) :
    Tendsto (fun L => ∫ z, f z * ((heatRho L (z.1 0 - z.1 1) * heatRho L (z.2 j) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((∫ z, f (fun _ => z, 0)) * ((Real.pi ^ (h+r) : ℝ) : ℂ))) := by
  subst hp
  obtain rfl : j = 0 := Subsingleton.elim _ _
  let I (L : ℝ) := ∫ z, f z * ((heatRho L (z.1 0 - z.1 1) * heatRho L (z.2 0) : ℝ) : ℂ)
  let N := Module.finrank ℝ (Fin 1 → Space h t) + Module.finrank ℝ (Fin 1 → Space r s)
  let F (a : ℝ) (y : Fin 1 → Space r s) (x : Fin 2 → Space h t) : ℂ :=
    f (x, y) * ((a ^ N * (heatRho (a^2) (x 0 - x 1) * heatRho (a^2) (y 0)) : ℝ) : ℂ)
  have hK {H T : ℕ} : Integrable (fun x : Fin 1 → Space H T => ((heatRho 1 (x 0) : ℝ) : ℂ)) ∧
      ∫ x : Fin 1 → Space H T, ((heatRho 1 (x 0) : ℝ) : ℂ) = ((Real.pi ^ H : ℝ) : ℂ) := by
    have h1 := volume_preserving_funUnique (Fin 1) (Space H T)
    refine ⟨h1.integrable_comp_of_integrable (heatRho_integrable one_pos).ofReal, ?_⟩
    rw [← integral_heatRho (T := T) one_pos, ← integral_complex_ofReal]
    exact h1.integral_comp' fun x => ((heatRho 1 x : ℝ) : ℂ)
  have hc {H T : ℕ} (L : ℝ) : Continuous (heatRho (H := H) (T := T) L) := by
    unfold heatRho
    fun_prop
  -- absolute convergence, for a fixed normal position and jointly
  have hn {L : ℝ} (hL : 0 < L) (x : Fin 2 → Space h t) (y : Fin 1 → Space r s) :
      ‖f (x, y) * ((heatRho L (x 0 - x 1) * heatRho L (y 0) : ℝ) : ℂ)‖ ≤
        g (x w) * heatRho L (x 0 - x 1) * heatRho L (y 0) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (heatRho_nonneg L hL _) (heatRho_nonneg L hL _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb x y)
      (heatRho_nonneg L hL _)) (heatRho_nonneg L hL _)
  have hi {L : ℝ} (hL : 0 < L) (y : Fin 1 → Space r s) : Integrable fun x : Fin 2 → Space h t =>
      f (x, y) * ((heatRho L (x 0 - x 1) * heatRho L (y 0) : ℝ) : ℂ) := by
    refine ((integrable_pair hg hL w).mul_const (heatRho L (y 0))).mono' ?_
      (.of_forall fun x => hn hL x y)
    refine ((hf.comp (Continuous.prodMk_left y)).mul
      (Complex.continuous_ofReal.comp ?_)).aestronglyMeasurable
    exact ((hc L).comp (by fun_prop)).mul continuous_const
  have hj {L : ℝ} (hL : 0 < L) : Integrable fun z : (Fin 2 → Space h t) × (Fin 1 → Space r s) =>
      f z * ((heatRho L (z.1 0 - z.1 1) * heatRho L (z.2 0) : ℝ) : ℂ) := by
    refine ((integrable_pair hg hL w).mul_prod ((volume_preserving_funUnique (Fin 1)
      (Space r s)).integrable_comp_of_integrable (heatRho_integrable hL))).mono' ?_
        (.of_forall fun z => hn hL z.1 z.2)
    refine (hf.mul (Complex.continuous_ofReal.comp ?_)).aestronglyMeasurable
    exact ((hc L).comp (by fun_prop)).mul ((hc L).comp (by fun_prop))
  -- the limit along `L = a^2`
  have h1 := tendsto_defect_diagonal w hf hg hb (hK (H := h) (T := t)).1 (hK (H := r) (T := s)).1 F
    (fun a ha y => ((hi (pow_pos ha 2) y).mul_const ((a ^ N : ℝ) : ℂ)).congr
      (.of_forall fun x => by simp only [F]; push_cast; ring))
    fun a ha y x z => by
      have h1 : fromOrigin (a • x) z 0 - fromOrigin (a • x) z 1 = a • x 0 := by
        rw [show fromOrigin (a • x) z 0 = a • x 0 + z from fromOrigin_cast (a • x) z 0,
          show fromOrigin (a • x) z 1 = z from fromOrigin_last (a • x) z, add_sub_cancel_right]
      have hN : N = (2*h+t) + (2*r+s) := by
        simp [N, Module.finrank_pi_fintype, mul_comm]
      have h2 : (a ^ (2*h+t) : ℝ) ≠ 0 := (pow_pos ha _).ne'
      have h3 : (a ^ (2*r+s) : ℝ) ≠ 0 := (pow_pos ha _).ne'
      simp only [F, h1, Pi.smul_apply, heatRho_scaled ha, hN, pow_add a (2*h+t)]
      rw [mul_assoc (f _), ← Complex.ofReal_mul]
      congr 2
      field_simp
  rw [(hK (H := h) (T := t)).2, (hK (H := r) (T := s)).2, mul_assoc, ← Complex.ofReal_mul,
    ← pow_add] at h1
  have h2 (a : ℝ) (ha : 0 < a) : (a ^ N)⁻¹ • (∫ y, ∫ x, F a y x) = I (a^2) := by
    have h3 : (∫ y, ∫ x, F a y x) = ((a ^ N : ℝ) : ℂ) * I (a^2) := by
      simp only [I, F]
      rw [Measure.volume_eq_prod, integral_prod_symm _ (hj (pow_pos ha 2)), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      push_cast
      ring
    rw [h3, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pow_pos ha _).ne')]
  have h3 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun L hL =>
      Real.sqrt_pos.mpr hL⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (h1.comp h3).congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  have hL' : 0 < L := hL
  exact (h2 _ (Real.sqrt_pos.mpr hL')).trans (congrArg I (Real.sq_sqrt hL'.le))

end HTProof

namespace HTProof.Grassmann

/-- In front of a form which is killed by the vectors `b i`, these can be left out of an ordered
product of the vectors `a i - b i`. -/
theorem prod_sub_mul {I J : Type} (l : List I) (a b : I → J → ℂ) {V : Grassmann J}
    (hV : ∀ i, ExteriorAlgebra.ι ℂ (b i) * V = 0) :
    (l.map fun i => ExteriorAlgebra.ι ℂ (a i - b i)).prod * V =
      (l.map fun i => ExteriorAlgebra.ι ℂ (a i)).prod * V := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih, map_sub,
      sub_mul, ← mul_assoc (ExteriorAlgebra.ι ℂ (b i)), ι_mul (b i), mul_assoc _ _ V, hV, mul_zero,
      sub_zero, mul_assoc]

/-- The product of all generators kills each of them. -/
theorem θ_mul_top {J : Type} [LinearOrder J] [Fintype J] (j : J) :
    θ j * monomial Finset.univ = 0 := by
  have h := ι_mul_prod_map_ι_eq_zero (Pi.single j (1 : ℂ))
    ((Finset.univ : Finset J).sort.map fun i => Pi.single i (1 : ℂ))
      (List.mem_map.mpr ⟨j, by simp, rfl⟩)
  rw [List.map_map] at h
  rw [monomial_sorted]
  exact h

end HTProof.Grassmann

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory Filter Topology
open scoped Classical

section Tight

variable {n m h t r s : ℕ}

/-- **A connected tight graph with bulk and defect vertices which has at most as many bulk edges as
bulk vertices is a single edge.** -/
theorem laman_single {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)} (hg : G.Connected)
    (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (ht : Laman D G E h t r s) (hx : Eᶜ.card ≤ Dᶜ.card) :
    n = 2 ∧ m = 1 := by
  obtain ⟨h0, rfl, hs⟩ := ht
  cases n with
  | zero => exact Fin.elim0 hd.choose
  | succ n =>
    -- spanning trees of the graph and of the graph with all defect vertices identified
    have h1 := Finset.card_le_univ G.tree
    have h2 := Finset.card_le_univ (G.contract D).tree
    rw [G.card_tree hg, Fintype.card_fin] at h1
    rw [(G.contract D).card_tree (G.connected_contract D hg hd), Fintype.card_fin] at h2
    have h3 := Finset.card_add_card_compl D
    have h4 := Finset.card_add_card_compl (G.edgeSet D)
    rw [Fintype.card_fin] at h3 h4
    have h5 := Finset.card_pos.mpr hd
    have h6 := Finset.card_pos.mpr hu
    have h7 : (G.edgeList Finset.univ).length = m := by simp [edgeList]
    have h8 : G.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeSet, edgeList]
    -- the condition for the set of all defect vertices
    have h9 := hs D
    rw [← G.edgeSet_card D] at h9
    rw [tau, Defect.tau, Graph.tau, loss, h7, h8, Finset.univ_inter, Finset.univ_inter,
      Finset.card_univ, Fintype.card_fin] at h0
    rw [tau, Defect.tau, Graph.tau, loss, Finset.inter_self, Finset.inter_self,
      ← G.edgeSet_card D] at h9
    generalize D.card = a at *
    generalize Dᶜ.card = b at *
    generalize (G.edgeSet D).card = y at *
    generalize (G.edgeSet D)ᶜ.card = x at *
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h5.ne'
    obtain rfl : x = b := le_antisymm hx h2
    obtain rfl : y = 0 := by
      by_contra hy
      have h10 := h9 (Nat.pos_of_ne_zero hy)
      have h11 : (1 : ℤ) ≤ x := by exact_mod_cast h6
      push_cast [Nat.succ_sub_one, ← h3, ← h4] at h0 h10
      nlinarith
    obtain rfl : a = 0 := by omega
    push_cast [Nat.succ_sub_one, ← h3, ← h4] at h0
    have hb : (x : ℤ) = 1 := by linarith
    omega

end Tight

section Sign

variable {n m h t r s : ℕ}

/-- The components of a position in their order, the holomorphic ones first. -/
def componentList (H T : ℕ) : List (Fin H ⊕ₗ Fin T) := (Finset.univ : Finset (Fin H ⊕ₗ Fin T)).sort

theorem componentList_length (H T : ℕ) : (componentList H T).length = H + T := by
  simp [componentList]

theorem componentList_sorted (H T : ℕ) : (componentList H T).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

theorem mem_componentList {H T : ℕ} (i : Fin H ⊕ₗ Fin T) : i ∈ componentList H T := by
  simp [componentList]

/-- `Dir.spaceList` lists the differentials of spacetime in increasing order. -/
theorem spaceList_eq (H T : ℕ) :
    (Dir.spaceList : List (HTProof.Dir H T)) = (componentList H T).map Sum.inlₗ := by
  have h1 : componentList H T = List.ofFn (fun a : Fin H => (Sum.inlₗ a : Fin H ⊕ₗ Fin T)) ++
      List.ofFn fun b : Fin T => Sum.inrₗ b := by
    refine (Finset.sortedLT_sort _).eq_of_mem_iff (List.Pairwise.sortedLT ?_) fun i => ?_
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_ofFn.mpr fun i j hij => Sum.Lex.inl hij
      · exact List.pairwise_ofFn.mpr fun i j hij => Sum.Lex.inr hij
      · intro x hx y hy
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
        obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
        exact Sum.Lex.sep _ _
    · refine iff_of_true (mem_componentList i) (List.mem_append.mpr ?_)
      obtain ⟨a | b, rfl⟩ := toLex.surjective i
      · exact .inl (List.mem_ofFn.mpr ⟨a, rfl⟩)
      · exact .inr (List.mem_ofFn.mpr ⟨b, rfl⟩)
  rw [h1, List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

theorem pullForm_θ (D : Finset (Fin n)) (m : ℕ) (j : PosDir n (h+r) (t+s)) :
    pullForm D m h t r s (θ j) =
      ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single (Sum.inlₗ j) 1)) := by
  rw [pullForm, AlgHom.comp_apply, posEmbed_θ, θ, ExteriorAlgebra.map_apply_ι]

theorem pullForm_kept (D : Finset (Fin n)) (m : ℕ) (v : Fin n) (i : Fin (h+r) ⊕ₗ Fin (t+s))
    (hk : Kept D (pos v i : J n m h t r s)) :
    pullForm D m h t r s (θ (toLex (v, i))) = θ ⟨pos v i, hk⟩ := by
  rw [pullForm_θ, θ]
  congr 1
  funext j
  change (Pi.single (pos v i) 1 : J n m h t r s → ℂ) j.val = _
  simp only [Pi.single_apply, Subtype.ext_iff]
  split_ifs <;> rfl

/-- The volume along the defect at a defect vertex kills the differentials of its position. -/
theorem θ_mul_volume (D : Finset (Fin n)) (m : ℕ) {v : Fin n} (hv : v ∈ D)
    (i : Fin (h+r) ⊕ₗ Fin (t+s)) :
    pullForm D m h t r s (θ (toLex (v, i))) * pullForm D m h t r s (rootVolume v h t r s) = 0 := by
  rcases split_dir i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show (θ (toLex (v, tangent h t r s j)) : Grassmann (PosDir n (h+r) (t+s))) =
      pushTip v h t r s (θ (toLex j)) from (ext_θ tip_inj _).symm, rootVolume, ← map_mul, ← map_mul,
      θ_mul_top, map_zero, map_zero]
  · rw [pullForm_θ, show proj D m h t r s (Pi.single (Sum.inlₗ (toLex (v, normal h t r s j))) 1) = 0
      from proj_normal (m := m) D hv j, map_zero, zero_mul]

/-- The sign of the single edge: the first factor is that of reversing the edge, the second that of
exchanging the order of the two vertices. -/
def singleEdgeSign (G : Graph 2 1) (u : Fin 2) (h t r s : ℕ) : ℂ :=
  (if G.src 0 = u then 1 else (-1) ^ (h+r+(t+s))) *
    if u = 0 then 1 else (-1) ^ ((h+r+(t+s)) * (h+t))

variable {D : Finset (Fin 2)} {u v : Fin 2} (hu : u ∉ D) (hv : v ∈ D)

/-- The differentials of the position of the bulk vertex, in their order. -/
def bulkList (hu : u ∉ D) (h t r s : ℕ) : List (Dir D 1 h t r s) :=
  (componentList (h+r) (t+s)).map fun i =>
    ⟨pos u i, fun _ hw _ he => hu ((pos_inj.mp he).1 ▸ hw)⟩

/-- The differentials of the position of the defect vertex, in their order. -/
def lineList (D : Finset (Fin 2)) (v : Fin 2) (h t r s : ℕ) : List (Dir D 1 h t r s) :=
  (componentList h t).map fun i => leftDir D 1 h t r s (pos v i)

theorem volume_list :
    pullForm D 1 h t r s (rootVolume v h t r s) = listProd (lineList D v h t r s) := by
  rw [rootVolume, monomial_sorted, map_list_prod, map_list_prod, List.map_map, List.map_map,
    listProd, lineList, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, pushTip, ext_θ tip_inj]
  exact pullForm_kept D 1 v _ _

theorem bulkList_sorted : (bulkList hu h t r s).Pairwise (· < ·) :=
  (componentList_sorted _ _).map _ fun _ _ hij => Sum.Lex.inl (Prod.Lex.right _ hij)

theorem lineList_sorted : (lineList D v h t r s).Pairwise (· < ·) := by
  refine (componentList_sorted _ _).map _ fun i j hij => Sum.Lex.inl (Prod.Lex.right _ ?_)
  obtain ⟨i, rfl⟩ := toLex.surjective i
  obtain ⟨j, rfl⟩ := toLex.surjective j
  rcases hij with hij | hij | _
  · exact Sum.Lex.inl hij
  · exact Sum.Lex.inr hij
  · exact Sum.Lex.sep _ _

include hu hv in
theorem mem_lists (j : Dir D 1 h t r s) : j ∈ output D h t r s (∅ : Finset (Fin 1)) ↔
    j ∈ bulkList hu h t r s ∨ j ∈ lineList D v h t r s := by
  have h0 : u ≠ v := fun he => hu (he ▸ hv)
  rw [mem_positions]
  obtain ⟨j, hj⟩ := j
  constructor
  · intro ht
    rcases GraphDir.cases j with ⟨w, i, rfl⟩ | ⟨e, rfl⟩
    · obtain rfl | rfl : w = u ∨ w = v := by omega
      · exact .inl (List.mem_map.mpr ⟨i, mem_componentList i, rfl⟩)
      · rcases split_dir i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact .inr (List.mem_map.mpr ⟨toLex k, mem_componentList _, rfl⟩)
        · exact absurd rfl (hj w hv k)
    · exact absurd rfl (ht e)
  · rintro (hm | hm) e he <;> obtain ⟨i, -, hi⟩ := List.mem_map.mp hm <;>
      exact pos_ne_time _ _ _ (congrArg Subtype.val (hi.trans he))

include hv in
/-- The coefficient of all differentials of the positions, for those of the bulk vertex in front of
those of the defect vertex. -/
theorem coeff_lists : coeff (output D h t r s (∅ : Finset (Fin 1)))
    (listProd (bulkList hu h t r s) * listProd (lineList D v h t r s)) =
      if u = 0 then 1 else (-1) ^ ((h+r+(t+s)) * (h+t)) := by
  have h0 : u ≠ v := fun he => hu (he ▸ hv)
  have hlt {a b : Fin 2} (hab : a < b) (i j : Fin (h+r) ⊕ₗ Fin (t+s)) :
      (pos a i : J 2 1 h t r s) < pos b j := Sum.Lex.inl (Prod.Lex.left _ _ hab)
  have h1 (S : Finset (Dir D 1 h t r s)) : coeff S (monomial S) = 1 := by simp [coeff]
  split_ifs with h2
  · have h3 : u < v := by omega
    rw [← listProd_append, listProd_sorted (List.pairwise_append.mpr
      ⟨bulkList_sorted hu, lineList_sorted, ?_⟩) fun j => by rw [mem_lists hu hv, List.mem_append],
      h1]
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact hlt h3 _ _
  · have h3 : v < u := by omega
    rw [listProd_comm, ← listProd_append, listProd_sorted (List.pairwise_append.mpr
      ⟨lineList_sorted, bulkList_sorted hu, ?_⟩) fun j => by
        rw [mem_lists hu hv, List.mem_append, or_comm], map_smul, h1, smul_eq_mul, mul_one,
      bulkList, lineList, List.length_map, List.length_map, componentList_length,
      componentList_length]
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact hlt h3 _ _

include hu hv in
/-- **The sign of the single edge**: the coefficient of all differentials of the positions in those
of the heat kernel of the edge, in front of the volume along the defect at the defect vertex. -/
theorem coeff_edge (G : Graph 2 1) : coeff (output D h t r s (∅ : Finset (Fin 1)))
    (pullForm D 1 h t r s (G.parametrixPull 0
        ((Dir.spaceList : List (HTProof.Dir (h+r) (t+s))).map θ).prod) *
      pullForm D 1 h t r s (rootVolume v h t r s)) = singleEdgeSign G u h t r s := by
  let w (a : Fin 2) (i : Fin (h+r) ⊕ₗ Fin (t+s)) : Dir D 1 h t r s → ℂ :=
    proj D 1 h t r s (Pi.single (Sum.inlₗ (toLex (a, i))) 1)
  have hw (a) (i) : pullForm D 1 h t r s (θ (toLex (a, i))) = ExteriorAlgebra.ι ℂ (w a i) :=
    pullForm_θ D 1 _
  have hK (i) : ExteriorAlgebra.ι ℂ (w v i) * pullForm D 1 h t r s (rootVolume v h t r s) = 0 := by
    rw [← hw]
    exact θ_mul_volume D 1 hv i
  have hB : ((componentList (h+r) (t+s)).map fun i => ExteriorAlgebra.ι ℂ (w u i)).prod =
      listProd (bulkList hu h t r s) := by
    rw [listProd, bulkList, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    rw [← hw]
    exact pullForm_kept D 1 u i _
  have hP : pullForm D 1 h t r s (G.parametrixPull 0
      ((Dir.spaceList : List (HTProof.Dir (h+r) (t+s))).map θ).prod) =
        ((componentList (h+r) (t+s)).map fun i =>
          ExteriorAlgebra.ι ℂ (w (G.src 0) i - w (G.tgt 0) i)).prod := by
    rw [spaceList_eq, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply]
    rw [G.parametrixPull_endpoints, map_sub, hw, hw, map_sub]
  have h0 : u ≠ v := fun he => hu (he ▸ hv)
  have h1 := G.src_ne_tgt 0
  rw [hP, singleEdgeSign, ← coeff_lists hu hv, ← volume_list, ← hB]
  split_ifs with h2
  · rw [h2, show G.tgt 0 = v by omega, prod_sub_mul _ _ _ hK, one_mul]
  · -- the reversed edge: each of the `d` differentials changes its sign
    have h3 (i) : w v i - w u i = (-1 : ℂ) • w u i - (-1 : ℂ) • w v i := by
      rw [neg_one_smul, neg_one_smul]
      abel
    rw [show G.src 0 = v by omega, show G.tgt 0 = u by omega]
    simp only [h3]
    rw [prod_sub_mul _ _ (fun i => (-1 : ℂ) • w v i) fun i => by
      rw [map_smul, smul_mul_assoc, hK, smul_zero]]
    simp only [map_smul]
    rw [prod_map_smul' _ fun _ => (-1 : ℂ), List.map_const', List.prod_replicate,
      componentList_length, smul_mul_assoc, map_smul, smul_eq_mul]

end Sign

section Limit

variable {h t r s : ℕ} {D : Finset (Fin 2)} {G : Graph 2 1} {E : Finset (Fin 1)} {u v : Fin 2}
  (hu : u ∉ D) (hv : v ∈ D)

include hv in
/-- The heat kernel of the edge is the product of those of the relative position along the defect
and of the normal position of the bulk vertex. -/
theorem heat_edge (G : Graph 2 1) (L : ℝ) (w : JointSpace 2 Dᶜ.card h t r s) :
    heatRho L (merge D h t r s w (G.src 0) - merge D h t r s w (G.tgt 0)) =
      heatRho L (w.1 0 - w.1 1) *
        heatRho L (w.2 ((outerVertex D).symm ⟨u, Finset.mem_compl.mpr hu⟩)) := by
  let y (a : Fin 2) : Space r s := anchorPos _ r s w.2 (collapse D a)
  have hy (a b : Fin 2) : merge D h t r s w a - merge D h t r s w b =
      (Fin.append (w.1 a - w.1 b).1 (y a - y b).1, Fin.append (w.1 a - w.1 b).2 (y a - y b).2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [merge, y]
  have h1 : y v = 0 := pinned_zero D _ hv
  have h2 : y u = w.2 ((outerVertex D).symm ⟨u, Finset.mem_compl.mpr hu⟩) := by
    simp only [y, collapse, hu, ↓reduceDIte, anchorPos_castSucc]
  have h3 (a b : Fin 2) (hab : a ≠ b) : heatRho L (w.1 a - w.1 b) = heatRho L (w.1 0 - w.1 1) := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
    · rfl
    · rw [← heatRho_neg, neg_sub]
  have h4 := G.src_ne_tgt 0
  have h5 : u ≠ v := fun he => hu (he ▸ hv)
  rw [hy, heatRho_append, h3 _ _ h4]
  congr 1
  obtain ⟨h6, h7⟩ | ⟨h6, h7⟩ : G.src 0 = u ∧ G.tgt 0 = v ∨ G.src 0 = v ∧ G.tgt 0 = u := by omega
  · rw [h6, h7, h1, h2, sub_zero]
  · rw [h6, h7, h1, h2, zero_sub, heatRho_neg]

include hv in
/-- The boundary term of the edge without derivatives, before the integral over the positions, for
test data with the volume along the defect at the defect vertex. -/
theorem wickDensity_edge (hE : (0 : Fin 1) ∉ E) (q : Fin 0 → Fin 1 × Fin (h+r))
    (a : Probe 2 h t r s) {L : ℝ} (hL : 0 < L) (w : JointSpace 2 Dᶜ.card h t r s) :
    wickDensity D G q (a.scalarize v).a (facePart D G E h t r s 0) (w, fun _ => L) =
      normalization D h r * singleEdgeSign G u h t r s * (a.scalar (merge D h t r s w) *
        ((heatRho L (w.1 0 - w.1 1) *
          heatRho L (w.2 ((outerVertex D).symm ⟨u, Finset.mem_compl.mpr hu⟩)) : ℝ) : ℂ)) := by
  have h1 : (0 : ℝ) < (ambient D (w, fun _ : Fin 1 => L)).2 0 := hL
  have h2 : facePart D G E h t r s 0 0 (ambient D (w, fun _ => L)) =
      HTProof.heatDensity L (merge D h t r s w (G.src 0) - merge D h t r s w (G.tgt 0)) •
        pullForm D 1 h t r s (G.parametrixPull 0
          ((Dir.spaceList : List (HTProof.Dir (h+r) (t+s))).map θ).prod) := by
    rw [facePart, ite_eq_left rfl, (parts_bulk D G h1 hE).1, propagatorK_eq, map_smul, map_smul,
      heatDensity_eq]
    rfl
  rw [wickDensity, show (a.scalarize v).a (ambient D (w, fun _ : Fin 1 => L)).1 =
    a.scalar (merge D h t r s w) • rootVolume v h t r s from rfl]
  simp only [zFactor, Finset.univ_eq_empty, Finset.prod_empty, mul_one, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, h2, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_eq_mul]
  rw [coeff_edge hu hv, heatDensity_eq_ofReal hL, heat_edge hu hv]
  ring

include hu hv in
/-- The limit of the boundary term of the edge without derivatives. -/
theorem localValue_edge (hg : G.Connected) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (q : Fin 0 → Fin 1 × Fin (h+r)) (a : Probe 2 h t r s) :
    mixedMaster D E h t r s * localValue D G E q a =
      (-1) ^ (r+s) * singleEdgeSign G u h t r s * vertexFactor h * action a 1 := by
  have hd : D.Nonempty := ⟨v, hv⟩
  have hu' : Dᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr hu⟩
  have hp : Dᶜ.card = 1 := by
    have h1 := Finset.card_add_card_compl D
    have h2 := Finset.card_pos.mpr hd
    have h3 := Finset.card_pos.mpr hu'
    rw [Fintype.card_fin] at h1
    omega
  have hE : (0 : Fin 1) ∉ E := by
    intro he
    have h1 := (G.mem_edgeSet D 0).mp (had he)
    have h2 := G.src_ne_tgt 0
    have h3 : u ≠ v := fun he => hu (he ▸ hv)
    obtain h4 | h4 : u = G.src 0 ∨ u = G.tgt 0 := by omega
    · exact hu (h4 ▸ h1.1)
    · exact hu (h4 ▸ h1.2)
  let b := a.scalarize v
  let d : Diagram h t r s := ⟨2, 0, 0, D, hd, hu', G, hg, E, had, b.a, b.test, q⟩
  let j := (outerVertex D).symm ⟨u, Finset.mem_compl.mpr hu⟩
  let c := (-1) ^ (r+s) * (normalization D h r * singleEdgeSign G u h t r s)
  -- the boundary term at the scale `L`
  have hN : (-1 : ℂ) ^ d.positionDegree = (-1) ^ (r+s) := by
    refine neg_one_pow_congr ?_
    change Even ((h+t)*2 + (r+s)*Dᶜ.card) ↔ _
    rw [hp, mul_one, Nat.even_add]
    simp
  have hF {L : ℝ} (hL : 0 < L) : mixedMaster D E h t r s * rimFlux d.vector L =
      c * ∫ z : JointSpace 2 Dᶜ.card h t r s, a.scalar (merge D h t r s z) *
        ((heatRho L (z.1 0 - z.1 1) * heatRho L (z.2 j) : ℝ) : ℂ) := by
    have h1 (x : Times 0) : mixedMaster D E h t r s * d.upperDensity L 0 x = _ :=
      d.mixedMaster_upperDensity hL 0 (x := x) fun i => i.elim0
    have h2 (x : Times 0) : (Fin.insertNth (α := fun _ => ℝ) (0 : Fin (0+1)) L x : Times (0+1)) =
        fun _ => L := by
      funext i
      obtain rfl : i = 0 := by omega
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _
    simp only [hN, h2, show Finset.Iio (0 : Fin (d.m+1)) = ∅ from rfl, Finset.sum_empty, pow_zero,
      one_mul] at h1
    rw [d.radial_upper hL, Finset.mul_sum]
    refine (Fin.sum_univ_one _).trans ((integral_const_mul _ _).symm.trans
      ((integral_congr_ae (.of_forall h1)).trans ?_))
    rw [show cube d.m L = Set.univ from Set.eq_univ_of_forall fun x i => i.elim0, setIntegral_univ,
      integral_const, show c = (-1) ^ (r+s) * _ from rfl, mul_assoc]
    refine Eq.trans (by simp [Measure.real, volume_pi]; rfl) (congrArg _
      (Eq.trans ?_ (integral_const_mul (normalization D h r * singleEdgeSign G u h t r s) _)))
    exact integral_congr_ae (.of_forall fun z => wickDensity_edge hu hv hE q a hL z)
  have h1 : Tendsto (fun L => mixedMaster D E h t r s * rimFlux d.vector L) (𝓝[>] 0)
      (𝓝 (mixedMaster D E h t r s * localValue D G E q a)) := by
    rw [local_scalar q hg hv hu' had hc a, show localValue D G E q (a.scalarize v) = d.collision
      from d.localValue_eq hc b]
    exact (d.radial_limit hc).const_mul _
  obtain ⟨w, hw⟩ := scalar_enveloped (D := D) a
  obtain ⟨C, hC⟩ := hw.exists_norm_le
  have h2 := (heat_collapse hp j w (f := a.scalar ∘ merge D h t r s) hw.1.continuous
    (g := fun z => C * Real.exp (-Space.esq z)) (by
      simpa using (integrable_exp_esq (H := h) (T := t) (t := 1 / 2) (by norm_num)).const_mul C)
    fun x y => by
      simpa only [envelope, quad_pin, Pi.one_apply, div_one] using hC (x, y)).const_mul c
  refine (tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall fun L hL =>
    (hF hL).symm))).trans ?_
  have h3 : normalization D h r * ((Real.pi ^ (h+r) : ℝ) : ℂ) = vertexFactor h := by
    rw [normalization, vertexFactor, ← Complex.ofReal_mul, hp, ← Real.rpow_natCast,
      ← Real.rpow_add Real.pi_pos]
    congr 2
    push_cast
    ring
  have h4 : ∫ z : Space h t, (a.scalar ∘ merge D h t r s) (fun _ => z, 0) = action a 1 := by
    simp only [Function.comp_apply, merge_diagonal]
    rw [show (1 : Momenta 2 h r) = variablesOf [] by simp [variablesOf], action_word]
    rfl
  rw [h4, ← h3]
  ring

end Limit

section Derivatives

variable {n m k h t r s : ℕ}

/-- A momentum acts as a holomorphic derivative of the test data. -/
theorem action_momentum (a : Probe n h t r s) (i : Fin n × Fin (h+r)) (P : Momenta n h r) :
    action a (MvPolynomial.X i * P) =
      action (⟨_, a.test.partialJet id [i]⟩ : Probe n h t r s) P := by
  let c (I : Finset (PosDir n (h+r) (t+s))) := scalarTrace n h t r s (monomial I)
  have h1 : a.scalar = fun y => ∑ I, Form.coeff I a.a y * c I := by
    funext y
    rw [Probe.scalar, Form.eq_sum_coeff a.a y]
    simp only [map_sum, map_smul, smul_eq_mul, c]
  have h2 (x : Grassmann (PosDir n (h+r) (t+s))) :
      scalarTrace n h t r s (partialPull id x) = scalarTrace n h t r s x := by
    simp only [scalarTrace, tangentPull, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, partialPull_comp]
    rfl
  have h3 : (⟨_, a.test.partialJet id [i]⟩ : Probe n h t r s).scalar =
      positionWord [i] a.scalar := by
    funext x
    rw [h1, positionWord_sum_mul Finset.univ (fun I => Form.coeff I a.a) c
      fun I => ⟨a.test.1 I, a.test.2.1 I⟩]
    change scalarTrace n h t r s (partialJet id [i] a.a x) = _
    simp only [partialJet, map_sum, map_smul, h2, smul_eq_mul, c, Function.comp_id]
  rw [action_eq, action_eq, jetAction_mul a.bounded, h3]
  rfl

/-- The boundary terms for a word of derivatives given as a list. -/
theorem localValue_list {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
    (had : E ⊆ G.edgeSet D) (q : Fin k → Fin m × Fin (h+r)) (a : Probe n h t r s) :
    localValue D G E (List.ofFn q).get a = localValue D G E q a := by
  simp only [localValue, probeFlux, flow, field, source, kernel, Pi.mul_apply, Form.ofFun,
    mult_eq D G E _ had, zFactor_ofFn]

variable {D : Finset (Fin 2)} {G : Graph 2 1} {E : Finset (Fin 1)} {u v : Fin 2} (hu : u ∉ D)
  (hv : v ∈ D) (hg : G.Connected) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)

include hu hv hg had hc

/-- **A holomorphic derivative on the edge** is a derivative of the test data at the bulk vertex, by
the relation U4(b). -/
theorem localValue_derivative (i : Fin 1 × Fin (h+r)) (q : List (Fin 1 × Fin (h+r)))
    (a : Probe 2 h t r s) : localValue D G E (i :: q).get a = (if G.src 0 = u then -1 else 1) *
      localValue D G E q.get ⟨_, a.test.partialJet id [(u, i.2)]⟩ := by
  have hd : D.Nonempty := ⟨v, hv⟩
  have hu' : Dᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr hu⟩
  have h1 := G.src_ne_tgt 0
  have h2 : (if G.src 0 = u then -1 else 1 : ℂ) * -(G.lift.incidence 0 u : ℂ) = 1 := by
    simp only [incidence, lift, Fin.castSucc_inj]
    by_cases h3 : G.src 0 = u
    · have h4 : G.tgt 0 ≠ u := fun he => h1 (h3.trans he.symm)
      simp [h3, h4]
    · have h4 : G.tgt 0 = u := by
        have h5 : u ≠ v := fun he => hu (he ▸ hv)
        omega
      simp [h3, h4]
  refine tendsto_nhds_unique ((local_marked D G E (i :: q).get hg hd hu' had hc).2 a)
    ((((local_marked D G E q.get hg hd hu' had hc).2 _).const_mul _).congr'
      (eventually_nhdsWithin_of_forall fun L hL => ?_))
  rw [probe_vertex D G E hc hg hd hu' had q a u i.2 (fun he => absurd he hu) hL, Fin.sum_univ_one,
    ← mul_assoc, h2, one_mul, show ((0 : Fin 1), i.2) = i from
      Prod.ext (Subsingleton.elim _ _) rfl]

/-- The limit of the boundary term of the edge for a word of derivatives. -/
theorem localValue_word (q : List (Fin 1 × Fin (h+r))) (a : Probe 2 h t r s) :
    mixedMaster D E h t r s * localValue D G E q.get a =
      (-1) ^ (r+s) * singleEdgeSign G u h t r s * vertexFactor h * action a (q.map fun i =>
        (if G.src 0 = u then -1 else 1 : ℂ) • MvPolynomial.X (u, i.2)).prod := by
  induction q generalizing a with
  | nil => exact localValue_edge hu hv hg had hc _ a
  | cons i q ih =>
    rw [localValue_derivative hu hv hg had hc, mul_left_comm, ih, List.map_cons, List.prod_cons,
      smul_mul_assoc, map_smul, action_momentum, smul_eq_mul]
    ring

end Derivatives

variable {n m k h t r s : ℕ}

/-- **The weight of the single edge**, with its sign in the vector field on the defect, as an action
on test data. Let `d = h+r+t+s` and `p = h+t`. Without derivatives the weight is `(-1)^d π^(-h)`,
times `(-1)^d` if the edge ends at the bulk vertex `u`, and times `(-1)^(d p)` if `u` is the second
vertex. Each holomorphic derivative on the edge gives the momentum of `u`, with the sign `-1` if the
edge starts at `u`. -/
theorem mixedPoly_edge {D : Finset (Fin 2)} {G : Graph 2 1} {u : Fin 2} (hD : u ∉ D)
    (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (E : Finset (Fin 1))
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) (q : Fin k → Fin 1 × Fin (h+r))
    (a : Probe 2 h t r s) :
    action a (((-1 : ℂ) ^ (h+t) * mixedMaster D E h t r s) • mixedPoly D G E q t hg hd hu had hc) =
      action a (((-1 : ℂ) ^ (h+r+(t+s)) * (if G.src 0 = u then 1 else (-1) ^ (h+r+(t+s))) *
        (if u = 0 then 1 else (-1) ^ ((h+r+(t+s)) * (h+t))) * vertexFactor h) •
          ∏ j, (if G.src 0 = u then -1 else 1 : ℂ) •
            (MvPolynomial.X (u, (q j).2) : Momenta 2 h r)) := by
  have h1 := localValue_word hD hd.choose_spec hg had hc (List.ofFn q) a
  rw [localValue_list had q a, List.map_ofFn, List.prod_ofFn] at h1
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← local_polynomial, mul_assoc, h1,
    singleEdgeSign, show h+r+(t+s) = h+t+(r+s) by omega, pow_add _ (h+t) (r+s)]
  simp only [Function.comp_def]
  ring

/-- **Two topological directions normal to the defect.** The weight of a graph with more bulk edges
than bulk vertices is zero, as a polynomial in the momenta. -/
theorem integralPoly_two {D : Finset (Fin (n+1))} {G : Graph (n+1) m} (hs : 2 ≤ s)
    (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) {E : Finset (Fin m)}
    (hx : Dᶜ.card < Eᶜ.card) (q : Fin k → Fin m × Fin (h+r)) : integralPoly D G E q t s = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    refine ite_eq_right_iff.mpr fun hl => ?_
    obtain rfl := hl.1.2.1
    refine (congrArg _ ((congrArg _ (MvPolynomial.funext fun x => ?_)).trans
      (map_zero _))).trans (smul_zero _)
    -- the values at all momenta contain the form of the graph with a loop
    rw [← momenta_eta x, eval_weightPoly D G hg hd hu, map_zero, planeWeight]
    refine Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hp : ∀ i, 0 < (faceTimes e y ∘ clocks D G) i := fun i => faceTimes_pos e hy _
    rw [faceDensity, omega, omegaD_loop (G.connected_contract D hg hd) hs hx _ _ _ hp, map_zero,
      mul_zero, mul_zero, map_zero]

/-- The same for the action of the weight on test data. -/
theorem mixedPoly_two {D : Finset (Fin n)} {G : Graph n m} (hs : 2 ≤ s)
    (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (E : Finset (Fin m))
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r))
    (hx : Dᶜ.card < Eᶜ.card) (a : Probe n h t r s) :
    action a (mixedPoly D G E q t hg hd hu had hc) = 0 := by
  cases n with
  | zero => exact Fin.elim0 hd.choose
  | succ n => rw [action_mixedPoly hg hd hu had hc q a, integralPoly_two hs hg hd hu hx, map_zero]

/-- Without defect edges the boundary terms are those for a defect without fields of its own. -/
theorem localValue_empty (D : Finset (Fin n)) (G : Graph n m) (q : Fin k → Fin m × Fin (h+r))
    (a : Probe n h t r s) : localValue D G ∅ q a = Defect.localValue D G q a := by
  cases m with
  | zero => rfl
  | succ m =>
    refine congrArg lim (Filter.map_congr (eventually_nhdsWithin_of_forall fun L hL => ?_))
    rw [probeFlux, Defect.probeFlux, rimFlux, rimFlux]
    refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube ?_
    intro y hy
    have hp := insertNth_pos e hL (t' := L • y) fun i => mul_pos hL (hy i (Set.mem_univ i)).1
    dsimp only
    generalize Fin.insertNth (α := fun _ => ℝ) e L (L • y) = τ at hp ⊢
    refine congrArg (fun x : ℂ => (L : ℂ) ^ m * ((-1 : ℂ) ^ ((h+t)*n + (r+s)*Dᶜ.card) * x))
      (integral_congr_ae (.of_forall fun z => ?_))
    simp only [field, Defect.field, current, top, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul]
    rw [projected D G ∅ q a.a (Finset.empty_subset _) (z, τ) hp, no_intrinsic,
      Defect.projected D G q a.a (ambient D (z, τ)) hp]

/-- **The weights for a defect without fields of its own** are the weights without defect edges. -/
theorem action_mixedPoly_empty {D : Finset (Fin n)} {G : Graph n m} (hg : G.Connected)
    (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r))
    (a : Probe n h t r s) : action a (Defect.mixedPoly D G q t hg hd hc) =
      action a (mixedPoly D G ∅ q t hg hd hu (Finset.empty_subset _) hc) := by
  rw [← Defect.local_polynomial, ← localValue_empty, ← local_polynomial]

end HTProof.Graph.Defect.Intrinsic

namespace HTProof.Graph.Defect
open Intrinsic (mixedMaster)
open scoped Classical

/-- **The weight of the single edge for a defect without fields of its own.** The formula is that of
`Intrinsic.mixedPoly_edge`. -/
theorem mixedPoly_edge {k h t r s : ℕ} {D : Finset (Fin 2)} {G : Graph 2 1} {u : Fin 2} (hD : u ∉ D)
    (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) (q : Fin k → Fin 1 × Fin (h+r))
    (a : Probe 2 h t r s) :
    action a (((-1 : ℂ) ^ (h+t) * mixedMaster D (∅ : Finset (Fin 1)) h t r s) •
        mixedPoly D G q t hg hd hc) =
      action a (((-1 : ℂ) ^ (h+r+(t+s)) * (if G.src 0 = u then 1 else (-1) ^ (h+r+(t+s))) *
        (if u = 0 then 1 else (-1) ^ ((h+r+(t+s)) * (h+t))) * vertexFactor h) •
          ∏ j, (if G.src 0 = u then -1 else 1 : ℂ) •
            (MvPolynomial.X (u, (q j).2) : Momenta 2 h r)) := by
  have hu : Dᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr hD⟩
  rw [← Intrinsic.mixedPoly_edge hD hg hd hu ∅ (Finset.empty_subset _) hc q a, map_smul, map_smul,
    Intrinsic.action_mixedPoly_empty hg hd hu hc]

end HTProof.Graph.Defect
end
