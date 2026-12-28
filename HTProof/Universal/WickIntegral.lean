module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Analysis.WickProducts
public import HTProof.Universal.GraphBoxAbsolute
public import HTProof.Universal.GraphTightTime
public import HTProof.Universal.SingleVertex
public import HTProof.Universal.WickOrderSigns
public import HTProof.Universal.WickPropagator

/-!
# The graph integrals as Feynman integrals in Wick's order

Layer U of `SPEC.md`, sections 3.2 and 4.3. No field appears here. Let `d = H + T` and `0 < ε`. Take
a connected graph with `n` vertices, a test form `a` and a word `q` of holomorphic derivatives of
the edges. Let `P_e` be the pull back of the propagator `P_ε^L`, with the derivatives of `q` at the
edge `e`, along the difference of the positions of the ends of `e`. The edges are numbered from `0`.

* For `m` edges `χ(m) W^(ε,L)_Γ[a] = ∫ trace(P_0 ⋯ P_{m-1} a)`, where `W` is the coefficient along
  `q` (`Wick.wickOrder_WD`).
* For `m+1` edges, `0 < c` and `0 < d`, `χ'(m+1)` times the flux through the face `t_e = c` of the
  box of times is `(-1)^(n d) (-1)^((d-1) e) ∫ trace(P_0 ⋯ K_e ⋯ P_m a)`, with the heat kernel `K_c`
  in place of `P_ε^L` on the edge `e` (`Wick.masterOrder_boxFaceD`).

The integrals are over the positions and converge absolutely, and the trace is the Berezin integral.
So the definitions `wickOrder` and `masterOrder` are the signs of Wick's order. The proof is as
follows. At fixed times the mixed propagator of an edge is `K_e + dt_e p_e`, and the coefficient of
all the `dt_e` in their ordered product is a sign times the product of the `p_e`
(`Wick.coeff_testForm`). Then the integrals are exchanged, and the times are integrated edge by edge
(`Wick.integral_box`).
-/

@[expose] public section

namespace HTProof.Wick

open Grassmann MeasureTheory Set

variable {n m k H T : ℕ}

/-! ### The definitions -/

/-- **The pull back of forms along an edge**, that is, along the difference `x_v - x_w` of the
positions of its ends. It sends the generator `dx̄^a` to `dx̄_v^a - dx̄_w^a`, the generator `dx^ℝ_b`
to the same difference, and `dt` to zero. -/
noncomputable def edgePull (G : Graph n m) (e : Fin m) :
    Grassmann (Dir H T) →ₐ[ℂ] Grassmann (PosDir n H T) :=
  ExteriorAlgebra.map (LinearMap.pi fun j : PosDir n H T =>
    ((if G.src e = (ofLex j).1 then 1 else 0) - (if G.tgt e = (ofLex j).1 then 1 else 0) : ℂ) •
      LinearMap.proj (Sum.inlₗ (ofLex j).2))

/-- **The trace**: the Berezin integral over the differentials of all positions, with the
normalization of `dvol`. It is the coefficient of the product of all `dx̄_v^a` and `dx^ℝ_{v,b}`, in
their order, times `π^(-H)` for every vertex. -/
noncomputable def trace : Grassmann (PosDir n H T) →ₗ[ℂ] ℂ :=
  ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) • coeff Finset.univ

/-- The word at an edge: the indices of the pairs of `q` which belong to the edge `e`, in their
order. -/
def edgeWord (q : Fin k → Fin m × Fin H) (e : Fin m) : List (Fin H) :=
  ((List.finRange k).filter fun i => (q i).1 = e).map fun i => (q i).2

/-- **The factor of an edge** in the Feynman integral, for a form `ω` on spacetime: the holomorphic
derivatives of the word at the edge `e` act on `ω`, and the result is pulled back along the
difference of the positions of the ends of `e`. -/
noncomputable def edgeForm (G : Graph n m) (q : Fin k → Fin m × Fin H) (e : Fin m)
    (ω : Form (Space H T) (Dir H T)) : Form (Fin n → Space H T) (PosDir n H T) := fun x =>
  edgePull G e (Form.mapCoeff (holWord (edgeWord q e)) ω (x (G.src e) - x (G.tgt e)))

/-! ### The top coefficient at fixed positions and times -/

theorem trace_dilate (X : Grassmann (PosDir n H T)) :
    trace (dilate (-1) X) = (-1 : ℂ) ^ (n * (H + T)) * trace X := by
  have h : (Finset.univ : Finset (PosDir n H T)).card = n * (H + T) := by
    simp [← Fintype.card_congr toLex]
  simp only [trace, LinearMap.smul_apply, coeff_dilate, h, smul_eq_mul, mul_left_comm]

/-- The integral over the differentials of the positions in the definition of `w_Γ[a]`, for a form
in these differentials times all the `dt_e`. -/
theorem coeff_fibreMap_time (X : Grassmann (PosDir n H T)) :
    (coeff Finset.univ ∘ₗ fibreMap n m H T)
      (posEmbed X * (List.ofFn fun e : Fin m => θ (GraphDir.time e)).prod) = trace X := by
  -- the differentials of the positions in increasing order
  let l : List (PosDir n H T) := (List.finRange n).flatMap fun v =>
    (List.ofFn fun a : Fin H => toLex (v, Sum.inlₗ a)) ++ List.ofFn fun b : Fin T =>
      toLex (v, Sum.inrₗ b)
  have hl : l.Pairwise (· < ·) := by
    simp only [l, List.pairwise_flatMap, List.pairwise_append, List.pairwise_ofFn, List.mem_append,
      List.mem_ofFn]
    refine ⟨fun v _ => ⟨?_, ?_, ?_⟩, (List.sortedLT_finRange n).pairwise.imp ?_⟩ <;>
      simp +contextual [Prod.Lex.toLex_lt_toLex, or_imp, forall_and]
  have hi : Function.Injective (Sum.inlₗ : PosDir n H T → GraphDir n m H T) :=
    fun _ _ h => Sum.inl_injective (toLex.injective h)
  have ht : Function.Injective (GraphDir.time : Fin m → GraphDir n m H T) :=
    fun _ _ h => GraphDir.time_inj.mp h
  have hp : l.map Sum.inlₗ = (GraphDir.posList : List (GraphDir n m H T)) := by
    simp only [l, GraphDir.posList, List.map_flatMap, List.map_append, List.map_ofFn]
    rfl
  have hm (j) : j ∈ l := (List.mem_map_of_injective hi).mp
    (hp ▸ GraphDir.pos_mem_posList (ofLex j).1 (ofLex j).2)
  have he : posEmbed (m := m) = ext (Sum.inlₗ : PosDir n H T → GraphDir n m H T) :=
    ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => by
      simp only [LinearMap.comp_apply, Pi.basisFun_apply, AlgHom.toLinearMap_apply]
      exact (posEmbed_θ j).trans (ext_θ hi j).symm)
  have hτ : ext GraphDir.time (monomial (Finset.univ : Finset (Fin m))) =
      (List.ofFn fun e => θ (GraphDir.time e : GraphDir n m H T)).prod := by
    rw [monomial_univ _ (List.sortedLT_finRange m).pairwise List.mem_finRange, map_list_prod]
    simp [List.ofFn_eq_map, Function.comp_def, ext_θ ht]
  have hr : ext Sum.inlₗ (monomial (Finset.univ : Finset (PosDir n H T))) *
      ext GraphDir.time (monomial Finset.univ) = refElt n (m := m) H T Finset.univ := by
    rw [refElt, ← hp, monomial_univ l hl hm, map_list_prod]
    simp only [List.map_map, Function.comp_def, ext_θ hi]
  have h := apply_ext_mul_ext hi ht (fun i e h => Sum.inl_ne_inr (toLex.injective h))
    (coeff Finset.univ ∘ₗ fibreMap n m H T) (GraphDir.fibreSet Finset.univ)
    (fun κ _ => coeff_fibreMap_scale _ κ) (coeff Finset.univ) Finset.univ
    (fun κ _ => coeff_scale κ _) (fun j => iff_of_true (Finset.mem_univ _)
      (GraphDir.pos_mem_fibreSet _ _ _))
    (coeff Finset.univ) Finset.univ (fun κ _ => coeff_scale κ _)
    (fun e => by simp [GraphDir.time_mem_fibreSet])
    X (monomial Finset.univ) (monomial Finset.univ) (monomial Finset.univ)
  rw [hr, coeff_fibreMap_refElt, hτ, ← he] at h
  simpa [coeff, trace] using h

theorem edgePull_propagatorK (G : Graph n m) (e : Fin m) (p : SpaceTime H T) :
    edgePull G e (propagatorK p) = edgePull G e (propagator p) := by
  have h : edgePull G e (θ (Dir.time : Dir H T)) = 0 := by
    rw [edgePull, θ, ExteriorAlgebra.map_apply_ι, ← map_zero (ExteriorAlgebra.ι ℂ)]
    exact congrArg _ (funext fun j => by simp [Dir.time, Sum.inlₗ, Sum.inrₗ])
  rw [propagatorK, map_sub, map_mul, h, zero_mul, sub_zero]

/-- **The propagator on an edge** is `K_e + dt_e p_e`, where `K_e` and `p_e` are the pull backs of
`K_t` and `p_t`. -/
theorem propagatorAlong_edge (G : Graph n m) (e : Fin m) {p : GraphSpace n m H T} (hp : 0 < p.2 e) :
    propagatorAlong (graphFrame n m H T) (G.edgeMap e) 0 p =
      posEmbed (edgePull G e (propagatorK (G.edgeMap e p))) +
        θ (GraphDir.time e) * posEmbed (edgePull G e (propagatorP (G.edgeMap e p))) := by
  let N : (Dir H T → ℂ) →ₗ[ℂ] (GraphDir n m H T → ℂ) := LinearMap.pi fun j => match ofLex j with
    | Sum.inl p => ((if G.src e = (ofLex p).1 then 1 else 0) -
        (if G.tgt e = (ofLex p).1 then 1 else 0) : ℂ) • LinearMap.proj (Sum.inlₗ (ofLex p).2)
    | Sum.inr _ => 0
  have hN (u : Grassmann (Dir H T)) : posEmbed (edgePull G e u) = ExteriorAlgebra.map N u :=
    DFunLike.congr_fun ((ExteriorAlgebra.map_comp_map _ _).trans (congrArg _ (LinearMap.ext fun u =>
      funext fun j => by rcases h : ofLex j with p | i <;> simp [N, h]))) u
  let M := N + (LinearMap.proj Dir.time).smulRight (Pi.single (GraphDir.time e) 1)
  have hM (L : SpaceTime H T →L[ℝ] ℂ) : (graphFrame n m H T).symVec (L.comp (G.edgeMap e)) =
      M ((frame H T).symVec L) := by
    have h0 : L (0, 0) = 0 := map_zero L
    have h1 (u : Fin H → ℂ) : L ((-u, 0), 0) = -L ((u, 0), 0) := by rw [← map_neg]; simp
    have h2 (u : Fin T → ℝ) : L ((0, -u), 0) = -L ((0, u), 0) := by rw [← map_neg]; simp
    funext j
    induction j using Lex.rec with | _ j
    rcases j with p | i
    · rcases h : ofLex (ofLex p).2 with a | b <;>
        simp [Frame.symVec, graphFrame, M, N, GraphDir.time, Sum.inrₗ, Sum.inlₗ, frame, h,
          Pi.single_apply] <;> split_ifs <;> simp [h0, h1, h2, add_comm]
    · by_cases h : i = e <;>
        simp [Frame.symVec, graphFrame, M, N, GraphDir.time, Sum.inrₗ, h, h0, frame, Dir.time]
      rfl
  have h := propagatorAlong_comp_linear (graphFrame n m H T) (frame H T) (G.edgeMap e) M hM
    (ContinuousLinearMap.id ℝ _) 0 hp
  rw [propagatorAlong_id (show 0 < (G.edgeMap e p).2 from hp)] at h
  rw [edgePull_propagatorK, hN, hN]
  exact h.trans (map_split M N Dir.time _ (fun v => rfl) _)

theorem propagatorAlong_parity {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LinearOrder J] [Fintype J] (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) {p : E}
    (hp : 0 < (φ p).2) : HasParity (H + T) (propagatorAlong F φ 0 p) := fun c _ => by
  rw [propagatorAlong_apply _ _ _ hp, map_smul, dilate_prod, vecsAlong_length, smul_comm]

theorem edgePull_parity (G : Graph n m) (e : Fin m) {p : SpaceTime H T} (hp : 0 < p.2) :
    HasParity (H + T + 1 + 1) (edgePull G e (propagatorK p)) ∧
      HasParity (H + T + 1) (edgePull G e (propagatorP p)) := by
  have h : HasParity (H + T) (propagator p) :=
    propagatorAlong_id hp ▸ propagatorAlong_parity _ (ContinuousLinearMap.id ℝ _) hp
  have h' : HasParity (H + T) (edgePull G e (propagator p)) := h.map _
  exact ⟨fun c hc => by rw [edgePull_propagatorK, h' c hc, pow_succ, pow_succ, mul_assoc, hc,
    mul_one], (h.contract Dir.time).map _⟩

/-- Two powers of `-1` agree if the exponents differ by an even number. -/
theorem neg_one_pow_eq {A B : ℕ} (K : ℕ) (h : A = B + 2 * K) : (-1 : ℂ) ^ A = (-1) ^ B := by
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The top coefficient of an ordered product with one `dt_j` in each factor. -/
theorem coeff_product (X : Grassmann (PosDir n H T)) {R : Fin m → Grassmann (GraphDir n m H T)}
    {b u : Fin m → Grassmann (PosDir n H T)} {q : Fin m → ℕ}
    (hR : ∀ j, R j = posEmbed (b j) + θ (GraphDir.time j) * posEmbed (u j))
    (hu : ∀ j, HasParity (q j) (u j)) :
    coeff Finset.univ (fibreMap n m H T (posEmbed X * (List.ofFn R).prod)) =
      (-1 : ℂ) ^ (∑ j, (j.val + n * (H + T)) * q j) * trace ((List.ofFn u).prod * X) := by
  let κ (i : Fin m) (j : GraphDir n m H T) : ℂ := if j = GraphDir.time i then 0 else 1
  have hκ (i : Fin m) (X : Grassmann (PosDir n H T)) :
      scale (κ i) (posEmbed (m := m) X) = posEmbed X :=
    scale_posEmbed _ (fun p => ite_eq_right fun h => Sum.inl_ne_inr (toLex.injective h)) X
  have hu' (j) : HasParity (q j) (posEmbed (m := m) (u j)) := (hu j).map _
  have hp : (List.ofFn fun j => posEmbed (m := m) (u j)).prod = posEmbed (List.ofFn u).prod := by
    rw [map_list_prod, List.map_ofFn, Function.comp_def]
  have h := apply_prod_add (coeff Finset.univ ∘ₗ fibreMap n m H T) (posEmbed X)
    (fun j => posEmbed (b j)) (fun j => θ (GraphDir.time j) * posEmbed (u j))
    (fun i => scale (κ i)) (fun i x => by
      rw [coeff_fibreMap_scale, Finset.prod_eq_zero ((GraphDir.time_mem_fibreSet _ i).mpr
        (Finset.mem_univ i)) (show κ i _ = 0 from ite_eq_left rfl), zero_mul])
    (fun i => hκ i X) (fun i j => hκ i _) fun i j hij => by
      rw [map_mul, hκ, θ, scale_ι, mul_single, map_smul, show κ i (GraphDir.time j) = 1 from
        ite_eq_right fun h => hij (GraphDir.time_inj.mp h).symm, one_smul]
  rw [HasParity.prod_θ_mul _ hu', hp, mul_smul_comm, map_smul, ← mul_assoc, ← map_mul,
    coeff_fibreMap_time, smul_eq_mul, (HasParity.prod_ofFn hu).apply_mul trace_dilate, ← mul_assoc,
    ← pow_add] at h
  rw [funext hR]
  refine h.trans (congrArg (· * _) (neg_one_pow_eq (∑ j, q j) ?_))
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem testForm_eq (G : Graph n m) (a : TestForm n H T) (p : GraphSpace n m H T) :
    G.testForm a 0 p = posEmbed (a p.1) * (List.ofFn fun e =>
      propagatorAlong (graphFrame n m H T) (G.edgeMap e) 0 p).prod := by
  rw [Graph.testForm, Pi.mul_apply, Pi.list_prod_apply, List.map_ofFn]
  rfl

/-- **Wick's order.** The coefficient of `dt_1 ⋯ dt_m` in the Berezin integral of `a 𝒫_1 ⋯ 𝒫_m` is,
up to the sign `χ(m)`, the trace of `p_1 ⋯ p_m a`. -/
theorem coeff_testForm (G : Graph n m) (a : TestForm n H T) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    wickOrder (H + T) m * coeff Finset.univ (fibreMap n m H T (G.testForm a 0 p)) =
      trace ((List.ofFn fun e => edgePull G e (propagatorP (G.edgeMap e p))).prod * a p.1) := by
  have hs : m * (m - 1) / 2 = ∑ j : Fin m, j.val := by
    rw [← Finset.sum_range_id, Fin.sum_univ_eq_sum_range fun j => j]
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (H + T)
  rw [testForm_eq, coeff_product _ (fun e => propagatorAlong_edge G e (hp e))
    fun e => (edgePull_parity G e (hp e)).2, wickOrder, hs, ← mul_assoc, ← pow_add,
    neg_one_pow_eq (B := 0) ((∑ j : Fin m, j.val) * (H + T + 1) + m * n * r) ?_, pow_zero, one_mul]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  linear_combination (m * n) * hr

/-- **Wick's order on a face of the box.** For the edge `e`, whose time is fixed on the face, the
form `K_e` stands in place of `p_e`. -/
theorem coeff_testForm_marked (G : Graph n (m + 1)) (a : TestForm n H T)
    {p : GraphSpace n (m + 1) H T} (hp : ∀ j, 0 < p.2 j) (e : Fin (m + 1)) :
    masterOrder (H + T) (m + 1) *
        coeff Finset.univ (θ e * fibreMap n (m + 1) H T (G.testForm a 0 p)) =
      (-1 : ℂ) ^ (n * (H + T) + (H + T + 1) * e.val) * trace ((List.ofFn fun j => edgePull G j
        (if j = e then propagatorK (G.edgeMap j p) else propagatorP (G.edgeMap j p))).prod *
          a p.1) := by
  let R (j : Fin (m + 1)) := propagatorAlong (graphFrame n (m + 1) H T) (G.edgeMap j) 0 p
  have hR (j) : θ (GraphDir.time e) * R j = (-1 : ℂ) ^ (H + T) • (R j * θ (GraphDir.time e)) :=
    (propagatorAlong_parity _ (G.edgeMap j) (hp j)).θ_mul _
  -- the factors after moving `dt_e` to the edge `e`
  have he (j) : Function.update R e (θ (GraphDir.time e) * R e) j =
      posEmbed (if j = e then 0 else edgePull G j (propagatorK (G.edgeMap j p))) +
        θ (GraphDir.time j) * posEmbed (edgePull G j
          (if j = e then propagatorK (G.edgeMap j p) else propagatorP (G.edgeMap j p))) := by
    by_cases h : j = e
    · subst h
      simp [R, propagatorAlong_edge G j (hp j), mul_add, ← mul_assoc, θ_mul_self]
    · simp [R, propagatorAlong_edge G j (hp j), h]
  have hu (j) : HasParity (H + T + 1 + if j = e then 1 else 0) (edgePull G j
      (if j = e then propagatorK (G.edgeMap j p) else propagatorP (G.edgeMap j p))) := by
    split_ifs
    exacts [(edgePull_parity G j (hp j)).1, (edgePull_parity G j (hp j)).2]
  have hs : (m + 1) * (m + 1 + 1) / 2 = ∑ j : Fin (m + 1), j.val + (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range fun j => j, ← Finset.sum_range_succ, Finset.sum_range_id,
      mul_comm, Nat.add_sub_cancel]
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (H + T)
  rw [testForm_eq, time_fibre, map_smul, smul_eq_mul, ← mul_assoc (θ _), θ, ι_mul_dilate, ← θ,
    posEmbed, dilate_map, ← posEmbed, mul_assoc, mul_prod_update _ _ _ hR e, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, coeff_product _ he hu,
    (HasParity.prod_ofFn hu).apply_mul_dilate trace_dilate, masterOrder, hs, ← mul_neg_one,
    ← pow_succ]
  simp only [← mul_assoc, ← pow_add]
  refine congrArg (· * _) (neg_one_pow_eq ((∑ j : Fin (m + 1), j.val + m + 1) * (H + T + 1) + 1 +
    n * (H + T) + (m + 1) * n * r) ?_)
  simp only [mul_add _ _ (ite _ _ _), Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_true,
    Finset.sum_ite_eq', Finset.mem_univ]
  linear_combination ((m + 1) * n) * hr

/-! ### The integrals over the positions and the times -/

theorem prod_edgeWord (q : Fin k → Fin m × Fin H) (y : Fin m → Fin H → ℂ) :
    ∏ i, y (q i).1 (q i).2 = ∏ e, ((edgeWord q e).map (y e)).prod := by
  rw [← Finset.prod_fiberwise Finset.univ fun i => (q i).1]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [edgeWord, List.map_map, ← List.prod_toFinset _ ((List.nodup_finRange k).filter _)]
  refine Finset.prod_congr (by ext; simp) fun i hi => ?_
  have h : (q i).1 = e := by simpa using hi
  rw [Function.comp_apply, ← h]

/-- **The time integrals can be done edge by edge.** The time of the edge `e` is integrated with a
finite measure `ν e` on a compact set of positive times, and the integrand is an ordered product of
images `A e` of the mixed propagators. The integral over the positions converges absolutely. -/
theorem integral_box (G : Graph n m) (hG : G.Connected) {a : TestForm n H T} (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) (Λ : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (c c' : ℂ)
    (A : Fin m → Grassmann (Dir H T) →ₗ[ℂ] Grassmann (Dir H T))
    (hΛ : ∀ p, (∀ e, 0 < p.2 e) → c * Λ (G.testForm a 0 p) = c' * trace ((List.ofFn fun e =>
      edgePull G e (A e (propagator (G.edgeMap e p)))).prod * a p.1))
    (ν : Fin m → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] {K : Set ℝ} (hK : IsCompact K)
    (h0 : ∀ t ∈ K, 0 < t) (hν : ∀ e, (ν e).restrict K = ν e) :
    (Integrable fun x => c' * trace ((List.ofFn fun e => edgeForm G q e (fun y =>
      Grassmann.integral (ν e) fun t => A e (propagator (y, t))) x).prod * a x)) ∧
    c * ∫ t, (∫ x, G.boxIntegrand a q Λ (x, t)) ∂(Measure.pi ν) =
      c' * ∫ x, trace ((List.ofFn fun e => edgeForm G q e (fun y =>
        Grassmann.integral (ν e) fun t => A e (propagator (y, t))) x).prod * a x) := by
  have hπ : (Measure.pi ν).restrict (univ.pi fun _ => K) = Measure.pi ν := by
    simp only [Measure.restrict_pi_pi, hν]
  have hi := (G.gauss1_boxIntegrand q Λ hG ha).integrable_product (isCompact_univ_pi fun _ => hK)
    (fun t ht e => h0 _ (ht e trivial)) volume (Measure.pi ν)
  rw [IntegrableOn, ← Measure.prod_restrict, hπ, Measure.restrict_univ] at hi
  suffices hx : ∀ x, c * ∫ t, G.boxIntegrand a q Λ (x, t) ∂(Measure.pi ν) =
      c' * trace ((List.ofFn fun e => edgeForm G q e (fun y =>
        Grassmann.integral (ν e) fun t => A e (propagator (y, t))) x).prod * a x) by
    refine ⟨(hi.integral_prod_left.const_mul c).congr (.of_forall hx), ?_⟩
    rw [← integral_integral_swap (f := fun x t => G.boxIntegrand a q Λ (x, t)) hi,
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hx)
  intro x
  let F : (Fin m → Grassmann (Dir H T)) →ₘₗ[ℂ] ℂ :=
    (trace ∘ₗ LinearMap.mulRight ℂ (a x)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ m _).compLinearMap fun e => (edgePull G e).toLinearMap)
  have hF (v) : F v = trace ((List.ofFn fun e => edgePull G e (v e)).prod * a x) := rfl
  have hm := integral_multilinear F ν (fun e t => ((edgeWord q e).map fun b =>
    -yCoord b (x (G.src e) - x (G.tgt e), t)).prod •
      A e (propagator (x (G.src e) - x (G.tgt e), t))) fun e I => by
        simp only [map_smul, smul_eq_mul]
        exact integrable_word hK h0 (hν e) (coeff I ∘ₗ A e) (edgeWord q e) _
  simp only [hF, ← mapCoeff_holWord hK h0 (hν _)] at hm
  dsimp only [edgeForm]
  rw [← hm, ← integral_const_mul, ← integral_const_mul, ← hπ]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hK.measurableSet) fun t ht => ?_
  rw [← hF, F.map_smul_univ, hF, smul_eq_mul, mul_left_comm]
  exact (congrArg _ ((map_smul Λ _ _).trans (congrArg (· * _) (prod_edgeWord q fun e b =>
    -yCoord b (G.edgeMap e (x, t)))))).trans ((mul_left_comm _ _ _).trans
      (congrArg _ (hΛ (x, t) fun e => h0 _ (ht e trivial))))

/-- **The regulated graph integral is a Feynman integral in Wick's order.** For a connected graph, a
test form `a` and `0 < ε`, the integral `W^(ε,L)_Γ[a]` along the word `q`, times the sign `χ(m)`, is
the integral over the positions of the ordered product of the propagators `P_ε^L` on the edges, with
the derivatives of the word, times `a`. This integral converges absolutely. -/
theorem wickOrder_WD (G : Graph n m) (hG : G.Connected) {a : TestForm n H T} (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    (Integrable fun x =>
      trace ((List.ofFn fun e => edgeForm G q e (propagatorInt ε L) x).prod * a x)) ∧
    wickOrder (H + T) m * G.WD a q ε L =
      ∫ x, trace ((List.ofFn fun e => edgeForm G q e (propagatorInt ε L) x).prod * a x) := by
  obtain ⟨hi, h⟩ := integral_box G hG ha q (coeff Finset.univ ∘ₗ fibreMap n m H T)
    (wickOrder (H + T) m) 1 (fun _ => contract Dir.time)
    (fun p hp => (coeff_testForm G a hp).trans (one_mul _).symm)
    (fun _ => volume.restrict (Icc ε L)) isCompact_Icc (fun t ht => hε.trans_le ht.1)
    fun _ => by rw [Measure.restrict_restrict measurableSet_Icc, inter_self]
  simp only [one_mul] at hi
  rw [one_mul, ← Measure.restrict_pi_pi, ← volume_pi, pi_univ_Icc] at h
  refine ⟨hi, (congrArg _ (integral_congr_ae (.of_forall fun t => ?_))).trans h⟩
  rw [Graph.wD, fibreIntegral_eq_fibre]
  exact coeff_integral _ _ _

/-- An integral over a product with a point measure in one factor. -/
theorem integral_pi_dirac (e : Fin (m + 1)) (c : ℝ) (ν : Fin (m + 1) → Measure ℝ)
    [∀ j, SigmaFinite (ν j)] (h : ν e = Measure.dirac c) (f : (Fin (m + 1) → ℝ) → ℂ) :
    ∫ t, f t ∂(Measure.pi ν) =
      ∫ t, f (e.insertNth (α := fun _ => ℝ) c t) ∂(Measure.pi fun j => ν (e.succAbove j)) := by
  rw [← (measurePreserving_piFinSuccAbove ν e).symm.integral_comp', h, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left c).integral_map]
  rfl

/-- **The flux through a face of the box.** On the edge `e`, whose time is fixed to `c`, the factor
is the heat kernel `K_c`. On the other edges it is the propagator `P_ε^L`. The integral over the
positions converges absolutely. -/
theorem masterOrder_boxFaceD (G : Graph n (m + 1)) (hG : G.Connected) (hd : 0 < H + T)
    {a : TestForm n H T} (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1))
    {ε c : ℝ} (hε : 0 < ε) (L : ℝ) (hc : 0 < c) :
    (Integrable fun x => trace ((List.ofFn fun j => edgeForm G q j
      (if j = e then fun y => propagatorK (y, c) else propagatorInt ε L) x).prod * a x)) ∧
    masterOrder (H + T) (m + 1) * G.boxFaceD a q ε L e c =
      (-1 : ℂ) ^ (n * (H + T)) * ((-1) ^ ((H + T - 1) * e.val) * ∫ x, trace
        ((List.ofFn fun j => edgeForm G q j (if j = e then fun y => propagatorK (y, c)
          else propagatorInt ε L) x).prod * a x)) := by
  let ν (j : Fin (m + 1)) : Measure ℝ := if j = e then .dirac c else volume.restrict (Icc ε L)
  let A (j : Fin (m + 1)) : Grassmann (Dir H T) →ₗ[ℂ] Grassmann (Dir H T) :=
    if j = e then .id - LinearMap.mulLeft ℂ (θ Dir.time) ∘ₗ contract Dir.time else contract Dir.time
  have key (j) : IsFiniteMeasure (ν j) ∧ (ν j).restrict (insert c (Icc ε L)) = ν j ∧
      (∀ p, A j (propagator p) = if j = e then propagatorK p else propagatorP p) ∧
      (fun y : Space H T => Grassmann.integral (ν j) fun t => A j (propagator (y, t))) =
        if j = e then fun y => propagatorK (y, c) else propagatorInt ε L := by
    by_cases h : j = e <;> simp only [ν, A, h, ite_true, ite_false]
    · exact ⟨inferInstance, by simp [restrict_dirac], fun _ => rfl, funext fun y =>
        monomial.ext_elem fun I => (coeff_integral _ _ I).trans (integral_dirac _ _)⟩
    · exact ⟨inferInstance, by rw [Measure.restrict_restrict (measurableSet_Icc.insert c),
        inter_eq_self_of_subset_right (subset_insert _ _)], fun _ => rfl, rfl⟩
  have hf (j) := (key j).1
  obtain ⟨hi, h⟩ := integral_box G hG ha q
    (coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (θ e) ∘ₗ fibreMap n (m + 1) H T)
    (masterOrder (H + T) (m + 1)) ((-1) ^ (n * (H + T) + (H + T + 1) * e.val)) A
    (fun p hp => by simp only [(key _).2.2.1]; exact coeff_testForm_marked G a hp e) ν
    (isCompact_Icc.insert c) (fun t ht => ht.elim (· ▸ hc) fun ht => hε.trans_le ht.1)
    fun j => (key j).2.1
  simp only [(key _).2.2.2] at h hi
  rw [neg_one_pow_eq (B := n * (H + T) + (H + T - 1) * e) e (by
    rw [show H + T + 1 = H + T - 1 + 2 by omega]; ring), pow_add, mul_assoc,
    integral_pi_dirac e c ν (ite_eq_left rfl)] at h
  simp only [ν, e.succAbove_ne, ite_false] at h
  rw [← Measure.restrict_pi_pi, ← volume_pi, pi_univ_Icc] at h
  refine ⟨(integrable_const_mul_iff (isUnit_one.neg.pow _) _).mp hi,
    (congrArg _ (integral_congr_ae (.of_forall fun t => ?_))).trans h⟩
  rw [Graph.wD, fibreIntegral_eq_fibre]
  exact marked_integral _ _

end HTProof.Wick
