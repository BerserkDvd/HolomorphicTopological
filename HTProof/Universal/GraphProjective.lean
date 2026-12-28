module

public import HTProof.Universal.GraphTest
public import HTProof.Universal.GraphVanish
public import HTProof.Analysis.Dilation

/-!
# Statement U2: the form of a connected graph is projective

Layer U of `SPEC.md`, section 3.3. No field appears here.

For a connected graph, where all Schwinger times are positive:

* `Graph.omega_euler`: contraction of `ω_Γ(λ, z)` with the Euler vector field `∑ₑ tₑ ∂/∂tₑ`
  vanishes;
* `Graph.omega_dilate`: `ω_Γ(λ, z)` is invariant under `t ↦ c t` for `c > 0`.

These are the two properties which say that `ω_Γ` comes from a form on the quotient of the
space of positive Schwinger times by dilations. The quotient is not constructed here.

The first holds before integration: the one-forms of the integrand are annihilated by the
vector field `2 x̄ ∂/∂x̄ + x^ℝ ∂/∂x^ℝ + 2 t ∂/∂t` (`Graph.euler_symVec_yD`,
`Graph.euler_symVec_sD`), and Berezin integration over the differentials of the positions kills
a contraction with one of them. The second follows from the first and from the closedness of
`ω_Γ` (`Graph.u1a`) by `Form.dilate_eq`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

theorem euler_apply (q : GraphSpace n m H T) (w : GraphDir n m H T → ℂ) :
    euler q w = ∑ j, eulerCoeff q j * w j := by
  simp [euler, LinearMap.sum_apply]

/-- Every differential of a position is in the list over which Berezin integration is
taken. -/
theorem pos_mem_posList (v : Fin n) (i : Fin H ⊕ₗ Fin T) :
    (GraphDir.pos v i : GraphDir n m H T) ∈ GraphDir.posList := by
  revert i
  refine Lex.rec ?_
  rintro (a | b)
  · simp only [GraphDir.posList, List.mem_flatMap, List.mem_append, List.mem_ofFn]
    exact ⟨v, List.mem_finRange v, Or.inl ⟨a, rfl⟩⟩
  · simp only [GraphDir.posList, List.mem_flatMap, List.mem_append, List.mem_ofFn]
    exact ⟨v, List.mem_finRange v, Or.inr ⟨b, rfl⟩⟩

/-- The part in the differentials of the Schwinger times commutes with contraction with
`dt_e`. -/
theorem timePart_contract_time (e : Fin m) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.contract (GraphDir.time e) a) = Grassmann.contract e (timePart a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : Grassmann.contract (GraphDir.time e)
        (algebraMap ℂ (Grassmann (GraphDir n m H T)) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    have h2 : Grassmann.contract e (algebraMap ℂ (Grassmann (Fin m)) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [h1, map_zero, AlgHom.commutes, h2]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    have hι : timePart (ExteriorAlgebra.ι ℂ v : Grassmann (GraphDir n m H T))
        = ExteriorAlgebra.ι ℂ (LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) v) :=
      ExteriorAlgebra.map_apply_ι _ v
    change timePart (Grassmann.contract (GraphDir.time e) (ExteriorAlgebra.ι ℂ v * x))
      = Grassmann.contract e (timePart (ExteriorAlgebra.ι ℂ v * x))
    rw [Grassmann.contract_ι_mul, map_sub, map_smul, map_mul, map_mul, hx, hι,
      Grassmann.contract_ι_mul]
    rfl

/-- If contraction with the Euler vector field of positions and Schwinger times annihilates an
element, then contraction with the Euler vector field of the Schwinger times annihilates its
integral over the differentials of the positions. -/
theorem eulerContract_fibreMap (p : GraphSpace n m H T) (a : Grassmann (GraphDir n m H T))
    (ha : ∑ j, eulerCoeff p j • Grassmann.contract j a = 0) :
    Grassmann.eulerContract p.2 (fibreMap n m H T a) = 0 := by
  have h := congrArg (fibreMap n m H T) ha
  rw [map_sum, map_zero, sum_graphDir] at h
  -- the differentials of the positions do not contribute
  have hpos : ∀ q : PosDir n H T,
      fibreMap n m H T (eulerCoeff p (Sum.inlₗ q) • Grassmann.contract (Sum.inlₗ q) a) = 0 := by
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have hmem : (Sum.inlₗ (toLex (v, i)) : GraphDir n m H T) ∈ GraphDir.posList :=
      pos_mem_posList v i
    rw [map_smul, fibreMap_apply, Grassmann.berezin_contract_of_mem _ hmem, map_zero, smul_zero,
      smul_zero]
  have htime : ∀ e : Fin m,
      fibreMap n m H T (eulerCoeff p (Sum.inrₗ e) • Grassmann.contract (Sum.inrₗ e) a)
        = (2 * (-1 : ℂ) ^ (GraphDir.posList : List (GraphDir n m H T)).length)
          • (((p.2 e : ℝ) : ℂ) • Grassmann.contract e (fibreMap n m H T a)) := by
    intro e
    have hE : eulerCoeff p (Sum.inrₗ e) = 2 * ((p.2 e : ℝ) : ℂ) := rfl
    have hc : Grassmann.contract (Sum.inrₗ e : GraphDir n m H T) a
        = Grassmann.contract (GraphDir.time e) a := rfl
    rw [map_smul, hE, hc, fibreMap_apply, fibreMap_apply, Grassmann.berezin_contract, map_smul,
      timePart_contract_time, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  simp only [hpos, Finset.sum_const_zero, zero_add, htime] at h
  rw [← Finset.smul_sum] at h
  have hne : (2 * (-1 : ℂ) ^ (GraphDir.posList : List (GraphDir n m H T)).length) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [Grassmann.eulerContract_apply]
  exact (smul_eq_zero.mp h).resolve_left hne

/-- Contraction with a covector which vanishes on the vectors kills their ordered product. -/
theorem contractLeft_prod_eq_zero {J : Type*} (d : Module.Dual ℂ (J → ℂ)) (l : List (J → ℂ))
    (h : ∀ v ∈ l, d v = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (J → ℂ))) d
      ((l.map (ExteriorAlgebra.ι ℂ)).prod) = 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact CliffordAlgebra.contractLeft_one _ _
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (J → ℂ))) (d := d) v
      ((l.map (ExteriorAlgebra.ι ℂ)).prod)
    rw [show ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι (0 : QuadraticForm ℂ (J → ℂ)) v from rfl,
      h1, h v List.mem_cons_self, zero_smul, ih fun w hw => h w (List.mem_cons_of_mem _ hw),
      mul_zero, sub_zero]

/-- Contraction with the Euler vector field as a combination of the contractions with the
generators. -/
theorem contractLeft_euler (q : GraphSpace n m H T) (a : Grassmann (GraphDir n m H T)) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (GraphDir n m H T → ℂ))) (euler q) a
      = ∑ j, eulerCoeff q j • Grassmann.contract j a := by
  simp only [euler, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

theorem anchor_fst_castSucc (p : GraphSpace n m H T) (v : Fin n) :
    (anchor n m H T p).1 (Fin.castSucc v) = p.1 v := by
  simp [anchor]

theorem anchor_fst_last (p : GraphSpace n m H T) : (anchor n m H T p).1 (Fin.last n) = 0 := by
  simp [anchor]

/-- The components of the Euler vector field at one vertex. -/
noncomputable def posEuler (x : Space H T) (i : Fin H ⊕ₗ Fin T) : ℂ :=
  match ofLex i with
  | Sum.inl a => 2 * (starRingEnd ℂ) (x.1 a)
  | Sum.inr b => ((x.2 b : ℝ) : ℂ)

theorem posEuler_zero (i : Fin H ⊕ₗ Fin T) : posEuler (0 : Space H T) i = 0 := by
  revert i
  refine Lex.rec ?_
  rintro (a | b) <;> simp [posEuler]

theorem sum_posDir {A : Type*} [AddCommMonoid A] (g : PosDir n H T → A) :
    ∑ q, g q = ∑ v : Fin n, ∑ i : Fin H ⊕ₗ Fin T, g (toLex (v, i)) := by
  rw [← Equiv.sum_comp toLex g, Fintype.sum_prod_type]

/-- The Euler contraction for `n` vertices, on a vector restricted from `n + 1` vertices, is
the Euler contraction at the anchored point: the last vertex is at the origin. -/
theorem euler_funLeft_castDir (p : GraphSpace n m H T) (w : GraphDir (n + 1) m H T → ℂ) :
    euler p (LinearMap.funLeft ℂ ℂ castDir w) = euler (anchor n m H T p) w := by
  rw [euler_apply, euler_apply, sum_graphDir, sum_graphDir, sum_posDir, sum_posDir,
    Fin.sum_univ_castSucc]
  have hlast : ∑ i : Fin H ⊕ₗ Fin T,
      eulerCoeff (anchor n m H T p) (Sum.inlₗ (toLex (Fin.last n, i)))
        * w (Sum.inlₗ (toLex (Fin.last n, i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have h : eulerCoeff (anchor n m H T p) (Sum.inlₗ (toLex (Fin.last n, i)))
          = posEuler ((anchor n m H T p).1 (Fin.last n)) i := rfl
      rw [h, anchor_fst_last, posEuler_zero, zero_mul]
  rw [hlast, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : eulerCoeff (anchor n m H T p) (Sum.inlₗ (toLex (Fin.castSucc v, i)))
      = posEuler ((anchor n m H T p).1 (Fin.castSucc v)) i := rfl
  have h2 : eulerCoeff p (Sum.inlₗ (toLex (v, i))) = posEuler (p.1 v) i := rfl
  rw [h1, h2, anchor_fst_castSucc]
  rfl

/-- The Euler vector field annihilates the one-forms of an anchored edge. -/
theorem Graph.euler_anchoredVec (G : Graph (n + 1) m) (e : Fin m) {p : GraphSpace n m H T}
    (hp : 0 < p.2 e) :
    ∀ v ∈ vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) p, euler p v = 0 := by
  intro v hv
  rw [G.vecsAlong_anchored] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  rw [euler_funLeft_castDir]
  simp only [vecsAlong, List.mem_append, List.mem_ofFn] at hw
  rcases hw with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact G.euler_symVec_yD e a (q := anchor n m H T p) hp
  · exact G.euler_symVec_sD e b (q := anchor n m H T p) hp

/-- Where all Schwinger times are positive, the graph integrand with the last vertex at the
origin is a function times the ordered product of the vectors of its one-forms. -/
theorem Graph.anchoredForm_apply (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    G.anchoredForm lam z p
      = (planeWave lam p
          * ((List.finRange m).map fun e => weightAt (z e) (G.anchoredEdgeMap e p)).prod)
        • (((List.finRange m).flatMap fun e =>
            vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) p).map
              (ExteriorAlgebra.ι ℂ)).prod := by
  rw [Graph.anchoredForm, Pi.mul_apply, List.ofFn_eq_map,
    prod_propagatorAlong_apply (graphFrame n m H T) (fun e => G.anchoredEdgeMap e) z
      (List.finRange m) (fun e _ => hp e), ← smul_smul]
  exact (Algebra.smul_def _ _).symm

/-- Before the integration over the positions, contraction with the Euler vector field of the
Schwinger times annihilates the Berezin integral of the graph integrand. -/
theorem Graph.eulerContract_fibreMap_anchoredForm (G : Graph (n + 1) m)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    Grassmann.eulerContract p.2 (fibreMap n m H T (G.anchoredForm lam z p)) = 0 := by
  refine eulerContract_fibreMap p _ ?_
  rw [← contractLeft_euler, G.anchoredForm_apply lam z hp, map_smul, contractLeft_prod_eq_zero,
    smul_zero]
  intro v hv
  obtain ⟨e, -, hve⟩ := List.mem_flatMap.mp hv
  exact G.euler_anchoredVec e (hp e) v hve

/-- **Statement U2 of `SPEC.md`, first part.** For a connected graph, contraction of the form
`ω_Γ(λ, z)` with the Euler vector field `∑ₑ tₑ ∂/∂tₑ` vanishes where all Schwinger times are
positive. -/
theorem Graph.omega_euler (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Grassmann.eulerContract t (G.omega T lam z t) = 0 := by
  have hdom := G.anchoredForm_dominated (H := H) (T := T) hG lam z ht
  have hint : ∀ K, Integrable (fun x : Fin n → Space H T =>
      Grassmann.coeff K (fibreMap n m H T (G.anchoredForm lam z (x, t)))) volume := fun K =>
    (FibreDominated.linear hdom (Grassmann.coeff K ∘ₗ fibreMap n m H T)).integrable
  rw [Graph.omega, fibreIntegral_eq_fibre]
  change Grassmann.eulerContract t (Grassmann.integral volume fun x : Fin n → Space H T =>
    fibreMap n m H T (G.anchoredForm lam z (x, t))) = 0
  rw [← Grassmann.integral_linear volume (Grassmann.eulerContract t) _ hint]
  have h0 : (fun x : Fin n → Space H T =>
      Grassmann.eulerContract t (fibreMap n m H T (G.anchoredForm lam z (x, t))))
      = fun _ => 0 :=
    funext fun x => G.eulerContract_fibreMap_anchoredForm lam z (p := (x, t)) ht
  rw [h0]
  simp [Grassmann.integral]

/-- **Statement U2 of `SPEC.md`, second part.** For a connected graph, the form `ω_Γ(λ, z)` is
invariant under the dilations `t ↦ c t` of the Schwinger times, `c > 0`. -/
theorem Graph.omega_dilate (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {c : ℝ} (hc : 0 < c) :
    Grassmann.dilate (c : ℂ) (G.omega T lam z (c • t)) = G.omega T lam z t := by
  have hframe : timeFrame m = coordFrame (Fin m) := rfl
  refine Form.dilate_eq (U := posTimes m) isOpen_posTimes
    (fun s hs c' hc' e => by simpa using mul_pos hc' (hs e))
    (fun s hs => G.omega_diffAt T hG lam z hs) (fun s hs => ?_)
    (fun s hs => G.omega_euler T hG lam z hs) ht hc
  rw [← hframe]
  exact G.u1a H T hG lam z s hs

/-- The part in the differentials of the Schwinger times commutes with dilations. -/
theorem timePart_dilate (c : ℂ) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.dilate c a) = Grassmann.dilate c (timePart a) := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.dilate c)
      = (Grassmann.dilate c).comp timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp [timePart, Grassmann.dilate]
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after a dilation of all generators:
the dilation of the Schwinger times comes out with the power `c ^ ((H + T) n)`. -/
theorem fibreMap_dilate (c : ℂ) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.dilate c a)
      = c ^ ((H + T) * n) • Grassmann.dilate c (fibreMap n m H T a) := by
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_dilate, posList_length, map_smul,
    timePart_dilate, map_smul, smul_comm]

/-- The integral over the differentials of the positions of a product of `k` vectors has
degree `k - (H + T) n`: its other coefficients vanish. -/
theorem coeff_fibreMap_prod (l : List (GraphDir n m H T → ℂ)) (w : ℂ) (I : Finset (Fin m))
    (hI : I.card + (H + T) * n ≠ l.length) :
    Grassmann.coeff I (fibreMap n m H T (w • (l.map (ExteriorAlgebra.ι ℂ)).prod)) = 0 := by
  have h1 : Grassmann.dilate (2 : ℂ) (w • (l.map (ExteriorAlgebra.ι ℂ)).prod)
      = (2 : ℂ) ^ l.length • (w • (l.map (ExteriorAlgebra.ι ℂ)).prod) := by
    rw [map_smul, Grassmann.dilate_prod, smul_comm]
  have h2 := fibreMap_dilate (n := n) (m := m) (H := H) (T := T) (2 : ℂ)
    (w • (l.map (ExteriorAlgebra.ι ℂ)).prod)
  rw [h1, map_smul] at h2
  generalize fibreMap n m H T (w • (l.map (ExteriorAlgebra.ι ℂ)).prod) = b at h2 ⊢
  have h3 := congrArg (Grassmann.coeff I) h2
  simp only [map_smul, smul_eq_mul, Grassmann.coeff_dilate] at h3
  have h4 : ((2 : ℂ) ^ l.length - 2 ^ (I.card + (H + T) * n)) * Grassmann.coeff I b = 0 := by
    rw [pow_add]
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exfalso
    have h5 : (2 : ℂ) ^ l.length = 2 ^ (I.card + (H + T) * n) := sub_eq_zero.mp h
    have h6 : (2 : ℕ) ^ l.length = 2 ^ (I.card + (H + T) * n) := by exact_mod_cast h5
    exact hI (Nat.pow_right_injective le_rfl h6).symm
  · exact h

/-- **Statement U2 of `SPEC.md`, the degree.** The form `ω_Γ(λ, z)` has degree
`(H + T) (m - n)`, which is `d b₁(Γ)`: its coefficients of other degrees vanish. -/
theorem Graph.omega_degree (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (I : Finset (Fin m))
    (hI : I.card + (H + T) * n ≠ (H + T) * m) :
    Grassmann.coeff I (G.omega T lam z t) = 0 := by
  rw [Graph.omega, fibreIntegral_eq_fibre]
  change Grassmann.coeff I (Grassmann.integral volume fun x : Fin n → Space H T =>
    fibreMap n m H T (G.anchoredForm lam z (x, t))) = 0
  rw [Grassmann.coeff_integral]
  have h0 : ∀ x : Fin n → Space H T,
      Grassmann.coeff I (fibreMap n m H T (G.anchoredForm lam z (x, t))) = 0 := by
    intro x
    rw [G.anchoredForm_apply lam z (p := (x, t)) ht]
    refine coeff_fibreMap_prod _ _ I ?_
    have hlen : ((List.finRange m).flatMap fun e =>
        vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (x, t)).length = (H + T) * m := by
      simp [List.length_flatMap, vecsAlong_length, mul_comm]
    rw [hlen]
    exact hI
  simp [h0]

end HTProof
