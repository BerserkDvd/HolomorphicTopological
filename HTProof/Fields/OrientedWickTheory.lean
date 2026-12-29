module

public import HTProof.Fields.DefectCollisionDescent
public import HTProof.Fields.IntrinsicWickTheory

/-!
# The signs of Wick's theorem for a defect without fields of its own

Layer F, for statement D8 of `SPEC.md`, section 7. The bulk has dimension `d = h+r+t+s` and the
defect dimension `p = h+t`, which can be zero. The defect has no fields of its own, so every edge is
a bulk edge. In the sums of `DefectOriented.lean`, called the auxiliary sums below, the raw term of
a graph is multiplied by `volumeSign` in the action and by `faceSign` in the anomaly. The signs of
Wick's theorem are `mixedOrder` and `mixedMaster`, for the empty set of defect edges. What they mean
is proved in `IntrinsicWickAmplitude.lean`. This applies here, because the raw amplitudes and
anomalies are the same (`withoutFields_density`, `withoutFields_anomalyAt`).

For `d` odd the two kinds of signs agree, up to a global sign of the anomaly. For `d` even multiply
the pairing by `c = i` or `c = -i`, and for `p` odd also the coupling on the defect. A graph with
`x` edges and `a` defect vertices is multiplied by `c^x` or by `c^(x+a)`. The sums with the signs of
Wick's theorem are combinations of the auxiliary sums of the two rescaled theories
(`wick_expansion`, `master_expansion`).

The vector fields of the two rescaled theories are multiples of one vector field (`bulkEta_scaled`,
`eta_scaled`). Its component on the defect is `defectEta g δ`: `(-1)^p` times the sum over the tight
graphs with at least one defect vertex, with the sign `mixedMaster`. The comparison uses that
`d b + p a = (d-1) x + p + 1` for a tight graph with `b` bulk vertices (`tight_count`). The
presentations of the couplings do not matter (`defectEta_eq`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator TensorProduct Koszul Operator.PairingData
open Graph.Defect (Diagram Series)
open Graph.Defect.Intrinsic (mixedOrder mixedMaster oddVertices)
open Intrinsic (Orientation wickOrientation masterOrientation defectFactor masterCoeff)
open Complex (I)
open scoped Classical

section Signs

variable {h t r s : ℕ} (d : Diagram h t r s) (hu : d.Dᶜ.Nonempty)

/-- A graph with bulk and defect vertices, as a graph with two kinds of edges. No edge is a defect
edge. A graph without bulk vertices need not be considered: a bulk edge between two defect vertices
gives zero (`Graph.Defect.Intrinsic.direct_zero`). -/
def withoutFields : Graph.Defect.Intrinsic.Diagram h t r s :=
  ⟨d.n, d.m, d.k, d.D, d.marked, hu, d.G, d.connected, ∅, Finset.empty_subset _, d.a, d.test, d.q⟩

/-- For the empty set of defect edges the densities of the two definitions agree. -/
theorem density_empty (a : TestForm d.n (h+r) (t+s)) (K : Finset (Fin (d.m+1))) :
    Graph.Defect.Intrinsic.density d.D d.G ∅ h t r s d.q a K =
      Graph.Defect.componentDensity d.D d.G h t r s d.q a K := by
  unfold Graph.Defect.Intrinsic.density Graph.Defect.componentDensity
  rw [Graph.Defect.Intrinsic.no_intrinsic]

/-- For the empty set of defect edges the integrands of the two definitions agree. -/
theorem integrand_empty (a : TestForm d.n (h+r) (t+s)) :
    Graph.Defect.Intrinsic.density d.D d.G ∅ h t r s d.q a Finset.univ =
      Graph.Defect.integrand d.D d.G h t r s d.q a := by
  rw [density_empty]
  unfold Graph.Defect.componentDensity Graph.Defect.integrand
  rw [Graph.Defect.output_top]

/-- **The raw amplitude** is the one of `IntrinsicWickAmplitude.lean`. So `mixedOrder`, without
defect edges, is its sign in Wick's theorem (`Diagram.mixedOrder_regulated` in that file). -/
theorem withoutFields_density : (withoutFields d hu).density = d.density := integrand_empty d d.a

/-- **The raw anomaly** is the one of `IntrinsicWickAmplitude.lean`. So `mixedMaster`, without
defect edges, is its sign in Wick's theorem (`Diagram.mixedMaster_anomalyAt` in that file). -/
theorem withoutFields_anomalyAt (ε L : ℝ) :
    (withoutFields d hu).anomalyAt ε L = d.anomalyAt ε L := by
  have h1 (e) : (withoutFields d hu).upperDensity L e = d.upperDensity L e := by
    unfold Graph.Defect.Intrinsic.Diagram.upperDensity Diagram.upperDensity
    exact congrArg (fun F => Graph.Defect.face (d.faceSign e) F e L) (density_empty d d.a _)
  have h2 : (withoutFields d hu).kinetic = d.kinetic := integrand_empty d _
  unfold Graph.Defect.Intrinsic.Diagram.anomalyAt Diagram.anomalyAt
  simp only [h1, h2]
  rfl

end Signs

section Orient

variable {R σ : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}

/-- Multiply the raw term of each graph by the value of the orientation, for the empty set of defect
edges. -/
def orient (χ : Orientation) : Mixed h t r s σ R →ₗ[ℂ] Mixed h t r s σ R :=
  Finsupp.lsum ℂ fun d => χ d.D d.G ∅ • Finsupp.lsingle d

/-- The raw term of one graph is multiplied by the value of the orientation. -/
theorem orient_single (χ : Orientation) (d : Diagram h t r s) (z : Response σ R) :
    orient χ (Finsupp.single d z) = χ d.D d.G ∅ • Finsupp.single d z := by
  simp [orient]

/-- A functional of the graphs on the sum with orientation is the functional with the orientation as
an additional factor. -/
theorem eval_orient (χ : Orientation) (f : Diagram h t r s → ℂ) (x : Mixed h t r s σ R) :
    Series.eval f (orient χ x) = Series.eval (fun d => χ d.D d.G ∅ * f d) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d z =>
    rw [orient_single, map_smul]
    simp [Series.eval, smul_smul]

/-- The sum depends only on the values of the orientation for the empty set of defect edges. -/
theorem orient_congr {χ χ' : Orientation}
    (hχ : ∀ d : Diagram h t r s, χ d.D d.G ∅ = χ' d.D d.G ∅) (x : Mixed h t r s σ R) :
    orient χ x = orient χ' x := by
  unfold orient
  simp only [hχ]

/-- A linear combination of sums with two orientations is the sum with the linear combination of the
orientations. -/
theorem orient_combine (χ χ' ω : Orientation) (y z : ℂ) (x : Mixed h t r s σ R) :
    y • orient ω (orient χ x) + z • orient ω (orient χ' x) =
      orient (fun D F E => (y * χ D F E + z * χ' D F E) * ω D F E) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, smul_add, smul_add, add_add_add_comm, hx, hy]
  | single d z =>
    simp only [orient_single, map_smul, smul_smul, ← add_smul]
    congr 1
    ring

end Orient

section Terms

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s k n m : ℕ}

section Words

variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (D : Finset (Fin (n+1)))
  (hd : D.Nonempty) (a : Fin k → ι) (w : Fin k → Fin (n+1)) (b : R) (A : Graph (n+1) m)
  (hg : A.Connected) (hk : 0 < k)

/-- All raw terms of a matching belong to the same graph, so they are multiplied by the same
number. -/
theorem polynomial_orient (χ : Orientation) (Q : EdgeJets m (Fin k) (h+r)) :
    orient χ (polynomial (t := t) (s := s) φ D hd a w b A hg hk Q) =
      χ D A ∅ • polynomial φ D hd a w b A hg hk Q := by
  have he (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
      orient χ (edgeWord (t := t) (s := s) φ D hd a w b A hg hk q l) =
        χ D A ∅ • edgeWord φ D hd a w b A hg hk q l := by
    cases m with
    | zero => exact (map_zero (orient χ)).trans (smul_zero _).symm
    | succ m => simp only [edgeWord, map_sum, orient_single, Finset.smul_sum]
  simp only [polynomial, map_sum, map_smul, he, Finset.smul_sum, smul_comm (χ D A ∅)]

/-- If the coefficient is multiplied by a number `z`, the raw terms are multiplied by `z`. -/
theorem polynomial_smul (z : ℂ) (Q : EdgeJets m (Fin k) (h+r)) :
    polynomial (t := t) (s := s) φ D hd a w (z • b) A hg hk Q =
      z • polynomial φ D hd a w b A hg hk Q := by
  have he (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
      edgeWord (t := t) (s := s) φ D hd a w (z • b) A hg hk q l =
        z • edgeWord φ D hd a w b A hg hk q l := by
    cases m with
    | zero => exact (smul_zero _).symm
    | succ m => simp only [edgeWord, tmul_smul, Finset.smul_sum, Finsupp.smul_single]
  simp only [polynomial, he, Finset.smul_sum, smul_comm z]

end Words

variable (G : PairingData ι (h+r) (t+s)) (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (ψ : TestField G.odd (h+r) (t+s) σ J) (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching (JetWord.owner x))

/-- The raw terms of a matching are multiplied by the value of the orientation at its graph. -/
theorem term_orient (χ : Orientation) : orient χ (term D hd G ψ ℏ x u c p) =
    χ D (graph p) ∅ • term D hd G ψ ℏ x u c p := by
  unfold term
  split
  · rw [map_smul, polynomial_orient, smul_comm]
  · rw [map_zero, smul_zero]

/-- If the pairing is multiplied by `κ` and the inputs on the defect by `v`, a graph with `x` edges
and `a` defect vertices is multiplied by `κ^x v^a`. -/
theorem term_scale (κ v : ℂ) :
    term D hd (G.scale κ) ψ ℏ x u (fun i => (if i ∈ D then v else 1) • c i) p =
      (κ ^ p.val.card * v ^ D.card) • term D hd G ψ ℏ x u c p := by
  have hc : ∏ i, (if i ∈ D then v else 1) = v ^ D.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hw : (G.scale κ).matchWeight x u (fun i => (if i ∈ D then v else 1) • c i) ℏ p =
      v ^ D.card • G.matchWeight x u c ℏ p := by
    unfold PairingData.matchWeight
    rw [collect_smul, hc, mul_smul_comm]
  unfold term
  split
  · rw [hw, polynomial_smul, G.wickFactor_scale κ, smul_smul, smul_smul]
    congr 1
    ring
  · rw [smul_zero]

/-- Only the tight graphs contribute to the vector field. -/
theorem etaTerm_tight (hc : 0 < r+s) (hn : ¬Graph.Defect.Laman D (graph p) h t r s) :
    etaTerm D hd hc G ℏ x u c p = 0 := by
  unfold etaTerm outputSymbol edgeSymbol
  split
  · simp only [Graph.Defect.poly_zero _ _ _ _ _ hc hn, map_zero, mul_zero, smul_zero,
      Finset.sum_const_zero, zero_tmul]
  · rfl

end Terms

/-- The weight of a graph if the pairing is multiplied by `κ` and the coupling on the defect by
`v`. -/
def character (κ v : ℂ) : Orientation := fun {_ m} D _ _ => κ ^ m * v ^ D.card

section Presentations

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (κ v : ℂ)

/-- A presentation of the bulk coupling, for the pairing multiplied by `κ`. -/
def presentBulk : Presentation (G.scale κ) P (h+r+(t+s)) g :=
  Intrinsic.scaled (F := G) (F' := G.scale κ) 1 rfl B
    ((congrArg (G.present B.word) (funext fun i => one_smul ℂ (B.coeff i))).trans B.presents)

/-- A presentation of the coupling on the defect multiplied by `v`. -/
def presentLine : Presentation (labels (G.scale κ).odd h t r) P (h+t) (v • δ) :=
  Intrinsic.scaled (F := labels G.odd h t r) (F' := labels G.odd h t r) v rfl Y
    (((labels G.odd h t r).present_smul _ _ _).trans (congrArg _ Y.presents))

variable (φ : TestField G.odd (h+r) (t+s) σ J) (b : ℕ)

/-- The auxiliary sums in terms of the raw one. -/
theorem weighted_eq (f : Weight) :
    weighted φ B Y f b = orient (fun D _ _ => f D) (expansion φ B Y b) := by
  have hq {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
      orient (fun D _ _ => f D) (tuple φ B Y e) = f (marked e) • tuple φ B Y e := by
    unfold tuple
    split
    · simp only [map_sum, term_orient, Finset.smul_sum]
    · rw [map_zero, smul_zero]
  simp only [weighted, expansion, order, map_sum, map_smul, hq]

/-- **Rescaling** the pairing and the coupling on the defect multiplies a graph with `x` edges and
`a` defect vertices by `κ^x v^a`. -/
theorem expansion_scale :
    expansion (G := G.scale κ) φ (presentBulk B κ) (presentLine Y κ v) b =
      orient (character κ v) (expansion φ B Y b) := by
  have hq {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
      tuple (G := G.scale κ) φ (presentBulk B κ) (presentLine Y κ v) e =
        orient (character κ v) (tuple φ B Y e) := by
    have hc : (Sum.elim (fun i => (1 : ℂ) • B.coeff i) (fun i => v • Y.coeff i) ∘ e) =
        fun i => (if i ∈ marked e then v else 1) • (Sum.elim B.coeff Y.coeff ∘ e) i := by
      funext i
      simp only [Function.comp_apply, marked, Finset.mem_filter, Finset.mem_univ, true_and]
      cases e i <;> simp
    unfold tuple
    by_cases hd : (marked e).Nonempty
    · refine (dite_eq_left hd).trans (Eq.trans ?_ (congrArg _ (dite_eq_left hd).symm))
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Eq.trans ?_ ((term_scale G (marked e) hd φ _ _ _ _ p κ v).trans
        (term_orient G (marked e) hd φ _ _ _ _ p (character κ v)).symm)
      rw [← hc]
      rfl
    · refine (dite_eq_right hd).trans (Eq.trans ?_ (congrArg _ (dite_eq_right hd).symm))
      exact (map_zero _).symm
  unfold expansion
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold order
  rw [map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  exact hq e

end Presentations

section Factors

variable (h t r s : ℕ)

/-- The factor of the pairing in the rescaled theory: `c` if the dimension of the bulk is even. -/
abbrev pairingFactor (c : ℂ) : ℂ := defectFactor (h+r) (t+s) c

/-- The factor of the coupling on the defect in the rescaled theory: `c` if the dimension of the
bulk is even and that of the defect odd. -/
def lineFactor (c : ℂ) : ℂ := if Even (h+r+(t+s)) ∧ ¬Even (h+t) then c else 1

/-- The weight of a graph in the rescaled theory. -/
def factors (c : ℂ) : Orientation := character (pairingFactor h t r s c) (lineFactor h t r s c)

variable {n m : ℕ} (D : Finset (Fin n)) (A : Graph n m)

/-- The signs of Wick's theorem without defect edges. For a bulk of odd dimension they are `1` and
`-1`. For even dimension they depend on the number of edges and, if the defect has odd dimension, on
the number of defect vertices. -/
theorem signs_empty :
    wickOrientation h t r s D A ∅ = (if Even (h+r+(t+s)) then
      (-1) ^ (m.choose 2 + m * oddVertices D h t r s) else 1) ∧
    masterOrientation h t r s D A ∅ = if Even (h+r+(t+s)) then
      -(-1) ^ ((m+1).choose 2 + m * oddVertices D h t r s) else -1 := by
  have h1 : Graph.Defect.Intrinsic.wickPhase (∅ : Finset (Fin m)) h t r s = 1 :=
    Graph.Defect.Intrinsic.uniform_phase ∅ (d := h+r+(t+s)) fun i => by
      simp [Graph.Defect.Intrinsic.edgeDegree]
  unfold wickOrientation masterOrientation mixedOrder mixedMaster
  rw [h1]
  split_ifs with hd <;> simp [Graph.Defect.Intrinsic.evenEdges, hd]

/-- The auxiliary signs and the weights of the rescaled theories, for a bulk of even dimension. -/
theorem auxiliary_even (hd : Even (h+r+(t+s))) (hc : 0 < h+r+(t+s)) :
    volumeSign D h t r s = (-1) ^ (oddVertices D h t r s).choose 2 ∧
      faceSign D h t r s = (-1) ^ (oddVertices D h t r s + 1).choose 2 ∧
      ∀ c, factors h t r s c D A ∅ = c ^ (m + oddVertices D h t r s) := by
  unfold factors character pairingFactor lineFactor defectFactor oddVertices
  by_cases hp : Even (h+t)
  · rw [(ordinary_signs D (.inr hp)).1, (ordinary_signs D (.inr hp)).2]
    simp [hd, hp]
  · have ho : Odd ((h+r+(t+s)-1)*(h+t)) :=
      (Nat.Even.sub_odd hc hd odd_one).mul (Nat.not_even_iff_odd.mp hp)
    rw [volumeSign, faceSign, pow_mul _ _ (D.card.choose 2), pow_mul _ _ ((D.card + 1).choose 2),
      ho.neg_one_pow]
    simp [hd, hp, pow_add]

/-- For a bulk of odd dimension the auxiliary signs and the weights of the rescaled theories are
one. -/
theorem auxiliary_odd (hd : ¬Even (h+r+(t+s))) : volumeSign D h t r s = 1 ∧ faceSign D h t r s = 1 ∧
    ∀ c, factors h t r s c D A ∅ = 1 := by
  have he : Even (h+r+(t+s)-1) := by
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hd
    exact ⟨k, by omega⟩
  refine ⟨(ordinary_signs D (.inl he)).1, (ordinary_signs D (.inl he)).2, fun c => ?_⟩
  simp [factors, character, pairingFactor, lineFactor, defectFactor, hd]

variable (hc : 0 < h+r+(t+s))
include hc

/-- **The sign of Wick's theorem is a combination of two characters** times the auxiliary sign. -/
theorem wickOrientation_eq : wickOrientation h t r s D A ∅ =
    ((1 - I) / 2 * factors h t r s I D A ∅ + (1 + I) / 2 * factors h t r s (-I) D A ∅) *
      volumeSign D h t r s := by
  rw [(signs_empty h t r s D A).1]
  split_ifs with hd
  · obtain ⟨h1, -, h2⟩ := auxiliary_even h t r s D A hd hc
    rw [h1, h2, h2, Intrinsic.choose_characters, choose_pairs, add_right_comm, pow_add _ (_ + _),
      mul_assoc, negOne_sq, mul_one]
  · obtain ⟨h1, -, h2⟩ := auxiliary_odd h t r s D A hd
    rw [h1, h2, h2]
    ring

/-- **The sign of the anomaly is a combination of two characters** times the auxiliary sign. -/
theorem masterOrientation_eq : masterOrientation h t r s D A ∅ =
    (masterCoeff (h+r) (t+s) I * factors h t r s I D A ∅ +
      masterCoeff (h+r) (t+s) (-I) * factors h t r s (-I) D A ∅) * faceSign D h t r s := by
  rw [(signs_empty h t r s D A).2]
  unfold masterCoeff
  split_ifs with hd
  · obtain ⟨-, h1, h2⟩ := auxiliary_even h t r s D A hd hc
    have h3 := Intrinsic.choose_succ_characters (m + oddVertices D h t r s)
    have h4 (e : ℕ) : (m + e + 1).choose 2 = (m+1).choose 2 + m * e + (e+1).choose 2 := by
      rw [add_right_comm, choose_pairs, choose_pairs e 1, show Nat.choose 1 2 = 0 from rfl]
      ring
    rw [h4, pow_add _ (_ + _)] at h3
    rw [h1, h2, h2]
    linear_combination (-1 : ℂ) ^ (oddVertices D h t r s + 1).choose 2 * h3 +
      (-1 : ℂ) ^ ((m+1).choose 2 + m * oddVertices D h t r s) *
        negOne_sq ((oddVertices D h t r s + 1).choose 2)
  · obtain ⟨-, h1, h2⟩ := auxiliary_odd h t r s D A hd
    rw [h1, h2, h2]
    ring

omit hc in
/-- The numbers of vertices and edges of a tight graph. -/
theorem tight_count (d : Diagram h t r s) (ht : d.Tight) :
    ((h+r+(t+s) : ℕ) : ℤ) * d.Dᶜ.card + ((h+t : ℕ) : ℤ) * d.D.card =
      (((h+r+(t+s) : ℕ) : ℤ) - 1) * ((d.m + 1 : ℕ) : ℤ) + ((h+t : ℕ) : ℤ) + 1 := by
  have h0 := ht.1
  rw [Graph.Defect.tau_full d.marked] at h0
  have hn : (d.D.card : ℤ) + d.Dᶜ.card = d.n := by
    exact_mod_cast (Finset.card_add_card_compl d.D).trans (Fintype.card_fin _)
  push_cast
  linear_combination h0 + (h + t : ℤ) * hn

/-- On a tight graph the weight of the rescaled theory and the auxiliary sign give the sign of
Wick's theorem, up to a factor which does not depend on the graph. -/
theorem factors_tight {c : ℂ} (h2 : c = I ∨ c = -I) (d : Diagram h t r s) (ht : d.Tight) :
    factors h t r s c d.D d.G ∅ * faceSign d.D h t r s =
      ((-1) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c)) *
        ((-1) ^ (h+t) * masterOrientation h t r s d.D d.G ∅) := by
  have hn := tight_count h t r s d ht
  have hs : (-1 : ℂ) ^ (r+s) * (-1) ^ (h+t) = (-1) ^ (h+r+(t+s)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [masterOrientation_eq h t r s d.D d.G hc]
  generalize faceSign d.D h t r s = z
  unfold pairingFactor lineFactor defectFactor masterCoeff
  by_cases hd : Even (h+r+(t+s))
  · obtain ⟨-, -, h1⟩ := auxiliary_even h t r s d.D d.G hd hc
    rw [hd.neg_one_pow] at hs
    rw [h1, h1, h1]
    unfold oddVertices
    by_cases hp : Even (h+t)
    · -- the number of edges is odd
      have ho : Odd (d.m + 1 + 0) := (Intrinsic.count_parity (b := d.Dᶜ.card) (a := d.D.card) hp
        (by push_cast at hn ⊢; linear_combination hn)).1 hd
      simp only [hd, hp, ite_true, not_true, and_false, ite_false, mul_one, add_zero]
      rw [add_zero] at ho
      linear_combination z * Intrinsic.odd_character h2 ho -
        (c * (-((1 + I) / 2) * I ^ (d.m+1) + -((1 - I) / 2) * (-I) ^ (d.m+1)) * z) * hs
    · -- the number of edges and defect vertices is even
      obtain ⟨j, hj⟩ : Even (d.m + 1 + d.D.card) := by
        obtain ⟨i, hi⟩ := hd
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hp
        rw [hi, hq] at hn
        refine (Int.even_coe_nat _).mp
          ⟨i * ((d.m + 1 : ℕ) : ℤ) + q + 1 - i * d.Dᶜ.card - q * d.D.card, ?_⟩
        push_cast at hn ⊢
        linear_combination hn
      have h3 := Intrinsic.square_root h2
      simp only [hd, hp, ite_true, not_false_eq_true, and_self, ite_false, add_zero, hj, ← two_mul,
        pow_mul, h3, Complex.I_sq, neg_sq]
      linear_combination (c * c * (-1) ^ j * z) * hs + (-1) ^ j * z * h3
  · obtain ⟨-, -, h1⟩ := auxiliary_odd h t r s d.D d.G hd
    rw [(Nat.not_even_iff_odd.mp hd).neg_one_pow] at hs
    simp only [h1, hd, false_and, ite_false, mul_one]
    linear_combination z * hs

end Factors

section Rescaled

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hc : 0 < r+s) (φ : TestField G.odd (h+r) (t+s) σ J) (b : ℕ)

/-- The auxiliary sum of the rescaled theory, with a weight for each set of defect vertices. -/
def sumAt (f : Weight) (c : ℂ) : Mixed h t r s σ R :=
  weighted (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
    (presentLine Y _ (lineFactor h t r s c)) f b

/-- The auxiliary sum of the rescaled theory is the sum of the raw terms with the weights `factors`
and `f`. -/
theorem sumAt_eq (f : Weight) (c : ℂ) : sumAt B Y φ b f c =
    orient (fun D _ _ => f D) (orient (factors h t r s c) (expansion φ B Y b)) :=
  (weighted_eq (G := G.scale (pairingFactor h t r s c)) _ _ φ b _).trans
    (congrArg _ (expansion_scale B Y _ _ φ b))

include hc in
/-- The mixed sum with the signs of Wick's theorem. -/
theorem wick_expansion : orient (wickOrientation h t r s) (expansion φ B Y b) =
    ((1 - I) / 2) • sumAt B Y φ b (fun D => volumeSign D h t r s) I +
      ((1 + I) / 2) • sumAt B Y φ b (fun D => volumeSign D h t r s) (-I) := by
  rw [sumAt_eq, sumAt_eq, orient_combine]
  exact orient_congr (fun d => wickOrientation_eq h t r s d.D d.G (by omega)) _

include hc in
/-- The mixed sum for the anomaly, with the signs of Wick's theorem. -/
theorem master_expansion : orient (masterOrientation h t r s) (expansion φ B Y b) =
    masterCoeff (h+r) (t+s) I • sumAt B Y φ b (fun D => faceSign D h t r s) I +
      masterCoeff (h+r) (t+s) (-I) • sumAt B Y φ b (fun D => faceSign D h t r s) (-I) := by
  rw [sumAt_eq, sumAt_eq, orient_combine]
  exact orient_congr (fun d => masterOrientation_eq h t r s d.D d.G (by omega)) _

/-- The sum over the graphs with at least one defect vertex, each with the value of the orientation
for the empty set of defect edges. Only the tight graphs contribute (`etaTerm_tight`). -/
def etaOf (χ : Orientation) (codim : 0 < r+s) : Local G.odd h r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index,
      if hd : (marked e).Nonempty then
        ∑ p, χ (marked e) (graph p) ∅ • etaTerm (marked e) hd codim G P.hbar
          (Sum.elim B.word (liftWord ∘ Y.word) ∘ e) (Sum.elim B.parity Y.parity ∘ e)
          (Sum.elim B.coeff Y.coeff ∘ e) p
      else 0

/-- The integral of `etaOf` over the defect is the sum of the collisions of all vertices. -/
theorem collision_etaOf (χ : Orientation) : (orient χ (expansion φ B Y P.bound)).collision =
    (integral G.odd h t r s φ).rTensor R (etaOf B Y χ hc) := by
  simp only [expansion, order, etaOf, Series.collision, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  unfold tuple
  split
  · simp only [map_sum, term_orient, map_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (_ • ·) (etaTerm_eq _ _ hc G φ _ _ _ _ p)
  · simp only [map_zero]

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- The auxiliary vector field of the rescaled theory is a multiple of `etaOf` for the signs of
Wick's theorem. -/
theorem eta_rescaled {c : ℂ} (h2 : c = I ∨ c = -I) :
    eta (presentBulk B (pairingFactor h t r s c))
        (presentLine Y (pairingFactor h t r s c) (lineFactor h t r s c)) hc =
      ((-1) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c) * (-1) ^ (h+t)) •
        etaOf B Y (masterOrientation h t r s) hc := by
  refine sub_eq_zero.mp ((integral_eq_zero_iff G.odd t s _).mp fun φ => ?_)
  rw [map_sub, map_smul, ← collision_etaOf]
  refine sub_eq_zero.mpr (Eq.trans (collision_eta (G := G.scale (pairingFactor h t r s c)) φ
    (presentBulk B _) (presentLine Y _ (lineFactor h t r s c)) hc).symm ?_)
  refine (congrArg Series.collision (sumAt_eq B Y φ P.bound _ c)).trans ?_
  generalize expansion φ B Y P.bound = x
  unfold Series.collision
  rw [eval_orient, eval_orient, eval_orient]
  have he (f : Diagram h t r s → ℂ) : Series.eval f x = ∑ d ∈ x.support, f d • x d := rfl
  rw [he, he, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_smul]
  refine congrArg (· • x d) ?_
  by_cases ht : d.Tight
  · linear_combination d.collision * factors_tight h t r s (by omega) h2 d ht
  · rw [d.collision_zero hc ht]
    ring

end Rescaled

section Field

variable {ι R : Type} [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B B' : Presentation G P (h+r+(t+s)) g) (Y Y' : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

/-- A sign is not zero. -/
theorem sign_ne_zero (k : ℕ) : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)

/-- The factors of the rescaled theory are not zero. -/
theorem factor_ne_zero {c : ℂ} (h0 : c ≠ 0) :
    pairingFactor h t r s c * lineFactor h t r s c ≠ 0 := by
  refine mul_ne_zero (Intrinsic.defectFactor_ne_zero _ _ h0) ?_
  unfold lineFactor
  split_ifs
  · exact h0
  · exact one_ne_zero

/-- The sum `etaOf` has the parity of `h+t+1`, and its coefficients are in the square of the ideal
of the parameters. -/
theorem etaOf_quadratic : etaOf B Y (masterOrientation h t r s) hc ∈
    couplings P.parity (labels G.odd h t r).odd h (P.ideal ^ 2) (h+t+1) := by
  let a : ℂ := (-1) ^ (r+s) * (pairingFactor h t r s I * lineFactor h t r s I) * (-1) ^ (h+t)
  have h0 : a ≠ 0 := mul_ne_zero (mul_ne_zero (sign_ne_zero _) (factor_ne_zero Complex.I_ne_zero))
    (sign_ne_zero _)
  refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ a⁻¹ (eta_quadratic
    (presentBulk B (pairingFactor h t r s I))
    (presentLine Y (pairingFactor h t r s I) (lineFactor h t r s I)) hc))
  exact ((congrArg (a⁻¹ • ·) (eta_rescaled B Y hc (Or.inl rfl))).trans
    (inv_smul_smul₀ h0 _)).symm

/-- The vector field on the coupling of the defect, for the signs of Wick's theorem: `(-1)^p` times
the sum over the tight graphs with at least one defect vertex, with the sign `mixedMaster`. -/
def defectEtaOf (codim : 0 < r+s) : (labels G.odd h t r).SpaceAt P (h+t+1) :=
  (-1 : ℂ) ^ (h+t) • ⟨etaOf B Y (masterOrientation h t r s) codim,
    couplings_mono _ _ _ _ (Ideal.pow_le_self two_ne_zero) (etaOf_quadratic B Y codim)⟩

/-- The coefficients of the vector field on the coupling of the defect are in the square of the
ideal of the parameters. -/
theorem defectEtaOf_quadratic : (defectEtaOf B Y hc).val ∈
    couplings P.parity (labels G.odd h t r).odd h (P.ideal ^ 2) (h+t+1) :=
  Submodule.smul_mem _ _ (etaOf_quadratic B Y hc)

/-- The auxiliary vector field of the rescaled theory on the coupling of the defect is a multiple of
`defectEtaOf B Y`. -/
theorem eta_scaled {c : ℂ} (h2 : c = I ∨ c = -I) :
    eta (presentBulk B (pairingFactor h t r s c))
        (presentLine Y (pairingFactor h t r s c) (lineFactor h t r s c)) hc =
      ((-1) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c)) •
        (defectEtaOf B Y hc).val :=
  (eta_rescaled B Y hc h2).trans (mul_smul _ _ _)

/-- The vector field of the rescaled theory on the bulk coupling is `pairingFactor` times the one of
the given theory. -/
theorem bulkEta_scaled {c : ℂ} (h2 : c = I ∨ c = -I) (hd : 0 < h+r+(t+s)) :
    ((G.scale (pairingFactor h t r s c)).eta hd (G.scale_compatible _ hG) P g).val =
      pairingFactor h t r s c • (Intrinsic.bulkEta hG hd g).val := by
  rw [G.eta_scale (pairingFactor h t r s c) hd hG P g,
    Intrinsic.defectFactor_pow _ _ (Intrinsic.square_root h2)]
  rfl

include hG in
/-- The vector field on the coupling of the defect does not depend on the presentations. -/
theorem defectEtaOf_independent : defectEtaOf B Y hc = defectEtaOf B' Y' hc := by
  have h1 := eta_congr (presentBulk B (pairingFactor h t r s I))
    (presentLine Y (pairingFactor h t r s I) (lineFactor h t r s I)) (G.scale_compatible _ hG) hc
    (presentBulk B' _) (presentLine Y' _ _)
  rw [eta_scaled B Y hc (Or.inl rfl), eta_scaled B' Y' hc (Or.inl rfl)] at h1
  exact Subtype.ext (smul_right_injective _ (mul_ne_zero (sign_ne_zero _)
    (factor_ne_zero Complex.I_ne_zero)) h1)

/-- **The vector field on the coupling of the defect.** -/
def defectEta (codim : 0 < r+s) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r) :
    (labels G.odd h t r).SpaceAt P (h+t+1) :=
  defectEtaOf (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (labels G.odd h t r) P _ δ)) codim

include hG in
/-- The vector field on the coupling of the defect can be computed from any presentations of the two
couplings. -/
theorem defectEta_eq : defectEta hc g δ = defectEtaOf B Y hc :=
  defectEtaOf_independent _ _ _ _ hG hc

end Field

end HTProof.Pairing.Defect.Oriented
end
