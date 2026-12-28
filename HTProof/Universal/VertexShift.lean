module

public import HTProof.Universal.AmplitudeSum
public import HTProof.Universal.GraphCollisionDensity
public import HTProof.Universal.PositionChain

/-!
# Total derivatives at a vertex with test data

Layer U, U4 and D3. Integrate by parts with all positions free, using
the isolated vertex of the lift as anchor. Each extra shift supplies
one minus sign. No sum over the vertices is needed.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory BoxTrace

variable {n m H T k : ℕ}

theorem partialJet_id_nil (a : TestForm n H T) : partialJet id [] a = a := by
  have h : partialPull (H := H) (T := T) (id : Fin n → Fin n) = AlgHom.id ℂ _ := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
    change partialPull id (Grassmann.θ j) = Grassmann.θ j
    rw [partialPull_θ]
    rfl
  funext x
  rw [partialJet_nil,h]
  rfl

theorem coeff_vertexJet {a : TestForm n H T} (ha : IsTestData a)
    (v : Fin n) (j : Fin H) (I) :
    Form.coeff I (partialJet id [(v,j)] a) = wirt v j (Form.coeff I a) := by
  have h := partialJet_wirt ha id [] v j I
  simp [partialJet_id_nil,Finset.sum_filter] at h
  exact h.symm

namespace Graph

theorem integral_vertex (G : Graph (n+1) m) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {f : (Fin n → Space H T) → ℂ} (hf : G.Tame t f)
    (D : Finset (Slot m H T)) (q : Fin k → Fin m × Fin H) (v : Fin n) (j : Fin H) :
    (∫ x, wirt v j f x * (G.ysProd (yLabels D k) (Sum.elim id q) (realPart D) (x,t) *
      G.anchoredWeight 0 0 (x,t))) =
    ∑ e, (G.incidence e v : ℂ) * ∫ x, f x *
      (G.ysProd (yLabels D (k+1)) (Sum.elim id (Fin.cons (e,j) q)) (realPart D) (x,t) *
        G.anchoredWeight 0 0 (x,t)) := by
  have h := G.isWeight_ysProd (T := T) ht j (yLabels D k) (Sum.elim id q) (realPart D)
  rw [← h.integral_shiftFun hf v]
  have he (e : Fin m) (x : Fin n → Space H T) :
      G.ysProd (yLabels D (k+1)) (Sum.elim id (Fin.cons (e,j) q)) (realPart D) (x,t) *
        G.anchoredWeight 0 0 (x,t) =
      yCoord j (G.anchoredEdgeMap e (x,t)) * (G.ysProd (yLabels D k)
        (Sum.elim id q) (realPart D) (x,t) * G.anchoredWeight 0 0 (x,t)) := by
    simp only [ysProd,yLabels,Finset.prod_disjSum,Sum.elim_inr,Sum.elim_inl,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ]
    ring
  have hi (e : Fin m) (_ : e ∈ Finset.univ) :=
    (h.integrable_mul_yCoord hf e).const_mul (G.incidence e v : ℂ)
  simp only [he, ← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [shiftFun, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

variable (G : Graph n m) {a : TestForm n H T}

theorem coeff_wD_vertex (hg : G.Connected) (ha : IsTestData a) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (K : Finset (Fin m)) (v : Fin n) (j : Fin H) :
    Grassmann.coeff K (G.wD (partialJet id [(v,j)] a) q t) =
      ∑ e, -(G.lift.incidence e v : ℂ) * Grassmann.coeff K (G.wD a (Fin.cons (e,j) q) t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos v).ne'
  obtain ⟨v₀,hv₀⟩ := ha.exists_enveloped
  obtain ⟨u,hu⟩ := (ha.partialJet id [(v,j)]).exists_enveloped
  simp only [G.wD_eq_wA]
  rw [G.lift.coeff_wA_eq_sum K q ht (fun I => G.lift_tame hg ht (hu I))]
  simp only [G.lift.coeff_wA_eq_sum K _ ht (fun I => G.lift_tame hg ht (hv₀ I)),
    coeff_vertexJet ha,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [G.lift.integral_vertex ht (G.lift_tame hg ht (hv₀ I)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [pow_succ]; ring

theorem WL_vertex (hg : G.Connected) (hm : 0 < m) (hd : 0 < H+T)
    (ha : IsTestData a) (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L)
    (v : Fin n) (j : Fin H) :
    G.WL (partialJet id [(v,j)] a) q L =
      ∑ e, -(G.lift.incidence e v : ℂ) * G.WL a (Fin.cons (e,j) q) L := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change (∫ t in cube (Fin (m+1)) L,
    Grassmann.coeff Finset.univ (G.wD (partialJet id [(v,j)] a) q t)) =
    ∑ e, -(G.lift.incidence e v : ℂ) * ∫ t in cube (Fin (m+1)) L,
      Grassmann.coeff Finset.univ (G.wD a (Fin.cons (e,j) q) t)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun e _ =>
    (G.integrableOn_wD hg hd ha (Fin.cons (e,j) q) hL).const_mul (-(G.lift.incidence e v : ℂ))]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun t ht => ?_
  exact G.coeff_wD_vertex hg ha q (fun e => (ht e (Set.mem_univ _)).1) _ v j

end Graph
end HTProof
end
