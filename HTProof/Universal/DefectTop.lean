module

public import HTProof.Universal.DefectLine

/-!
# The form of a graph with `τ = 0` and a vertex on the defect, as a functional of the test form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `G` be a graph without
defect edges, with `τ(G) = 0` and with a vertex `v` on the defect. For an edge `e`, consider the
coefficient of the integrand on the faces `t_e = const` as a linear functional of the test form
(`traceForm`).

* `trace_scalar`: this functional depends only on one coefficient of the test form (`scalarTrace`).
  It is the top coefficient after all vertices have been put at the same point of the defect. For
  the volume form of the defect in the position of `v` it is one (`rootVolume`, `scalarTrace_root`).
* `normalized_root`: hence the products of `dt_e` and all propagators (`pulse`) are multiples of one
  fixed form, for all edges `e`, positions, positive times and derivatives in the shifts. The
  factors contain the value of `traceForm` on `rootVolume`.

The defect can have dimension zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {v : Fin n}

/-- The differentials of the position of the vertex `v` along the defect. -/
def tip (v : Fin n) (h t r s : ℕ) (i : Fin h ⊕ₗ Fin t) : PosDir n (h+r) (t+s) :=
  toLex (v,tangent h t r s (ofLex i))

/-- Different directions along the defect give different differentials. -/
theorem tip_inj : Function.Injective (tip v h t r s) := by
  intro i j he
  exact ofLex.injective ((tangent h t r s).injective (congrArg (fun a => (ofLex a).2) he))

/-- The restriction of a form in the positions of all vertices to the diagonal in the defect, on
which all vertices are at the same point of the defect. -/
def tangentPull (n h t r s : ℕ) :
    Grassmann (PosDir n (h+r) (t+s)) →ₐ[ℂ] Grassmann (Fin h ⊕ₗ Fin t) :=
  (relabel (tip (0 : Fin 1) h t r s)).comp (partialPull (fun _ => (0 : Fin 1)))

/-- A form on the defect, as a form in the position of the vertex `v`. -/
def pushTip (v : Fin n) (h t r s : ℕ) :
    Grassmann (Fin h ⊕ₗ Fin t) →ₐ[ℂ] Grassmann (PosDir n (h+r) (t+s)) :=
  Grassmann.ext (tip v h t r s)

/-- The volume form of the defect in the position of the vertex `v`. -/
def rootVolume (v : Fin n) (h t r s : ℕ) := pushTip v h t r s (monomial Finset.univ)

/-- The top coefficient of the restriction of a form to the diagonal in the defect. -/
def scalarTrace (n h t r s : ℕ) :
    Grassmann (PosDir n (h+r) (t+s)) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ (tangentPull n h t r s).toLinearMap

/-- The restriction to the diagonal maps a differential along the defect, of any vertex, to that of
the common point. -/
theorem tangentPull_tip (i : Fin h ⊕ₗ Fin t) :
    tangentPull n h t r s (θ (tip v h t r s i)) = θ i := by
  rw [tangentPull,AlgHom.comp_apply,partialPull_θ,θ,relabel_ι,θ]
  congr 1
  funext j
  change (Pi.single (tip (0 : Fin 1) h t r s i) (1 : ℂ) : PosDir 1 (h+r) (t+s) → ℂ) (tip 0 h t r s j) = _
  by_cases hj : j = i
  · simp [hj]
  rw [Pi.single_eq_of_ne (tip_inj.ne hj)]
  symm
  exact Pi.single_eq_of_ne hj _

/-- The restriction to the diagonal in the defect maps the normal differentials to zero. -/
theorem tangentPull_normal (i : Fin r ⊕ Fin s) :
    tangentPull n h t r s (θ (toLex (v,normal h t r s i))) = 0 := by
  rw [tangentPull,AlgHom.comp_apply,partialPull_θ,θ,relabel_ι]
  convert map_zero (ExteriorAlgebra.ι ℂ (M := (Fin h ⊕ₗ Fin t) → ℂ)) using 2
  funext j
  apply Pi.single_eq_of_ne
  exact fun he => complementary (ofLex j) i (congrArg (fun a => (ofLex a).2) he)

/-- A form in the position of one vertex along the defect is recovered by the restriction to the
diagonal. -/
theorem tangentPull_push (z : Grassmann (Fin h ⊕ₗ Fin t)) :
    tangentPull n h t r s (pushTip v h t r s z) = z := by
  have he : (tangentPull n h t r s).comp (pushTip v h t r s) = AlgHom.id ℂ _ := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change tangentPull n h t r s (pushTip v h t r s (θ j)) = θ j
    rw [pushTip,ext_θ tip_inj,tangentPull_tip]
  exact DFunLike.congr_fun he z

/-- The functional `scalarTrace` has the value one on the volume form of the defect in the position
of the vertex `v`. -/
theorem scalarTrace_root (v : Fin n) : scalarTrace n h t r s (rootVolume v h t r s) = 1 := by
  rw [scalarTrace,LinearMap.comp_apply,AlgHom.toLinearMap_apply,rootVolume,tangentPull_push]
  simp [coeff]

/-- Let `v` be on the defect. The restriction of a form `a` to the diagonal in the defect, written
in the position of `v`, and the form which results from `a` if all vertices are identified with `v`
have the same restriction to the configurations with the vertices `D` on the defect. -/
theorem pull_tip (hv : v ∈ D) (a : Grassmann (PosDir n (h+r) (t+s))) :
    pullForm D m h t r s (pushTip v h t r s (tangentPull n h t r s a)) =
    pullForm D m h t r s (partialPull (fun _ => v) a) := by
  let P := pullForm D m h t r s
  have he : P.comp ((pushTip v h t r s).comp (tangentPull n h t r s)) =
      P.comp (partialPull (fun _ => v)) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change P (pushTip v h t r s (tangentPull n h t r s (θ j))) = P (partialPull (fun _ => v) (θ j))
    revert j
    refine Lex.rec ?_
    rintro ⟨w,i⟩
    rcases split_dir i with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · change P (pushTip v h t r s (tangentPull n h t r s (θ (tip w h t r s (toLex b))))) = _
      rw [tangentPull_tip,pushTip,ext_θ tip_inj,partialPull_θ]
      rfl
    · rw [tangentPull_normal,map_zero,map_zero,partialPull_θ]
      simp only [P,pullForm,AlgHom.comp_apply,posEmbed_θ]
      rw [θ,ExteriorAlgebra.map_apply_ι]
      exact ((congrArg (ExteriorAlgebra.ι ℂ) (proj_normal
        (m := m) (h := h) (t := t) D hv b)).trans (map_zero _)).symm
  exact DFunLike.congr_fun he a

/-- A lower bound for the number of the differentials on the configurations with the vertices `D` on
the defect: the tangential ones of all vertices, those of the times, and the normal ones of the
vertices in the bulk. -/
theorem dir_lower (D : Finset (Fin n)) :
    n*(h+t) + m + Dᶜ.card*(r+s) ≤ Fintype.card (Dir D m h t r s) := by
  let f : GraphDir n m h t ⊕ PosDir Dᶜ.card r s → Dir D m h t r s :=
    Sum.elim (leftDir D m h t r s) (fun z => rightDir D m h t r s (Sum.inlₗ z))
  have hf : Function.Injective f := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (left_inj D he)
    · exact (right_pos D (ofLex b).1 (ofLex b).2 a he.symm).elim
    · exact (right_pos D (ofLex a).1 (ofLex a).2 b he).elim
    · exact congrArg Sum.inr (Sum.inl.inj (toLex.injective (right_inj D he)))
  simpa only [GraphDir,PosDir,Fintype.card_lex,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- If `τ(G) = 0` and there is a vertex on the defect, the number of the differentials on the
configurations with the vertices `D` on the defect is at least that of the one-forms of the
propagators plus `1 + h + t`. -/
theorem dir_tight (hd : D.Nonempty) (ht : tau D G Finset.univ h t r s = 0) :
    ((h+r)+(t+s))*m + 1 + (h+t) ≤ Fintype.card (Dir D m h t r s) := by
  refine le_trans ?_ (dir_lower D)
  have h₁ := Finset.card_pos.mpr hd
  have h₂ : D.card + Dᶜ.card = n := by simp
  simp [tau,Graph.tau,loss,edgeList] at ht
  zify [h₁] at h₂ ht ⊢
  nlinarith

/-- Let `f` be an injective family of differentials with the index set `A`. If the number of the
differentials on the configurations with the vertices `D` on the defect is at least that of the
one-forms of the propagators plus `1 + |A|`, the functional `traceForm` vanishes on every monomial
in the family which does not contain all of its members. -/
theorem trace_short_of_card {A : Type} [LinearOrder A] [Fintype A]
    {f : A → PosDir n (h+r) (t+s)} (hf : Function.Injective f)
    (hc : ((h+r)+(t+s))*m + 1 + Fintype.card A ≤ Fintype.card (Dir D m h t r s))
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (I : Finset A) (hi : I ≠ Finset.univ) :
    traceForm D G e p (Grassmann.ext f (monomial I)) = 0 := by
  let W := fun j => proj D m h t r s
    (Pi.single (Sum.inlₗ (f j)) 1)
  have hw : pullForm D m h t r s (Grassmann.ext f (monomial I)) =
      ((I.sort.map W).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [monomial_sorted,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
    simp only [Function.comp_def,ext_θ hf,pullForm,AlgHom.comp_apply,posEmbed_θ]
    simp only [θ,ExteriorAlgebra.map_apply_ι,W]
  let V := fun i => vecsAlong (frame D m h t r s) (G.edgeMap i) p
  have hi' : I.card < Fintype.card A := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hi)
  have hs := coeff_univ_prod_ι_eq_zero (proj D m h t r s (timeVec e) ::
      (I.sort.map W ++ (List.finRange m).flatMap V)) (by
    refine lt_of_lt_of_le ?_ (hc)
    simp [V,List.length_flatMap,vecsAlong_length,mul_comm]
    omega)
  rw [List.map_cons,List.prod_cons,List.map_append,List.prod_append] at hs
  unfold V at hs
  simp only [traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,hw]
  rw [product,List.ofFn_eq_map,prod_propagatorAlong_apply _ (fun i => G.edgeMap i)
    (0 : Fin m → Fin (h+r) → ℂ) _ (fun i _ => hp i),mul_smul_comm,mul_smul_comm,map_smul,
    hs,smul_zero]

/-- If `τ(G) = 0` and there is a vertex on the defect, the functional `traceForm` vanishes on the
monomials in the tangential differentials of one vertex `v` which do not contain all of them. The
vertex `v` can be any vertex of the graph. -/
theorem trace_short (hd : D.Nonempty) (ht : tau D G Finset.univ h t r s = 0)
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (v : Fin n) (I : Finset (Fin h ⊕ₗ Fin t)) (hi : I ≠ Finset.univ) :
    traceForm D G e p (pushTip v h t r s (monomial I)) = 0 := by
  apply trace_short_of_card tip_inj _ e hp I hi
  simpa only [Fintype.card_lex,Fintype.card_sum,Fintype.card_fin] using dir_tight hd ht

/-- **Only the tangential volume in the test form contributes.** If `τ(G) = 0` and `v` is on the
defect, the value of `traceForm` on a form `a` is the coefficient `scalarTrace` of `a` times the
value on the volume form of the defect in the position of `v`. -/
theorem trace_scalar (hv : v ∈ D) (ht : tau D G Finset.univ h t r s = 0)
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    traceForm D G e p a =
      scalarTrace n h t r s a * traceForm D G e p (rootVolume v h t r s) := by
  have he : e ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  have hx : traceForm D G e p a =
      traceForm D G e p (pushTip v h t r s (tangentPull n h t r s a)) := by
    rw [trace_partial hp ht he (fun _ => v) (fun _ => .inr ⟨Finset.mem_univ _,Finset.mem_univ _⟩) a]
    simp only [traceForm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,pull_tip hv]
  let z := tangentPull n h t r s a
  have hz : z = ∑ I, coeff I z • monomial I := (monomial.sum_repr _).symm
  rw [hx]
  change traceForm D G e p (pushTip v h t r s z) = _
  conv_lhs => rw [hz]
  rw [map_sum,map_sum,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [map_smul,map_smul,smul_eq_mul]
    rfl
  · intro I _ hi
    rw [map_smul,map_smul,trace_short ⟨v,hv⟩ ht e hp v I hi,smul_zero]

/-- If `τ(G) = 0` and `v` is on the defect, there is a form `y` such that `pulse` is a multiple of
`y` for all edges `e`, all derivatives `u` and all points `p` with positive times. The factor is the
value of `traceForm` on the volume form of the defect in the position of `v`, times the factor of
the derivatives in the shifts. -/
theorem normalized_root (hv : v ∈ D) (ht : tau D G Finset.univ h t r s = 0) :
    ∃ y : Grassmann (Dir D m h t r s), ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
      (e : Fin m) (p : X n m h t r s), (∀ i, 0 < p.2 i) →
      pulse D G u e p = (G.lift.zFactor u p *
        traceForm D G e p (rootVolume v h t r s)) • y := by
  obtain ⟨a,y,hy⟩ := normalize_pulse D G ht
  refine ⟨scalarTrace n h t r s a • y,?_⟩
  intro k u e p hp
  rw [hy u e p hp,trace_scalar hv ht e hp a,smul_smul,mul_comm (scalarTrace _ _ _ _ _ a),
    mul_assoc]

end HTProof.Graph.Defect
end
