module

public import HTProof.Universal.DefectSplit
public import HTProof.Universal.DefectIntegral

/-!
# The two graphs before position integration

Section 7, U0 and U4. In the tangent directions all vertices move.
In the normal directions all vertices in D give a single fixed root.
Both substitutions on differential forms send each dt to the same dt.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical

variable {n p m h t r s H T : ℕ} (D : Finset (Fin n))

def tangentPoint (q : X n m h t r s) : GraphSpace n m h t :=
  (fun v => ((q.1 v).1 ∘ Fin.castAdd r, (q.1 v).2 ∘ Fin.castAdd s), q.2)

def normalPos (q : X n m h t r s) (v : Fin n) : Space r s :=
  ((q.1 v).1 ∘ Fin.natAdd h, (q.1 v).2 ∘ Fin.natAdd t)

def normalPoint (q : X n m h t r s) : GraphSpace Dᶜ.card m r s :=
  (fun i => normalPos q (outerVertex D i), q.2)

theorem normal_eq {q : X n m h t r s} (hq : On D q) (v : Fin n) :
    (anchor _ m r s (normalPoint D q)).1 (collapse D v) = normalPos q v := by
  change anchorPos _ r s (normalPoint D q).1 (collapse D v) = _
  by_cases hv : v ∈ D
  · rw [pinned_zero D _ hv]
    exact Prod.ext (funext (hq v hv).1).symm (funext (hq v hv).2).symm
  · simp [collapse,hv,anchorPos_castSucc,normalPoint]

/-- Send generators to their ambient positions and restrict to the allowed frame. -/
def embed (m h t r s : ℕ) (v : Fin p → Fin n) (i : Fin H → Fin (h+r))
    (j : Fin T → Fin (t+s)) : (GraphDir p m H T → ℂ) →ₗ[ℂ] (Dir D m h t r s → ℂ) :=
  ∑ k : GraphDir p m H T, (LinearMap.proj k : (GraphDir p m H T → ℂ) →ₗ[ℂ] ℂ).smulRight
    (proj D m h t r s (match ofLex k with
    | .inl a => posVec (v (ofLex a).1) (Sum.map i j (ofLex (ofLex a).2))
    | .inr e => timeVec e))

theorem embed_time (v : Fin p → Fin n) (i : Fin H → Fin (h+r))
    (j : Fin T → Fin (t+s)) (e : Fin m) :
    embed D m h t r s v i j (timeVec e) = proj D m h t r s (timeVec e) := by
  rw [embed,LinearMap.sum_apply,Finset.sum_eq_single (GraphDir.time e)]
  · simp [timeVec,GraphDir.time]
  · intro u _ hu
    simp [timeVec,Pi.single_eq_of_ne hu]
  · simp

theorem embed_pos (v : Fin p → Fin n) (i : Fin H → Fin (h+r))
    (j : Fin T → Fin (t+s)) (a : Fin p) (u : Fin H ⊕ₗ Fin T) :
    embed D m h t r s v i j (posVec a u) =
      proj D m h t r s (posVec (v a) (Sum.map i j (ofLex u))) := by
  rw [embed,LinearMap.sum_apply,Finset.sum_eq_single (GraphDir.pos a u)]
  · simp [posVec,GraphDir.pos]
  · intro k _ hk
    simp [posVec,Pi.single_eq_of_ne hk]
  · simp

def tangentForms (m h t r s : ℕ) :=
  embed D m h t r s id (Fin.castAdd r) (Fin.castAdd s)

def normalForms (m h t r s : ℕ) :=
  embed D m h t r s (fun a => (outerVertex D a).val) (Fin.natAdd h) (Fin.natAdd t)

private theorem cast_time (e : Fin m) :
    LinearMap.funLeft ℂ ℂ castDir (timeVec e : GraphDir (p+1) m H T → ℂ) =
      (timeVec e : GraphDir p m H T → ℂ) := by
  funext j
  revert j
  refine Lex.rec ?_
  intro j
  cases j <;> simp [timeVec,castDir,GraphDir.time,GraphDir.pos,Pi.single_apply]

private theorem cast_pos (v : Fin (p+1)) (a : Fin H ⊕ₗ Fin T) :
    LinearMap.funLeft ℂ ℂ castDir (posVec v a : GraphDir (p+1) m H T → ℂ) =
      Fin.lastCases (motive := fun _ : Fin (p+1) => GraphDir p m H T → ℂ)
        0 (fun i => posVec i a) v := by
  induction v using Fin.lastCases <;> funext j <;> revert j <;> refine Lex.rec ?_ <;>
    rintro (b|e) <;> simp [posVec,castDir,GraphDir.time,GraphDir.pos,Pi.single_apply]
  revert b
  refine Lex.rec ?_
  rintro ⟨v,j⟩
  simp
  split
  · apply ite_eq_left
    assumption
  · apply ite_eq_right
    assumption

theorem normal_forms_pos (v : Fin n) (a : Fin r ⊕ₗ Fin s) :
    normalForms D m h t r s (LinearMap.funLeft ℂ ℂ castDir (posVec (collapse D v) a)) =
      proj D m h t r s (posVec v (normal h t r s (ofLex a))) := by
  rw [cast_pos]
  by_cases hv : v ∈ D
  · simp [hv,collapse,proj_normal]
  · simp [normalForms,collapse,hv,embed_pos]
    rfl

theorem prop_map {E E' I I' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype I] [LinearOrder I]
    [Fintype I'] [LinearOrder I'] (F : Frame E I) (F' : Frame E' I')
    (φ : E →L[ℝ] SpaceTime H T) (ψ : E' →L[ℝ] SpaceTime H T)
    (M : (I' → ℂ) →ₗ[ℂ] (I → ℂ)) (z : Fin H → ℂ) {q : E} {p : E'}
    (hp : 0 < (φ q).2) (he : φ q = ψ p)
    (hv : vecsAlong F φ q = (vecsAlong F' ψ p).map M) :
    propagatorAlong F φ z q = ExteriorAlgebra.map M (propagatorAlong F' ψ z p) := by
  have hp' := hp
  rw [he] at hp'
  rw [propagatorAlong_apply F φ _ hp,propagatorAlong_apply F' ψ _ hp',he,hv,
    map_smul,map_list_prod,List.map_map,List.map_map]
  congr 2
  exact List.map_congr_left fun v _ => by simp [ExteriorAlgebra.map_apply_ι]

variable (G : Graph n m)

theorem tangent_edge (e : Fin m) (z : Fin h → ℂ) {q : X n m h t r s} (hp : 0 < q.2 e) :
    propagatorAlong (frame D m h t r s) ((along h t r s).comp (G.edgeMap e)) z q =
      ExteriorAlgebra.map (tangentForms D m h t r s)
        (propagatorAlong (graphFrame n m h t) (G.edgeMap e) z (tangentPoint q)) := by
  refine prop_map _ _ _ _ _ _ hp rfl ?_
  simp only [vecsAlong,List.map_append,List.map_ofFn]
  congr 1
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((yD (Fin.castAdd r a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      tangentForms D m h t r s ((graphFrame n m h t).symVec
        ((yD a (G.edgeMap e (tangentPoint q))).comp (G.edgeMap e)))
    rw [G.symVec_yD,G.symVec_yD]
    simp only [tangentForms,map_add,map_smul,map_sub,embed_time,embed_pos]
    rfl
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((sD (Fin.castAdd s a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      tangentForms D m h t r s ((graphFrame n m h t).symVec
        ((sD a (G.edgeMap e (tangentPoint q))).comp (G.edgeMap e)))
    rw [G.symVec_sD,G.symVec_sD]
    simp only [tangentForms,map_add,map_smul,map_sub,embed_time,embed_pos]
    rfl

theorem normal_edge (ho : Off D G) (e : Fin m) (z : Fin r → ℂ)
    {q : X n m h t r s} (hq : On D q) (hp : 0 < q.2 e) :
    propagatorAlong (frame D m h t r s) ((across h t r s).comp (G.edgeMap e)) z q =
      ExteriorAlgebra.map (normalForms D m h t r s)
        (propagatorAlong (graphFrame Dᶜ.card m r s) ((pinned D G ho).anchoredEdgeMap e)
          z (normalPoint D q)) := by
  refine prop_map _ _ _ _ _ _ hp ?_ ?_
  · simp only [anchoredEdgeMap,ContinuousLinearMap.comp_apply,edgeMap_apply,pinned,normal_eq D hq]
    rfl
  rw [vecsAlong_anchored]
  simp only [vecsAlong,List.map_append,List.map_ofFn]
  have ht : normalForms D m h t r s (timeVec e) = proj D m h t r s (timeVec e) :=
    embed_time _ _ _ _ _
  let p := anchor _ m r s (normalPoint D q)
  congr 1
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((yD (Fin.natAdd h a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      normalForms D m h t r s (LinearMap.funLeft ℂ ℂ castDir
        ((graphFrame (Dᶜ.card+1) m r s).symVec
          ((yD a ((pinned D G ho).edgeMap e p)).comp ((pinned D G ho).edgeMap e))))
    rw [G.symVec_yD,Graph.symVec_yD]
    simp only [pinned,p,map_add,map_smul,map_sub,cast_time,ht,normal_forms_pos,normal_eq D hq]
    rfl
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((sD (Fin.natAdd t a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      normalForms D m h t r s (LinearMap.funLeft ℂ ℂ castDir
        ((graphFrame (Dᶜ.card+1) m r s).symVec
          ((sD a ((pinned D G ho).edgeMap e p)).comp ((pinned D G ho).edgeMap e))))
    rw [G.symVec_sD,Graph.symVec_sD]
    simp only [pinned,p,map_add,map_smul,map_sub,cast_time,ht,normal_forms_pos,normal_eq D hq]
    rfl

/-- Equality of forms before fibre integration. In particular, any
repeated time generator from the two different graphs vanishes. -/
theorem product_factors (ho : Off D G) (z : Fin m → Fin (h+r) → ℂ)
    {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e) :
    product D G h t r s z q = shuffleSign m h t r s •
      (ExteriorAlgebra.map (tangentForms D m h t r s)
        ((List.ofFn fun e => propagatorAlong (graphFrame n m h t)
          (G.edgeMap e) (z e ∘ Fin.castAdd r)).prod (tangentPoint q)) *
       ExteriorAlgebra.map (normalForms D m h t r s)
        ((List.ofFn fun e => propagatorAlong (graphFrame Dᶜ.card m r s)
          ((pinned D G ho).anchoredEdgeMap e) (z e ∘ Fin.natAdd h)).prod (normalPoint D q))) := by
  rw [product,List.ofFn_eq_map,split_product _ (fun e => G.edgeMap e) z _ (p := q) hp,
    List.length_finRange]
  simp only [List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  · exact congrArg List.prod (List.map_congr_left fun e _ => tangent_edge D G _ _ (hp e))
  · exact congrArg List.prod (List.map_congr_left fun e _ => normal_edge D G ho _ _ hq (hp e))

theorem wave_factors (lam : Fin n → Fin (h+r) → ℂ) {q : X n m h t r s} (hq : On D q) :
    planeWave lam q =
      planeWave (fun v => lam v ∘ Fin.castAdd r) (tangentPoint q) *
      planeWave (fun i => lam (outerVertex D i) ∘ Fin.natAdd h) (normalPoint D q) := by
  simp only [planeWave,Fin.sum_univ_add,Finset.sum_add_distrib,← Complex.exp_add]
  congr 2
  · let f := fun v => ∑ j : Fin r, lam v (Fin.natAdd h j) * (q.1 v).1 (Fin.natAdd h j)
    have hz : ∑ v ∈ D, f v = 0 :=
      Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun j _ => by rw [(hq v hv).1,mul_zero]
    rw [← Finset.sum_add_sum_compl D f,hz,zero_add,← Finset.sum_attach Dᶜ,
      Finset.attach_eq_univ,← (outerVertex D).toEquiv.sum_comp]
    rfl

theorem form_factors (ho : Off D G) (lam : Fin n → Fin (h+r) → ℂ)
    (z : Fin m → Fin (h+r) → ℂ) {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e) :
    form D G h t r s lam z q = shuffleSign m h t r s •
      (ExteriorAlgebra.map (tangentForms D m h t r s)
        (G.form (fun v => lam v ∘ Fin.castAdd r) (fun e => z e ∘ Fin.castAdd r) (tangentPoint q)) *
       ExteriorAlgebra.map (normalForms D m h t r s)
        ((pinned D G ho).anchoredForm (fun i => lam (outerVertex D i) ∘ Fin.natAdd h)
          (fun e => z e ∘ Fin.natAdd h) (normalPoint D q))) := by
  simp only [form,Graph.form,anchoredForm,Pi.mul_apply,Form.ofFun,← Algebra.smul_def,
    product_factors D G ho z hq hp,wave_factors D lam hq,map_smul,smul_mul_smul_comm]
  rw [smul_comm]

end HTProof.Graph.Defect
end
