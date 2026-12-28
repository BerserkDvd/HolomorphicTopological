module

public import HTProof.Universal.AmplitudeSum
public import HTProof.Universal.GraphCollisionPerm
public import HTProof.Universal.GraphOrientation
public import HTProof.Universal.PositionChain

/-!
# Symmetries of the limiting test amplitude

Layer U, statements U4(a) and U8(b), for D3. Keep the shift
word and all position derivatives. A permutation of the time
coordinates contributes one more sign on the top coefficient.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory BoxTrace

variable {n m H T k l : ℕ} (G : Graph n m) (a : TestForm n H T)
  (q : Fin k → Fin m × Fin H) (L : ℝ)

theorem WL_permVertices (π : Equiv.Perm (Fin n)) :
    (G.permVertices π).WL (permForm π a) q L =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H+T) * G.WL a q L := by
  rw [WL,WL,← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun t ht => ?_
  rw [G.wD_permVertices π a q (fun e => (ht e (Set.mem_univ _)).1),map_smul,smul_eq_mul]

theorem WL_permOwner (π : Equiv.Perm (Fin n)) (ρ : Fin l → Fin n)
    (b : TestForm l H T) (u : List (Fin l × Fin H)) :
    (G.permVertices π).WL (partialJet (π ∘ ρ) u b) q L =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H+T) * G.WL (partialJet ρ u b) q L := by
  rw [← partialJet_twice,← permForm_eq_partialJet,WL_permVertices]

theorem coeff_wD_permEdges (σ : Equiv.Perm (Fin m)) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Grassmann.coeff Finset.univ ((G.permEdges σ).wD a q t) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H+T+1) *
        Grassmann.coeff Finset.univ (G.wD a (Prod.map σ id ∘ q) (t ∘ σ.symm)) := by
  rw [coeff_boxIntegral,coeff_boxIntegral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let z : Fin m → Fin H → ℂ := 0
  have hprod := prod_propagatorAlong_perm (fun e => G.edgeMap (H := H) (T := T) e)
    (fun e _ => rfl) z σ (p := (x,t)) ht
  have hmaps : (fun e => propagatorAlong (graphFrame n m H T)
      ((G.permEdges σ).edgeMap e) ((z ∘ σ) e)) =
      fun e => propagatorAlong (graphFrame n m H T)
        ((G.edgeMap (σ e)).comp (permTimes σ)) (z (σ e)) := by
    funext e
    rw [G.permEdges_edgeMap σ e]
    rfl
  have hform : (G.permEdges σ).testForm a (z ∘ σ) (x,t) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H+T) •
        Grassmann.relabel (permDir σ) (G.testForm a z (permTimes σ (x,t))) := by
    simp only [testForm,Pi.mul_apply]
    rw [hmaps,hprod,mul_smul_comm,map_mul (Grassmann.relabel (permDir σ)),
      relabel_permDir_posEmbed]
    rfl
  have hw : (∏ i, -yCoord (q i).2 ((G.permEdges σ).edgeMap (H := H) (T := T) (q i).1 (x,t))) =
      ∏ i, -yCoord (q i).2 (G.edgeMap (H := H) (T := T) (σ (q i).1) (x,t ∘ σ.symm)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [G.permEdges_edgeMap σ]
    rfl
  change (G.permEdges σ).testForm a 0 (x,t) = _ at hform
  simp only [boxIntegrand,LinearMap.comp_apply,hw,hform,map_smul,fibreMap_relabel_permDir,
    Grassmann.coeff_univ_relabel_perm,smul_eq_mul,permTimes_apply,Function.comp_apply,
    Prod.map_fst,Prod.map_snd,id_eq,z,Function.comp_def]
  rw [pow_succ]
  ring

theorem WL_permEdges (σ : Equiv.Perm (Fin m)) :
    (G.permEdges σ).WL a q L =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H+T+1) * G.WL a (Prod.map σ id ∘ q) L := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ
  have he (t : Fin m → ℝ) : φ t = t ∘ σ.symm := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => ℝ) t (σ.symm j)
    rwa [Equiv.apply_symm_apply] at h
  have hp : φ ⁻¹' cube _ L = cube (Fin m) L := by
    ext t
    simp only [Set.mem_preimage,he,cube,region,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i
      simpa using h (σ i)
    · exact fun h i => h (σ.symm i)
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ
  have hi := hm.setIntegral_preimage_emb φ.measurableEmbedding
    (fun t => Grassmann.coeff Finset.univ (G.wD a (Prod.map σ id ∘ q) t)) (cube _ L)
  rw [hp] at hi
  rw [WL,WL]
  erw [← hi,← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun t ht => ?_
  rw [G.coeff_wD_permEdges a q σ (fun e => (ht e (Set.mem_univ _)).1),he]

theorem orient_edgeMap (S : Finset (Fin m)) (e : Fin m) :
    (G.orient S).edgeMap (H := H) (T := T) e =
      if e ∈ S then negSpace.comp (G.edgeMap e) else G.edgeMap e := by
  split <;> rename_i h <;> apply ContinuousLinearMap.ext <;> intro p <;> simp [orient,h]

theorem orient_testForm (S : Finset (Fin m)) (p : GraphSpace n m H T) :
    (G.orient S).testForm a 0 p = orientation S (H+T) • G.testForm a 0 p := by
  have hf : (fun e => propagatorAlong (graphFrame n m H T)
      ((G.orient S).edgeMap e) (0 : Fin H → ℂ)) =
      fun e => Form.ofFun (fun _ : GraphSpace n m H T =>
        if e ∈ S then (-1 : ℂ)^(H+T) else 1) *
          propagatorAlong (graphFrame n m H T) (G.edgeMap e) 0 := by
    funext e
    rw [orient_edgeMap]
    by_cases h : e ∈ S
    · rw [ite_eq_left h,← (neg_zero : -(0 : Fin H → ℂ) = 0),propagatorAlong_negSpace]
      funext u
      simp [Form.ofFun,Algebra.smul_def,h]
    · funext u
      simp [Form.ofFun,h]
  simp only [testForm,Pi.zero_apply,hf,Form.prod_ofFn_ofFun_mul]
  simp only [Pi.mul_apply,Form.ofFun,← Algebra.smul_def,orientation,mul_smul_comm]

theorem WL_orient (S : Finset (Fin m)) :
    (G.orient S).WL a q L =
      (orientation S (H+T) * reflectWord S q) * G.WL a q L := by
  rw [WL,WL,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [coeff_boxIntegral,coeff_boxIntegral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hw : (∏ i, -yCoord (q i).2 ((G.orient S).edgeMap (H := H) (T := T) (q i).1 (x,t))) =
      reflectWord S q * ∏ i, -yCoord (q i).2 (G.edgeMap (H := H) (T := T) (q i).1 (x,t)) := by
    rw [reflectWord,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [orient_edgeMap]
    by_cases h : (q i).1 ∈ S
    · rw [ite_eq_left h,ContinuousLinearMap.comp_apply,yCoord_negSpace]
      simp [reflect,h]
    · simp [reflect,h]
  simp only [boxIntegrand,hw,orient_testForm,map_smul,smul_eq_mul]
  ring

end HTProof.Graph
end
