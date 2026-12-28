module

public import HTProof.Universal.DefectIntegral

/-!
# Necessity of the simultaneous rank condition

Section 7, U3 and U8. In any subset of edges the position
differentials are spanned by the two greedy forests, one for
each block of directions. A single Euler contraction suffices
because the Schwinger variables are shared.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical

variable {n m p b h t r s : ℕ} {D : Finset (Fin n)}

section Forest

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] (A : Graph (p+1) m)

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem incidence (x : Fin (p+1) → V) (e : Fin m) :
    x (A.src e) - x (A.tgt e) =
      ∑ i, (A.incVec e i : ℂ) • (x i.castSucc - x (Fin.last p)) := by
  have h (v : Fin (p+1)) : x v - x (Fin.last p) =
      ∑ i : Fin p, (if v = i.castSucc then (1 : ℂ) else 0) •
        (x i.castSucc - x (Fin.last p)) := by
    induction v using Fin.lastCases with
    | last => simp [Ne.symm (Fin.castSucc_lt_last _).ne]
    | cast i => simp
  rw [← sub_sub_sub_cancel_right (x (A.src e)) (x (A.tgt e)) (x (Fin.last p)),h,h,
    ← Finset.sum_sub_distrib]
  simp [incVec,Graph.incidence,sub_smul,apply_ite Complex.ofReal]

theorem tree_span (x : Fin (p+1) → V) (W : Submodule ℂ V) (N : ℕ)
    (hx : ∀ e ∈ A.tree, e.val < N → x (A.src e) - x (A.tgt e) ∈ W)
    (e : Fin m) (he : e.val < N) : x (A.src e) - x (A.tgt e) ∈ W := by
  let L : (Fin p → ℝ) →ₗ[ℝ] V := ∑ i, (LinearMap.proj i :
    (Fin p → ℝ) →ₗ[ℝ] ℝ).smulRight (x i.castSucc - x (Fin.last p))
  have hl (j : Fin m) : L (A.incVec j) = x (A.src j) - x (A.tgt j) := by
    rw [incidence]
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ => (IsScalarTower.algebraMap_smul ℂ (A.incVec j i) _).symm
  have hs : Submodule.span ℝ (A.incVec '' {j | j ∈ greedy ℝ A.incVec ∧ j ≤ e}) ≤
      (W.restrictScalars ℝ).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,⟨hj,hje⟩,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,Submodule.restrictScalars_mem,hl]
    exact hx j hj ((Fin.le_def.mp hje).trans_lt he)
  have v := hs (mem_span_greedy ℝ A.incVec e)
  rwa [Submodule.mem_comap,Submodule.restrictScalars_mem,hl] at v

end Forest

def radial (D : Finset (Fin n)) (q : X n m h t r s) : (Dir D m h t r s → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j : J n m h t r s, eulerCoeff q j •
    (if hj : Kept D j then (LinearMap.proj ⟨j,hj⟩ : (Dir D m h t r s → ℂ) →ₗ[ℂ] ℂ) else 0)

theorem radial_proj {q : X n m h t r s} (hq : On D q) (v : J n m h t r s → ℂ) :
    radial D q (proj D m h t r s v) = euler q v := by
  simp only [radial,euler,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Kept D j
  · rw [dite_eq_left hj]
    rfl
  · unfold Kept at hj
    push Not at hj
    obtain ⟨u,hu,i,rfl⟩ := hj
    have hz := euler_normal D hq hu i
    rw [posVec,euler_single,mul_one] at hz
    rw [hz,zero_smul,zero_smul]

def tangent (h t r s : ℕ) : (Fin h ⊕ Fin t) ↪ (Fin (h+r) ⊕ₗ Fin (t+s)) :=
  (Fin.castAddEmb r).sumMap (Fin.castAddEmb s)

theorem split_dir (i : Fin (h+r) ⊕ₗ Fin (t+s)) :
    (∃ j, tangent h t r s j = i) ∨ (∃ j, normal h t r s j = i) := by
  revert i
  refine Lex.rec ?_
  rintro (a|b)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · exact .inl ⟨.inl j,rfl⟩
    · exact .inr ⟨.inl j,rfl⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · exact .inl ⟨.inr j,rfl⟩
    · exact .inr ⟨.inr j,rfl⟩

def dx (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ)
    (i : Fin (h+r) ⊕ₗ Fin (t+s)) (e : Fin m) :=
  proj D m h t r s (posVec (G.src e) i - posVec (G.tgt e) i)

def Represents (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ)
    (A : Graph (p+1) m) {ι : Type} (u : ι ↪ (Fin (h+r) ⊕ₗ Fin (t+s))) : Prop :=
  ∀ i, ∃ x : Fin (p+1) → Dir D m h t r s → ℂ,
    ∀ e, dx D G h t r s (u i) e = x (A.src e) - x (A.tgt e)

theorem normal_rep {G : Graph n m} (ho : Off D G) :
    Represents D G h t r s (pinned D G ho) (normal h t r s) := by
  intro i
  let f := fun v => proj D m h t r s (posVec v (normal h t r s i))
  let x := Fin.lastCases (motive := fun _ : Fin (Dᶜ.card+1) => Dir D m h t r s → ℂ)
    0 (fun j => f (outerVertex D j))
  have he (v : Fin n) : x (collapse D v) = f v := by
    by_cases hv : v ∈ D
    · rw [(collapse_last D _).mpr hv]
      simp [x,f,proj_normal D hv]
    · simp [x,collapse,hv]
  refine ⟨x,fun e => ?_⟩
  simp only [pinned,he,dx,map_sub,f]

theorem tangential_rep (D : Finset (Fin n)) (G : Graph n m) :
    Represents D G h t r s G.lift (tangent h t r s) := by
  intro i
  let f := fun v => proj D m h t r s (posVec v (tangent h t r s i))
  refine ⟨Fin.lastCases (motive := fun _ : Fin (n+1) => Dir D m h t r s → ℂ) 0 f,
    fun e => ?_⟩
  simp [Graph.lift,dx,f]

end HTProof.Graph.Defect
end
