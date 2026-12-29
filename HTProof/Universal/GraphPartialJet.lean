module

public import HTProof.Universal.GraphDiagonalJet
public import HTProof.Universal.TestData

/-!
# Holomorphic jets before partial diagonal restriction

Layer U, statement U8(d). Apply the specified derivatives to all scalar
coefficients before identifying positions and their odd generators. The
compact support condition follows the pinned vertex through the quotient.
-/

@[expose] public section

namespace HTProof

open Complex Filter Topology

variable {n r H T : ℕ}

theorem BoundedDerivs.comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℂ} (hf : BoundedDerivs f)
    (A : F →L[ℝ] E) : BoundedDerivs (f ∘ A) := by
  refine ⟨hf.1.comp A.contDiff, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 k
  refine ⟨B * ∏ _ : Fin k, ‖A‖, fun x => ?_⟩
  rw [A.iteratedFDeriv_comp_right hf.1 x (by exact_mod_cast le_top)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

noncomputable def positionWord (l : List (Fin n × Fin H))
    (f : (Fin n → Space H T) → ℂ) := l.foldl (fun h i => wirt i.1 i.2 h) f

/-- The derivatives in the positions commute with translations. -/
theorem positionWord_sub {n H T : ℕ} (l : List (Fin n × Fin H)) (f : (Fin n → Space H T) → ℂ)
    (c : Fin n → Space H T) :
    positionWord l (fun x => f (x - c)) = fun x => positionWord l f (x - c) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have h : wirt i.1 i.2 (fun x => f (x - c)) = fun x => wirt i.1 i.2 f (x - c) :=
      funext fun x => by simp only [wirt, fderiv_comp_sub]
    exact (congrArg (positionWord l) h).trans (ih _)

/-- The derivatives in the positions commute with a constant factor. -/
theorem positionWord_smul {n H T : ℕ} (l : List (Fin n × Fin H)) (c : ℂ)
    (f : (Fin n → Space H T) → ℂ) : positionWord l (c • f) = c • positionWord l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have h : wirt i.1 i.2 (c • f) = c • wirt i.1 i.2 f := by
      funext x
      simp only [wirt, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
      ring
    exact (congrArg (positionWord l) h).trans (ih _)

theorem positionWord_castSucc (l : List (Fin n × Fin H))
    (f : (Fin (n + 1) → Space H T) → ℂ) :
    positionWord (l.map fun i => (i.1.castSucc, i.2)) f = wirtWord l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih _

variable {f : (Fin n → Space H T) → ℂ}

theorem BoundedDerivs.positionWord (hf : BoundedDerivs f) (l : List (Fin n × Fin H)) :
    BoundedDerivs (HTProof.positionWord l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih =>
    apply ih
    change BoundedDerivs (wirt i.1 i.2 f)
    rw [wirt_eq]
    exact hf.frameDeriv _ _

theorem positionWord_perm (hf : BoundedDerivs f) {l l' : List (Fin n × Fin H)}
    (h : l.Perm l') : positionWord l f = positionWord l' f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih =>
    apply ih
    change BoundedDerivs (wirt i.1 i.2 f)
    rw [wirt_eq]
    exact hf.frameDeriv _ _
  | swap i j l =>
    have hcomm : wirt i.1 i.2 (wirt j.1 j.2 f) = wirt j.1 j.2 (wirt i.1 i.2 f) := by
      funext x
      simp only [wirt_eq]
      exact Frame.deriv_deriv_comm _ _ _ _ ((hf.1.of_le (by simp)).contDiffAt)
    simp only [positionWord, List.foldl_cons, hcomm]
  | trans _ _ ih ih' => exact (ih hf).trans (ih' hf)

theorem positionWord_zero {x : Fin n → Space H T} (hf : f =ᶠ[𝓝 x] fun _ => 0)
    (l : List (Fin n × Fin H)) : positionWord l f x = 0 := by
  induction l generalizing f with
  | nil => exact hf.eq_of_nhds
  | cons i l ih =>
    apply ih
    filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
    change f =ᶠ[𝓝 y] fun _ => 0 at hy
    simp [wirt, hy.fderiv_eq]

/-- Pull back each position differential by the vertex identification. -/
noncomputable def partialPull (ρ : Fin n → Fin r) :
    Grassmann (PosDir n H T) →ₐ[ℂ] Grassmann (PosDir r H T) :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (PosDir n H T)).constr ℂ
    fun i => Pi.single (toLex (ρ (ofLex i).1, (ofLex i).2)) (1 : ℂ))

theorem partialPull_θ (ρ : Fin n → Fin r) (i : PosDir n H T) :
    partialPull ρ (Grassmann.θ i) = Grassmann.θ (toLex (ρ (ofLex i).1, (ofLex i).2)) := by
  rw [partialPull, Grassmann.θ, ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply,
    Module.Basis.constr_basis]
  rfl

noncomputable def partialJet (ρ : Fin n → Fin r) (l : List (Fin n × Fin H))
    (a : Form (Fin n → Space H T) (PosDir n H T)) :
    Form (Fin r → Space H T) (PosDir r H T) := fun x =>
  ∑ I, positionWord l (Form.coeff I a) (x ∘ ρ) • partialPull ρ (Grassmann.monomial I)

theorem IsTestData.partialJet {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : IsTestData a) (ρ : Fin n → Fin r) (l : List (Fin n × Fin H)) :
    IsTestData (HTProof.partialJet ρ l a) := by
  obtain ⟨hs, hb, v, K, hK, hv⟩ := ha
  let A : (Fin r → Space H T) →L[ℝ] (Fin n → Space H T) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ρ i)
  have hbd (J) : BoundedDerivs (Form.coeff J (HTProof.partialJet ρ l a)) := by
    have he : Form.coeff J (HTProof.partialJet ρ l a) = fun x =>
        ∑ I, Grassmann.coeff J (partialPull ρ (Grassmann.monomial I)) *
          positionWord l (Form.coeff I a) (A x) := by
      funext x
      simp only [Form.coeff, HTProof.partialJet, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun I _ => mul_comm _ _
    rw [he]
    exact BoundedDerivs.sum _ _ fun I _ =>
      (((BoundedDerivs.positionWord ⟨hs I, hb I⟩ l).comp_linear A).const_mul _)
  refine ⟨fun J => (hbd J).1, fun J => (hbd J).2, ρ v, K, hK, fun x hx => ?_⟩
  have hopen : IsOpen ((fun y : Fin n → Space H T => y v) ⁻¹' Kᶜ) :=
    hK.isClosed.isOpen_compl.preimage (continuous_apply v)
  refine Finset.sum_eq_zero fun I _ => ?_
  have hz : Form.coeff I a =ᶠ[𝓝 (x ∘ ρ)] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds (show (x ∘ ρ) v ∉ K from hx)] with y hy
    simp [Form.coeff, hv y hy]
  rw [positionWord_zero hz, zero_smul]

end HTProof
