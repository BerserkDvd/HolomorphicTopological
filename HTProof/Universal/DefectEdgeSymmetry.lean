module

public import HTProof.Universal.DefectShift
public import HTProof.Analysis.TopPermutation
public import HTProof.Universal.AmplitudeSymmetry

/-!
# Reordering and reversing the edges of a graph with vertices on the defect

Layer U, for statement U4(a) of `SPEC.md` with a defect (section 7). Let `d = h+r+t+s` be the
dimension of the bulk. A permutation `σ` of the edges multiplies the integral `graphValue` of a
graph at a scale `L` by `sgn(σ)^(d+1)` (`graphValue_permEdges`). Here `sgn(σ)^d` comes from the
order of the propagators, as in U4(a), and one more sign from the order of the `dt_e` in the top
coefficient (`top_perm`). This does not depend on which vertices lie on the defect.

Reversing the edges in a set `S` gives the factor `(-1)^d` for every edge in `S`, and the factor
`-1` for every derivative in the shift of such an edge (`graphValue_orient`). `graphValue_scale`
says that a constant factor of the test form is a factor of the value.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory

/-- The map which sends an edge `e` to the generator `dt_e` on the defect. -/
def timeEmbedding (m h t r s : ℕ) : Fin m ↪ Dir D m h t r s where
  toFun e := ⟨time e,by simp [Kept,time,pos]⟩
  inj' := by intro i j he; simpa [time] using congrArg Subtype.val he

/-- A permutation of the edges acts on the generators on the defect as in the bulk. -/
theorem time_val (σ : Equiv.Perm (Fin m)) (i : Dir D m h t r s) :
    (σ.viaFintypeEmbedding (timeEmbedding D m h t r s) i).val = permDir σ i.val := by
  by_cases hi : i ∈ Set.range (timeEmbedding D m h t r s)
  · obtain ⟨j,rfl⟩ := hi
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    rfl
  rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi]
  rcases i with ⟨i,hi'⟩
  cases i with
  | inl p => rfl
  | inr e => exact (hi ⟨e,rfl⟩).elim

/-- **A permutation of the edges multiplies the top coefficient by its sign.** -/
theorem top_perm (σ : Equiv.Perm (Fin m)) (x : Grassmann (J n m h t r s)) :
    top D m h t r s (relabel (permDir σ) x) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * top D m h t r s x := by
  let p := σ.viaFintypeEmbedding (timeEmbedding D m h t r s)
  let F := ExteriorAlgebra.map (proj D m h t r s)
  have he : F.comp (relabel (permDir σ)) = (relabel (⇑p)).comp F := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro y
    simp only [F,LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,
      relabel_ι,ExteriorAlgebra.map_apply_ι]
    congr 1
    funext i
    change y (permDir σ i.val) = y (p i).val
    rw [time_val]
  simp only [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,smul_eq_mul]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,top_permutation,mul_left_comm]
  apply congrArg (fun c : ℤˣ => ((c : ℤ) : ℂ) * (normalization D h r * coeff Finset.univ (F x)))
  have eq (d₁ d₂ : DecidableEq (Dir D m h t r s)) :
      @Equiv.Perm.sign _ d₁ _ p = @Equiv.Perm.sign _ d₂ _ p := by
    rw [Subsingleton.elim d₁ d₂]
  refine (eq _ (inferInstance : DecidableEq (Dir D m h t r s))).trans ?_
  exact Equiv.Perm.viaFintypeEmbedding_sign σ (timeEmbedding D m h t r s)

variable {k : ℕ} (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))

/-- The integrand at positive times is the top coefficient of the form of the graph with its test
form. -/
theorem position_top {τ : Times m} (ht : ∀ i, 0 < τ i) (z : Config D h t r s) :
    positionKernel D G q a τ z =
      top D m h t r s (source G q a (merge D h t r s z,τ)) := by
  rw [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected _ _ _ _ _ ht,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_assoc _ _ _

/-- A permutation `σ` of the edges multiplies the integral over the positions at fixed times by
`sgn(σ)^(d+1)`. The times and the derivatives in the shifts are renumbered. -/
theorem fibre_permEdges (σ : Equiv.Perm (Fin m)) {τ : Times m} (ht : ∀ i, 0 < τ i) :
    positionFibre D (G.permEdges σ) q a τ =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        positionFibre D G (Prod.map σ id ∘ q) a (τ ∘ σ.symm) := by
  rw [positionFibre,positionFibre,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hf := G.lift.anchoredForm_permEdges σ (0 : Fin n → Fin (h+r) → ℂ) 0 ht
    (merge D h t r s z)
  change (G.lift.permEdges σ).anchoredForm _ 0 _ = _ at hf
  dsimp only
  rw [position_top _ _ _ _ ht,position_top (τ := τ ∘ σ.symm) _ _ _ _ (fun i => ht (σ.symm i)),source,source,
    show (G.permEdges σ).lift = G.lift.permEdges σ by rfl,G.lift.zFactor_permEdges,hf,
    mul_smul_comm,← relabel_permDir_posEmbed σ (a (merge D h t r s z)),← map_mul,
    map_smul,map_smul,top_perm,map_smul]
  simp only [relabel_permDir_posEmbed,permTimes_apply,smul_eq_mul,Function.comp_def,pow_succ]
  ring

/-- Reversing the edges in `S` multiplies the integral over the positions at fixed times by `(-1)^d`
for every edge in `S` and by `-1` for every derivative in the shift of an edge in `S`. -/
theorem fibre_orient (S : Finset (Fin m)) {τ : Times m} (ht : ∀ i, 0 < τ i) :
    positionFibre D (G.orient S) q a τ =
      (Graph.orientation S (h+r+(t+s)) * reflectWord S q) * positionFibre D G q a τ := by
  have he : (G.orient S).lift = G.lift.orient S := by
    cases G
    unfold Graph.lift orient
    congr 1 <;> funext i <;> simp [apply_ite Fin.castSucc]
  rw [positionFibre,positionFibre,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hf := G.lift.orient_form S (0 : Fin n → Fin (h+r) → ℂ) 0 (merge D h t r s z,τ)
  simp only [Pi.zero_apply,neg_zero,ite_self] at hf
  change (G.lift.orient S).anchoredForm 0 0 (merge D h t r s z,τ) = _ at hf
  dsimp only
  rw [position_top _ _ _ _ ht,position_top _ _ _ _ ht,source,source,he,G.lift.orient_zFactor,
    hf,mul_smul_comm,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

variable (L : ℝ)

/-- **A permutation `σ` of the edges** multiplies the value of a graph by `sgn(σ)^(d+1)`, where `d`
is the dimension of the bulk. The derivatives in the shifts are renumbered. -/
theorem graphValue_permEdges (σ : Equiv.Perm (Fin m)) :
    graphValue D (G.permEdges σ) q a L =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        graphValue D G (Prod.map σ id ∘ q) a L := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ
  have he (τ : Fin m → ℝ) : φ τ = τ ∘ σ.symm := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => ℝ) τ (σ.symm j)
    rwa [Equiv.apply_symm_apply] at h
  have hp : φ ⁻¹' cube m L = cube m L := by
    ext τ
    simp only [Set.mem_preimage,he,cube,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i
      simpa using h (σ i)
    · exact fun h i => h (σ.symm i)
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ
  have hi := hm.setIntegral_preimage_emb φ.measurableEmbedding
    (positionFibre D G (Prod.map σ id ∘ q) a) (cube m L)
  rw [hp] at hi
  rw [graphValue,graphValue]
  erw [← hi,← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ ht => ?_
  rw [fibre_permEdges D G a q σ (fun e => (ht e (Set.mem_univ _)).1),he]

/-- **Reversing the edges in `S`** multiplies the value of a graph by `(-1)^d` for every edge in `S`
and by `-1` for every derivative in the shift of an edge in `S`. -/
theorem graphValue_orient (S : Finset (Fin m)) :
    graphValue D (G.orient S) q a L =
      (Graph.orientation S (h+r+(t+s)) * reflectWord S q) * graphValue D G q a L := by
  rw [graphValue,graphValue,← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ ht => ?_
  exact fibre_orient D G a q S (fun e => (ht e (Set.mem_univ _)).1)

/-- A constant factor of the test form is a factor of the value of the graph. -/
theorem graphValue_scale (c : ℂ) :
    graphValue D G q (c • a) L = c * graphValue D G q a L := by
  simp only [graphValue,positionFibre,positionKernel,Pi.smul_apply,map_smul,smul_mul_assoc,
    smul_eq_mul]
  simp_rw [mul_left_comm (normalization D h r * _) c,integral_const_mul]

end HTProof.Graph.Defect
end
