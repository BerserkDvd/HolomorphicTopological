module

public import HTProof.Universal.DefectForm

/-!
# Splitting the restricted propagator product

Section 7, U0 and U4. Keep the same time coordinate in both
projections. Moving the normal dy past the tangential ds costs r*t
per edge. Grouping the edges then costs (r+s)*(h+t) per inversion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

variable {m n h t r s H T : ℕ}
  {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [LinearOrder I]

def block (i : Fin h → Fin H) (j : Fin t → Fin T) : SpaceTime H T →L[ℝ] SpaceTime h t :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((p.1.1 ∘ i,p.1.2 ∘ j),p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem block_apply (i : Fin h → Fin H) (j : Fin t → Fin T) (p : SpaceTime H T) :
    block i j p = ((p.1.1 ∘ i,p.1.2 ∘ j),p.2) := rfl

def along (h t r s : ℕ) := block (Fin.castAdd (n := h) r) (Fin.castAdd (n := t) s)
def across (h t r s : ℕ) := block (Fin.natAdd (m := r) h) (Fin.natAdd (m := s) t)

theorem weight_split (z : Fin (h+r) → ℂ) (p : SpaceTime (h+r) (t+s)) :
    weightAt z p = weightAt (z ∘ Fin.castAdd r) (along h t r s p) *
      weightAt (z ∘ Fin.natAdd h) (across h t r s p) := by
  have hπ : Real.pi ^ (-((t+s : ℕ) : ℝ)/2) =
      Real.pi ^ (-(t : ℝ)/2) * Real.pi ^ (-(s : ℝ)/2) := by
    rw [← Real.rpow_add Real.pi_pos]
    push_cast
    ring_nf
  simp only [weightAt,hπ,Complex.ofReal_mul,Fin.sum_univ_add,yCoord,sCoord]
  rw [mul_mul_mul_comm _ (Complex.exp _) _ (Complex.exp _),← Complex.exp_add]
  congr 2
  simp only [along,across,block_apply,Function.comp_apply]
  ring

private theorem list_split {V : Type} (f : Fin (h+r) → V) :
    List.ofFn f = List.ofFn (f ∘ Fin.castAdd r) ++ List.ofFn (f ∘ Fin.natAdd h) := by
  rw [← List.ofFn_fin_append]
  exact congrArg List.ofFn Fin.append_castAdd_natAdd.symm

private theorem shuffle {I : Type} (a b c d : List (I → ℂ)) :
    (((a ++ b) ++ (c ++ d)).map (ExteriorAlgebra.ι ℂ)).prod =
      (-1 : ℂ)^(b.length * c.length) •
        (((a ++ c).map (ExteriorAlgebra.ι ℂ)).prod *
          ((b ++ d).map (ExteriorAlgebra.ι ℂ)).prod) := by
  simp only [List.map_append,List.prod_append,mul_assoc]
  rw [← mul_assoc _ _ ((d.map (ExteriorAlgebra.ι ℂ)).prod),
    Grassmann.prod_mul_prod_comm b c,smul_mul_assoc,mul_smul_comm,mul_assoc]

theorem split_edge (F : Frame E I) (φ : E →L[ℝ] SpaceTime (h+r) (t+s))
    (z : Fin (h+r) → ℂ) {p : E} (hp : 0 < (φ p).2) :
    propagatorAlong F φ z p =
      (-1 : ℂ)^(r*t) •
        (propagatorAlong F ((along h t r s).comp φ) (z ∘ Fin.castAdd r) p *
         propagatorAlong F ((across h t r s).comp φ) (z ∘ Fin.natAdd h) p) := by
  rw [propagatorAlong_apply F φ z hp,
    propagatorAlong_apply F ((along h t r s).comp φ) _ (p := p) hp,
    propagatorAlong_apply F ((across h t r s).comp φ) _ (p := p) hp,weight_split z (φ p),smul_mul_smul_comm]
  let y (a : Fin (h+r)) := F.symVec ((yD a (φ p)).comp φ)
  let u (a : Fin (t+s)) := F.symVec ((sD a (φ p)).comp φ)
  change _ • (((List.ofFn y ++ List.ofFn u).map (ExteriorAlgebra.ι ℂ)).prod) = _
  rw [list_split y,list_split u,shuffle,List.length_ofFn,List.length_ofFn,smul_comm]
  rfl

private theorem move (F : Frame E I) (ψ : E →L[ℝ] SpaceTime r s)
    (w : Fin r → ℂ) (φ : Fin m → E →L[ℝ] SpaceTime h t) (z : Fin m → Fin h → ℂ)
    (l : List (Fin m)) {p : E} (hp : 0 < (ψ p).2) (ht : ∀ e, 0 < (φ e p).2) :
    propagatorAlong F ψ w p * (l.map fun e => propagatorAlong F (φ e) (z e)).prod p =
      (-1 : ℂ)^((r+s)*(l.length*(h+t))) •
        ((l.map fun e => propagatorAlong F (φ e) (z e)).prod p * propagatorAlong F ψ w p) := by
  rw [prod_propagatorAlong_apply F φ z l (fun e _ => ht e),propagatorAlong_apply F ψ w hp,
    smul_mul_smul_comm,smul_mul_smul_comm,Grassmann.prod_mul_prod_comm,vecsAlong_length,
    mul_comm (weightAt w _),smul_comm]
  simp [List.length_flatMap,vecsAlong_length,mul_comm]

def shuffleSign (m h t r s : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m * (r*t) + m.choose 2 * ((r+s)*(h+t)))

theorem split_product (F : Frame E I) (φ : Fin m → E →L[ℝ] SpaceTime (h+r) (t+s))
    (z : Fin m → Fin (h+r) → ℂ) (l : List (Fin m)) {p : E} (hp : ∀ e, 0 < (φ e p).2) :
    (l.map fun e => propagatorAlong F (φ e) (z e)).prod p =
      shuffleSign l.length h t r s •
        ((l.map fun e => propagatorAlong F ((along h t r s).comp (φ e))
          (z e ∘ Fin.castAdd r)).prod p *
         (l.map fun e => propagatorAlong F ((across h t r s).comp (φ e))
          (z e ∘ Fin.natAdd h)).prod p) := by
  induction l with
  | nil => simp [shuffleSign]
  | cons e l ih =>
    let A := fun i => (along h t r s).comp (φ i)
    let B := fun i => (across h t r s).comp (φ i)
    have hm := move F (B e) (z e ∘ Fin.natAdd h) A (fun i => z i ∘ Fin.castAdd r)
      l (p := p) (hp e) hp
    simp only [List.map_cons,List.prod_cons,Pi.mul_apply,List.length_cons]
    rw [ih,split_edge F (φ e) (z e) (hp e),smul_mul_smul_comm,mul_assoc,
      ← mul_assoc (propagatorAlong F (B e) _ _),hm,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [A,B,mul_assoc,shuffleSign,← pow_add]
    congr 2
    rw [Nat.choose_succ_succ' _ 1,Nat.choose_one_right]
    ring

end HTProof.Graph.Defect
end
