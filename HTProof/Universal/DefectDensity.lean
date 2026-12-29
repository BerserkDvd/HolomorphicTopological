module

public import HTProof.Analysis.TopCut
public import HTProof.Universal.DefectBulkOrder
public import HTProof.Universal.DefectLetters
public import HTProof.Universal.DefectVertex
public import HTProof.Universal.DiagonalVertex
public import HTProof.Universal.VertexProduct

/-!
# Test forms which are products of functions of single positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let the test form be the
product of functions `f_i(x_i)` of the positions of the vertices, times a constant form `A`. A
monomial in the momenta acts by derivatives in the positions, and then all positions are set equal.
The result is the product of the derivatives of the single functions, `multiProduct`, times the form
`A` with all differentials of positions identified (`separated_jet`). So the action of a monomial is
an integral of this product:

* over the bulk for the action `vertexJet` of the bulk, with the factor `vertexFactor H = π^(-H)`
  from the measure (`vertex_separated`),
* over the defect for the action `action` on the defect, without such a factor (`mixed_separated`).

If the first action is used for the theory on the defect, with `H = h`, the two formulas differ by
the factor `vertexFactor h`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Grassmann GraphDir
open scoped Classical
variable {k H T h t r s : ℕ}

/-- The differentials of the position of a single point, as the generators of a graph with one
vertex and no edge. -/
def singleDir (h t : ℕ) : (Fin h ⊕ₗ Fin t) ↪ GraphDir 1 0 h t :=
  ⟨pos 0,fun _ _ he => (pos_inj.mp he).2⟩

/-- The inclusion `singleDir` preserves the top coefficient. -/
theorem single_top (a : Grassmann (Fin h ⊕ₗ Fin t)) :
    coeff Finset.univ (Grassmann.ext (singleDir h t) a) = coeff Finset.univ a := by
  refine top_reindex (f := singleDir h t) (fun _ _ he => Sum.Lex.inl (Prod.Lex.right _ he))
    (fun j => ?_) a
  rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
  · exact ⟨i,by rw [Subsingleton.elim v 0]; rfl⟩
  · exact Fin.elim0 e

/-- The factor `π^(-h)` in the measure of the position of one vertex. -/
def vertexFactor (h : ℕ) := ((Real.pi ^ (-((h * 1 : ℕ) : ℝ)) : ℝ) : ℂ)

/-- The factor `π^(-h)` is not zero. -/
theorem vertexFactor_ne (h : ℕ) : vertexFactor h ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- The product of the holomorphic derivatives of the functions `f_i` at the same point `z`, where
`d (i, a)` is the number of the derivatives of `f_i` in the direction `a`. -/
def multiProduct (f : Fin k → Space H T → ℂ) (d : Fin k × Fin H →₀ ℕ) (z : Space H T) :=
  ∏ i, letterWord (Normal.indices (fun a => d (i,a))) (f i) z

variable (f : Fin k → Space H T → ℂ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
  (hc : ∀ i, HasCompactSupport (f i))
include hs hc

/-- The derivatives of a product of functions of the single positions, with all positions equal, are
the product of the derivatives of the functions. -/
theorem separated_jet (A : Grassmann (PosDir k H T)) (d : Fin k × Fin H →₀ ℕ) (z : Space H T) :
    partialJet (fun _ => (0 : Fin 1)) (Finsupp.toMultiset d).toList
      (separatedForm f A) (fun _ => z) =
      multiProduct f d z • partialPull (fun _ => (0 : Fin 1)) A := by
  have hb : BoundedDerivs (independent f) := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (independent f) :=
      contDiff_prod (f := fun i (x : Positions k H T) => f i (x i))
        fun i _ => (hs i).comp (show ContDiff ℝ (⊤ : ℕ∞)
          (fun x : Positions k H T => x i) by fun_prop)
    refine ⟨hh,fun q => ?_⟩
    obtain ⟨C,_,hC⟩ := (separated_compact f hc).exists_bound_iteratedFDeriv hh q
    exact ⟨C,hC q le_rfl⟩
  have he (I) :
      positionWord (Finsupp.toMultiset d).toList (Form.coeff I (separatedForm f A))
        (fun _ => z) = multiProduct f d z * coeff I A := by
    have hx := positionWord_sum_mul Finset.univ (fun _ : Unit => independent f)
      (fun _ => coeff I A) (fun _ => hb) (Finsupp.toMultiset d).toList (fun _ => z)
    have hi : Form.coeff I (separatedForm f A) = fun x => independent f x * coeff I A := by
      funext x
      rw [Form.coeff,separatedForm,map_smul,smul_eq_mul]
      rfl
    rw [hi]
    simp only [Fintype.sum_unique,independent_multi f hs d] at hx
    exact hx
  have hz : A = ∑ I, coeff I A • monomial I := (monomial.sum_repr _).symm
  conv_rhs => rw [hz,map_sum,Finset.smul_sum]
  simp only [partialJet,Function.comp_def,he,map_smul,smul_smul]

/-- **The action of a monomial in the bulk** on a product of functions of the single positions: the
integral runs over the bulk, with the factor `vertexFactor H`, and the top coefficient is that of
all differentials of one position. -/
theorem vertex_separated (A : Grassmann (PosDir k H T)) (d : Fin k × Fin H →₀ ℕ) :
    vertexJet (separatedForm f A) (MvPolynomial.monomial d 1) =
      vertexFactor H * ∫ z, multiProduct f d z *
        coeff Finset.univ (posEmbed (m := 0) (partialPull (fun _ => (0 : Fin 1)) A)) := by
  have hu (g : Positions 1 H T → ℂ) : (∫ x, g x) = ∫ z, g (fun _ => z) :=
    (((volume_preserving_funUnique (Fin 1) (Space H T)).symm _).integral_comp' g).symm
  rw [vertexJet_monomial,vertexIntegral,hu,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change vertexDensity _ (fun _ => z) = _
  rw [vertexDensity,separated_jet f hs hc,show (∅ : Finset (Fin 0)) = Finset.univ by
    exact Finset.univ_eq_empty.symm, full_coeff,map_smul,map_smul,smul_eq_mul]
  rfl

omit hs hc in
/-- **The action of a monomial on the defect** on a product of functions of the single positions:
the integral runs over the defect, and the top coefficient is that of the differentials along the
defect. -/
theorem mixed_separated (g : Fin k → Space (h+r) (t+s) → ℂ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) (hc' : ∀ i, HasCompactSupport (g i))
    (A : Grassmann (PosDir k (h+r) (t+s))) (hk : 0 < k)
    (d : Fin k × Fin (h+r) →₀ ℕ) :
    action (⟨_,separated_test g A hk hg hc'⟩ : Probe k h t r s) (MvPolynomial.monomial d 1) =
      ∫ z : Space h t, multiProduct g d (embedPoint r s z) * scalarTrace k h t r s A := by
  rw [← variablesOf_list,action_one,oneIntegral]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [separated_jet g hg hc',map_smul,scalar_partial,smul_eq_mul]

end HTProof.Graph.Defect
end
