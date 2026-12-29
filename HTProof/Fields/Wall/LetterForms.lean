module

public import HTProof.Analysis.MonomialMaps
public import HTProof.Universal.Wall.LinearValues
public import HTProof.Universal.Wall.SmoothLetters
public import HTProof.Fields.IntrinsicPlaneJets
public import HTProof.Fields.FieldIntegrals
public import HTProof.Fields.IteratedBracket

/-!
# The test form and the edge polynomial of the letters of a matching

Layer F, for statement D13 of `SPEC.md`. A letter `P(∂) a` of a word has a label `a` and a
polynomial `P` in the holomorphic derivatives, and it stands at a vertex (`Placed`). In a term of
Wick's sum some letters are joined in pairs, and the free letters are evaluated on the components of
a test field.

* The free letters give one test form, the product of the functions `P(∂)φ` and of their
  differentials (`TestField.lettersForm`).
* The pairs give a polynomial in the derivatives on the edges (`edgeJets`). At the second letter of
  a pair a derivative gets a minus sign.

In the library the terms of Wick's sum are sums over the monomials of one polynomial in the
derivatives on the edges and on the free letters. It is the product of the edge polynomial and of
the polynomials of the free letters (`differences_arrange`). So the sum over the monomials is a sum
over the monomials of the edge polynomial, with the test form of the free letters (`sum_monomials`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open MvPolynomial
open scoped Classical

variable {H T k l m n : ℕ}

/-! ### Products over the letters -/

/-- A function on the monomials which is a product over the letters, for a product of polynomials,
one for each letter. -/
theorem onMonomials_tensor (g : Fin k → (Fin H →₀ ℕ) → ℂ) (u : Fin k → MvPolynomial (Fin H) ℂ) :
    onMonomials (fun d => ∏ i, g i (Finsupp.equivFunOnFinite.symm fun b => d (i, b)))
      (tensorJets u) = ∏ i, onMonomials (g i) (u i) := by
  have h1 : (onMonomials fun d => ∏ i, g i (Finsupp.equivFunOnFinite.symm fun b =>
      d (i, b))).compMultilinearMap ((MultilinearMap.mkPiAlgebra ℂ (Fin k)
        (Jets (Fin k) H)).compLinearMap fun i => (rename (R := ℂ) fun b => (i, b)).toLinearMap) =
      (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap fun i => onMonomials (g i) := by
    refine Module.Basis.ext_multilinear (fun _ => basisMonomials (Fin H) ℂ) fun c => ?_
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply, coe_basisMonomials,
      rename_monomial, ← monomial_sum_one, onMonomials_monomial, one_smul]
    refine Finset.prod_congr rfl fun i _ => congrArg (g i) (Finsupp.ext fun b => ?_)
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_]
    · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective i) _ _
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨b', hb⟩ => hj (congrArg Prod.fst hb)
  exact DFunLike.congr_fun h1 u

/-! ### The test form of the free letters -/

/-- **A letter `P(∂) a` at a vertex**: the vertex, the label `a` and the polynomial `P`. -/
@[ext] structure Placed (n : ℕ) (ν : Type) (H : ℕ) where
  vertex : Fin n
  label : ν
  jet : MvPolynomial (Fin H) ℂ

namespace TestField

variable {ν J σ : Type} [LinearOrder σ] {odd : ν → Bool} (φ : TestField odd H T σ J)
  (x : Fin k → Placed n ν H)

/-- **The test form of the letters** `x i`, for the components `j i` of the test field. -/
def lettersForm (j : Fin k → J) : TestForm n H T := fun y =>
  (∏ i, applyJet (x i).jet (φ.fn (x i).label (j i)) (y (x i).vertex)) •
    partialPull (fun i => (x i).vertex) (φ.differentials (fun i => (x i).label) j)

theorem lettersForm_test (hk : 0 < k) (j : Fin k → J) : IsTestData (φ.lettersForm x j) := by
  have h1 := vertexProduct_test (fun i => applyJet (x i).jet (φ.fn (x i).label (j i)))
    (φ.differentials (fun i => (x i).label) j) hk (fun i => applyJet_smooth _ (φ.smooth _ _))
      (fun i => applyJet_compact _ (φ.compact _ _)) (fun i => (x i).vertex) []
  rwa [show partialJet _ [] _ = φ.lettersForm x j from funext fun y => by
    rw [partialJet_nil, separatedForm, map_smul]
    rfl] at h1

/-- If a component of the test field is zero at one of the letters, the test form is zero. -/
theorem lettersForm_zero {i : Fin k} {j : Fin k → J} (h : φ.fn (x i).label (j i) = 0) :
    φ.lettersForm x j = 0 := by
  funext y
  rw [lettersForm, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, applyJet_zero]; rfl),
    zero_smul]
  rfl

/-- The test form of the letters in terms of the forms of the library. -/
theorem lettersForm_sum (j : Fin k → J) :
    let P := tensorJets fun i => (x i).jet
    φ.lettersForm x j = ∑ d ∈ P.support, P.coeff d • φ.remainderForm (fun i => (x i).label) j
      (fun i => (x i).vertex) (monomialWord d) := by
  funext y
  have h1 (d : Fin k × Fin H →₀ ℕ) : φ.remainderForm (fun i => (x i).label) j
      (fun i => (x i).vertex) (monomialWord d) y = (∏ i, Graph.Defect.letterWord
        (Normal.indices fun b => d (i, b)) (φ.fn (x i).label (j i)) (y (x i).vertex)) •
          partialPull (fun i => (x i).vertex) (φ.differentials (fun i => (x i).label) j) :=
    Defect.Intrinsic.Transfer.separated_many _ _ (fun i => φ.smooth _ _) (fun i => φ.compact _ _)
      _ d y
  simp only [Finset.sum_apply, Pi.smul_apply, h1, smul_smul, ← Finset.sum_smul, lettersForm]
  refine congrArg (· • _) (Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ((onMonomials_tensor
    (fun i d => Graph.Defect.letterWord (Normal.indices d) (φ.fn (x i).label (j i))
      (y (x i).vertex)) fun i => (x i).jet).symm.trans (onMonomials_eq _ _)))
  rw [applyJet_eq, onMonomials_eq]
  rfl

/-- **The sum over the monomials** of a polynomial `Q` on the edges times the polynomials of the
letters, for a function of graphs which is linear in the test form. -/
theorem sum_monomials (hk : 0 < k) (j : Fin k → J) {V : GraphFunction n H T} (hV : V.Linear)
    (s r : Fin m → Fin n) (E : Finset (Fin m)) (Q : Jets (Fin m) H) :
    onMonomials (fun p => V m s r E (shiftWord p) (φ.remainderForm (fun i => (x i).label) j
        (fun i => (x i).vertex) (freeWord p)))
      (rename (Prod.map Sum.inl id) Q * rename (Prod.map Sum.inr id) (tensorJets fun i =>
        (x i).jet) : EdgeJets m (Fin k) H) =
      onMonomials (fun q => V m s r E (monomialWord q) (φ.lettersForm x j)) Q := by
  have hl : Function.Injective (Prod.map (Sum.inl : Fin m → Fin m ⊕ Fin k) (id : Fin H → _)) :=
    Sum.inl_injective.prodMap Function.injective_id
  have hr : Function.Injective (Prod.map (Sum.inr : Fin k → Fin m ⊕ Fin k) (id : Fin H → _)) :=
    Sum.inr_injective.prodMap Function.injective_id
  have h1 (q : Fin m × Fin H →₀ ℕ) (d : Fin k × Fin H →₀ ℕ) : shiftWord
      (q.mapDomain (Prod.map Sum.inl id) + d.mapDomain (Prod.map Sum.inr id)) = monomialWord q := by
    refine congrArg (fun z : Fin m × Fin H →₀ ℕ => (Finsupp.toMultiset z).toList)
      (Finsupp.ext fun x => ?_)
    refine (congrArg₂ (· + ·) (Finsupp.mapDomain_apply_of_injective hl q x)
      (Finsupp.mapDomain_of_notMem_range _ _ ?_)).trans (add_zero _)
    exact fun ⟨y, hy⟩ => Sum.inr_ne_inl (congrArg Prod.fst hy)
  have h2 (q : Fin m × Fin H →₀ ℕ) (d : Fin k × Fin H →₀ ℕ) : freeWord
      (q.mapDomain (Prod.map Sum.inl id) + d.mapDomain (Prod.map Sum.inr id)) = monomialWord d := by
    refine congrArg (fun z : Fin k × Fin H →₀ ℕ => (Finsupp.toMultiset z).toList)
      (Finsupp.ext fun x => ?_)
    refine (congrArg₂ (· + ·) (Finsupp.mapDomain_of_notMem_range _ _ ?_)
      (Finsupp.mapDomain_apply_of_injective hr d x)).trans (zero_add _)
    exact fun ⟨y, hy⟩ => Sum.inl_ne_inr (congrArg Prod.fst hy)
  rw [onMonomials_mul]
  refine congrArg (fun F => onMonomials F Q) (funext fun q => ?_)
  have h3 := φ.lettersForm_test x hk j
  simp only [h1, h2]
  rw [φ.lettersForm_sum] at h3 ⊢
  rw [onMonomials_eq, hV m s r E _ _ _ _ (fun d => φ.remainder_test _ j hk _ _) h3]
  rfl

end TestField

/-! ### The polynomial on the edges -/

section Pairs

variable (u : Fin l → MvPolynomial (Fin H) ℂ)

/-- **The polynomial in the derivatives on the edges**, for the polynomials `A e` and `B e` of the
letters at the two ends of the edge `e`. At the second letter a derivative gets a minus sign. -/
def edgeJets (A B : Fin m → MvPolynomial (Fin H) ℂ) : Jets (Fin m) H :=
  ∏ e, rename (fun b => (e, b)) (A e) * aeval (fun b => -(X (e, b) : Jets (Fin m) H)) (B e)

/-- **The polynomial of a matching** is the product of the polynomial on the edges and of the
polynomials of the free letters. -/
theorem differences_arrange {w : Fin l → Fin (n+1)} (p : Matching w) :
    differences _ _ _ (arrange p (tensorJets u)) =
      (rename (Prod.map Sum.inl id) (edgeJets (fun e => u (ofLex (label p e)).1)
        fun e => u (ofLex (label p e)).2) *
        rename (Prod.map Sum.inr id) (tensorJets (u ∘ freeLabel p)) : EdgeJets _ _ H) := by
  have h0 {α β : Type} (g : α → β) (P : MvPolynomial α ℂ) :
      rename g P = aeval (fun b => (X (g b) : MvPolynomial β ℂ)) P :=
    DFunLike.congr_fun (algHom_ext (f := rename g) fun b => by rw [rename_X, aeval_X]) P
  have h1 : arrange p (tensorJets u) =
      ∏ z : Positions p, rename (fun b => (z, b)) (u (position p z)) := by
    rw [tensorJets, map_prod, ← Equiv.prod_comp (places p)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [arrange, rename_rename, show position p (places p i) = i from
      (places p).symm_apply_apply i]
    rfl
  have h2 (z : Positions p) (P : MvPolynomial (Fin H) ℂ) :
      differences p.val.card (Fin (unused p).card) H (rename (fun b => (z, b)) P) =
        aeval (fun b => Sum.elim (fun e => (X (.inl e, b) : EdgeJets p.val.card _ H))
          (Sum.elim (fun e => -X (.inl e, b)) fun i => X (.inr i, b)) z) P := by
    rw [differences, aeval_rename]
    rfl
  rw [h1, map_prod, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc,
    ← Finset.prod_mul_distrib, edgeJets, tensorJets, map_prod, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · rw [h2, h2, map_mul, rename_rename]
    refine congrArg₂ (· * ·) (h0 _ _).symm ?_
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [map_neg, rename_X]
    rfl
  · rw [h2, rename_rename]
    exact (h0 _ _).symm

end Pairs

end HTProof.Pairing
end
