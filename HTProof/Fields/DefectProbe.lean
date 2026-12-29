module

public import HTProof.Fields.TestField
public import HTProof.Universal.DefectTestSplit

/-!
# Test fields with a differential normal to the defect

Layer F, for the statements F3 and D4 of `SPEC.md` with a defect (section 7). The local terms on the
defect are obtained by putting all vertices of a graph at one point of the defect. A differential in
a normal direction is zero there. So a product of letters gives zero if one of its letters is taken
from a component of the test field with a normal differential (`normal_vanish`), for example from a
form of top degree on the bulk, if the codimension of the defect is positive (`volume_vanish`). This
also holds after holomorphic derivatives of the letters (`partialJet_vanish`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Grassmann
open scoped Classical

variable {n k m h t r s H T : ℕ} {D : Finset (Fin n)}
  {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool}

/-- Let `a` be a test form in the positions of `k` letters, and let the letter `i` be put at the
vertex `w i`. Let `L` be a homomorphism of algebras which is zero on the values of `a` for all
positions of the letters, after the differentials of the letters at the same vertex have been
identified. Then `L` is also zero on the holomorphic derivatives of `a`, with the letters at the
vertices. -/
theorem partialJet_vanish {A : Type} [LinearOrder A] [Fintype A]
    (L : Grassmann (PosDir n H T) →ₐ[ℂ] Grassmann A)
    (w : Fin k → Fin n) (l : List (Fin k × Fin H)) {a : TestForm k H T}
    (ha : IsTestData a) (hz : ∀ x, L (partialPull w (a x)) = 0) (x) :
    L (partialJet w l a x) = 0 := by
  refine monomial.ext_elem fun I => ?_
  change coeff I (L (partialJet w l a x)) = coeff I 0
  let c := fun M => coeff I (L (partialPull w (monomial M)))
  have he : (fun y => ∑ M, Form.coeff M a y * c M) = fun _ => (0 : ℂ) := by
    funext y
    have hh := congrArg (coeff I) (hz y)
    rw [Form.eq_sum_coeff a y] at hh
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero,c] using hh
  have hx := positionWord_sum_mul Finset.univ (fun M => Form.coeff M a) c
    (fun M => ⟨ha.1 M,ha.2.1 M⟩) l (x ∘ w)
  rw [he,positionWord_zero (Filter.EventuallyEq.rfl) l] at hx
  simpa only [partialJet,map_sum,map_smul,smul_eq_mul,map_zero,c] using hx.symm

/-- A homomorphism of algebras which is zero on one factor is zero on the ordered product. -/
theorem map_ordered_zero {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (L : A →ₐ[ℂ] B) (f : Fin k → A) (i : Fin k) (hi : L (f i) = 0) :
    L (orderedProduct f) = 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [orderedProduct,map_mul]
    cases i using Fin.cases with
    | zero => rw [hi,zero_mul]
    | succ i => rw [ih _ i hi,mul_zero]

/-- A homomorphism of Grassmann algebras which is zero on one generator of a monomial is zero on the
monomial. -/
theorem map_monomial_zero {A B : Type} [LinearOrder A] [Fintype A] [LinearOrder B]
    (L : Grassmann A →ₐ[ℂ] Grassmann B) (M : Finset A) {i : A}
    (hi : i ∈ M) (hz : L (θ i) = 0) : L (monomial M) = 0 := by
  rw [monomial_eq_prod_θ M rfl,map_list_prod]
  apply List.prod_eq_zero
  have hm : i ∈ Set.range (M.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨v,hv⟩ := hm
  exact List.mem_map.mpr ⟨θ i,List.mem_ofFn.mpr ⟨v,by simp [hv]⟩,hz⟩

/-- The pullback of forms in the positions of `n` vertices in the bulk: all vertices are put at the
position of the vertex `v`, and the vertices in `D` are restricted to the defect. -/
def atMark (D : Finset (Fin n)) (m h t r s : ℕ) (v : Fin n) :=
  (Graph.Defect.pullForm D m h t r s).comp
    (partialPull (fun _ : Fin n => v) (H := h+r) (T := t+s))

/-- **A component with a normal differential vanishes on the defect.** Let all vertices be put at a
vertex `v` on the defect. A product of letters with derivatives is zero there if the component
chosen for one letter contains a differential in a normal direction. -/
theorem normal_vanish {v : Fin n} (hv : v ∈ D)
    (φ : TestField odd (h+r) (t+s) σ J)
    (a : Fin k → ι) (j : Fin k → J) (hk : 0 < k) (w : Fin k → Fin n)
    (l : List (Fin k × Fin (h+r))) (i : Fin k) (b : Fin r ⊕ Fin s)
    (hi : Graph.Defect.normal h t r s b ∈ φ.forms (a i) (j i)) (x) :
    atMark D m h t r s v (φ.remainderForm a j w l x) = 0 := by
  let L := atMark D m h t r s v
  refine partialJet_vanish L w l (separated_test _ _ hk (fun i => φ.smooth (a i) (j i))
    (fun i => φ.compact (a i) (j i))) ?_ x
  intro y
  rw [separatedForm,map_smul,map_smul]
  suffices hz : L (partialPull w (φ.differentials a j)) = 0 by rw [hz,smul_zero]
  change (L.comp (partialPull w)) (φ.differentials a j) = 0
  unfold TestField.differentials
  apply map_ordered_zero _ _ i
  apply map_monomial_zero _ _ (Finset.mem_map_of_mem _ hi)
  simp only [L,atMark,AlgHom.comp_apply,partialPull_θ,Graph.Defect.pullForm,posEmbed_θ]
  rw [θ,ExteriorAlgebra.map_apply_ι]
  exact (congrArg (ExteriorAlgebra.ι ℂ) (Graph.Defect.proj_normal
    (m := m) (h := h) (t := t) D hv b)).trans (map_zero _)

/-- A product of letters is zero on the defect if the component chosen for one letter is a form of
top degree on the bulk, and the codimension `r+s` is positive. -/
theorem volume_vanish {v : Fin n} (hv : v ∈ D) (hc : 0 < r+s)
    (φ : TestField odd (h+r) (t+s) σ J)
    (a : Fin k → ι) (j : Fin k → J) (hk : 0 < k) (w : Fin k → Fin n)
    (l : List (Fin k × Fin (h+r))) (i : Fin k) (hi : φ.forms (a i) (j i) = Finset.univ) (x) :
    atMark D m h t r s v (φ.remainderForm a j w l x) = 0 := by
  obtain ⟨b⟩ : Nonempty (Fin r ⊕ Fin s) := Fintype.card_pos_iff.mp (by simpa using hc)
  exact normal_vanish hv φ a j hk w l i b (by rw [hi]; exact Finset.mem_univ _) x

end HTProof.Pairing.Defect
end
