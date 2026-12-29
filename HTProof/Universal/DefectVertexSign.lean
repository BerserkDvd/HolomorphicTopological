module

public import HTProof.Analysis.TopBijection
public import HTProof.Universal.DefectDirSum

/-!
# The sign of a permutation of the vertices of a graph with a defect

Layer U, for statement U4(a) of `SPEC.md` with a defect (section 7). On the positions with the
vertices `D` on the defect a vertex in the bulk has `h+r+t+s` differentials, and a vertex on the
defect only the `h+t` tangential ones (`width`). A permutation `π` of the vertices which maps `D` to
`E` permutes these blocks of differentials and leaves those of the times unchanged (`changeDir`). So
it multiplies the top coefficient of a form by `(-1)^N`, where `N` is the sum of the products of the
widths of two vertices over the pairs whose order is reversed by `π` (`vertexInv`, `top_vertices`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

/-- The bijection between the differentials on the configurations with the vertices `D` on the
defect and those for `E`: the differentials of the position of `v` go to those of `π v`, and those
of the times are fixed. -/
def changeDir (m h t r s : ℕ) (he : ∀ i, π i ∈ E ↔ i ∈ D) :
    Dir D m h t r s ≃ Dir E m h t r s where
  toFun i := ⟨permDirV π.symm i.val,by
    rcases i with ⟨i,hi⟩
    rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨e,rfl⟩
    · exact (kept_pos _ _ _).mpr fun hv => (kept_pos _ _ _).mp hi ((he v).mp hv)
    · exact fun _ _ _ h => pos_ne_time _ _ _ h.symm⟩
  invFun i := ⟨permDirV π i.val,by
    rcases i with ⟨i,hi⟩
    rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨e,rfl⟩
    · exact (kept_pos _ _ _).mpr fun hv => (kept_pos _ _ _).mp hi
        (by simpa using (he (π.symm v)).mpr hv)
    · exact fun _ _ _ h => pos_ne_time _ _ _ h.symm⟩
  left_inv := by
    rintro ⟨i,hi⟩
    apply Subtype.ext
    rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨e,rfl⟩
    · change pos (π.symm (π v)) a = _
      rw [π.symm_apply_apply]
    · rfl
  right_inv := by
    rintro ⟨i,hi⟩
    apply Subtype.ext
    rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨e,rfl⟩
    · change pos (π (π.symm v)) a = _
      rw [π.apply_symm_apply]
    · rfl

/-- The sum of the products `width i * width j` over the pairs of vertices whose order is reversed
by the permutation `π`. -/
def vertexInv (h t r s : ℕ) : ℕ :=
  ∑ i, ∑ j, if j < i ∧ π i < π j then width D h t r s i * width D h t r s j else 0

/-- The number of the pairs of differentials whose order is reversed is `vertexInv`. -/
theorem reversal_count :
    reversals (changeDir D E π m h t r s he) = vertexInv D π h t r s := by
  let p := changeDir D E π m h t r s he
  have a (v w : Fin n) (x : AtVertex D h t r s v) (y : AtVertex D h t r s w) :
      (posDir D m w y < posDir D m v x ∧ p (posDir D m v x) < p (posDir D m w y)) ↔
        w < v ∧ π v < π w := by
    change ((pos w y.val : J n m h t r s) < pos v x.val ∧
      (pos (π v) x.val : J n m h t r s) < pos (π w) y.val) ↔ _
    rcases lt_trichotomy w v with hw|rfl|hw
    · have h₁ : (pos w y.val : J n m h t r s) < pos v x.val :=
        Sum.Lex.inl (Prod.Lex.left _ _ hw)
      rcases lt_or_gt_of_ne (π.injective.ne hw.ne) with hh|hh
      · have h₂ : (pos (π w) y.val : J n m h t r s) < pos (π v) x.val :=
          Sum.Lex.inl (Prod.Lex.left _ _ hh)
        simp [h₂.not_gt,hh.not_gt]
      · exact iff_of_true ⟨h₁,Sum.Lex.inl (Prod.Lex.left _ _ hh)⟩ ⟨hw,hh⟩
    · simp [pos,Prod.Lex.lt_iff]
      exact le_of_lt
    · have h₁ : (pos v x.val : J n m h t r s) < pos w y.val :=
        Sum.Lex.inl (Prod.Lex.left _ _ hw)
      simp [h₁.not_gt,hw.not_gt]
  have b (e : Fin m) (v : Fin n) (x : AtVertex D h t r s v) :
      ¬ clockDir D h t r s e < posDir D m v x := (show posDir D m v x <
        clockDir D h t r s e from Sum.Lex.sep _ _).not_gt
  have c (e : Fin m) (v : Fin n) (x : AtVertex D h t r s v) :
      ¬ p (clockDir D h t r s e) < p (posDir D m v x) := (show p (posDir D m v x) <
        p (clockDir D h t r s e) from Sum.Lex.sep _ _).not_gt
  have d (e f : Fin m) :
      ¬ (clockDir D h t r s f < clockDir D h t r s e ∧
        p (clockDir D h t r s e) < p (clockDir D h t r s f)) := fun h => lt_asymm h.1 h.2
  change reversals p = _
  rw [reversals,dir_sum,vertexInv]
  simp only [dir_sum D,a,b,c,d,and_false,false_and,ite_false,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp_all only [Finset.sum_const,Finset.card_univ,
    smul_eq_mul,vertex_card,mul_one,mul_zero]

include he in
/-- **The sign of a permutation of the vertices**: it multiplies the top coefficient of a form by
`(-1)^N`, with `N = vertexInv D π`. -/
theorem top_vertices (x : Grassmann (J n m h t r s)) :
    top E m h t r s (relabel (permDirV π) x) =
      (-1 : ℂ)^vertexInv D π h t r s * top D m h t r s x := by
  let p := changeDir D E π m h t r s he
  have hp : (ExteriorAlgebra.map (proj E m h t r s)).comp (relabel (permDirV π)) =
      (relabel p.symm).comp (ExteriorAlgebra.map (proj D m h t r s)) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,
      relabel_ι,ExteriorAlgebra.map_apply_ι]
    rfl
  have hcard : E = D.map π.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    simp [he]
  have hn : normalization E h r = normalization D h r := by
    simp [normalization,hcard,Finset.card_compl]
  simp only [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,smul_eq_mul]
  rw [← AlgHom.comp_apply,hp,AlgHom.comp_apply,bijection_top,reversal_count,hn,mul_left_comm]

end HTProof.Graph.Defect
end
