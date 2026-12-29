module

public import HTProof.Universal.DefectJetSpan
public import HTProof.Universal.GraphPartialJet

/-!
# Derivatives on the configurations as derivatives in the bulk

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The contribution of the whole
graph is a linear combination of integrals over the defect of derivatives of the coefficients of the
test form. The derivatives are taken on the space of the configurations, in the tangential positions
of all vertices and the normal positions of the vertices in the bulk (`Derived`). Here they are
written as words of holomorphic derivatives of the test form in the positions in the bulk
(`Derived.word`). Each derivative in such a word belongs to a pair of a vertex and a direction. The
pair is allowed: the direction is along the defect if the vertex is on the defect (`Allowed`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory
open scoped Classical
variable {n h t r s : ℕ} (D : Finset (Fin n))

/-- The tangential directions are not normal ones. -/
theorem disjoint_indices (i : Fin h) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd h j := by
  intro he
  have hh : i.val = h + j.val := congrArg Fin.val he
  omega

/-- The configuration in which only the complex tangential coordinate `a` of the vertex `i` is not
zero, as positions in the bulk. -/
theorem merge_tangent (i : Fin n) (a : Fin h) (c : ℂ) :
    merge D h t r s (Pi.single i (Pi.single a c,0),0) =
      Pi.single i (Pi.single (Fin.castAdd r a) c,0) := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Prod.ext <;> ext b <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) b <;>
      simp [merge,Pi.single_apply,disjoint_indices _ _ |>.symm,Fin.castAdd_inj]
  · apply Prod.ext <;> ext b <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) b <;>
      simp [merge,hj]

/-- The configuration in which only the complex normal coordinate `a` of the vertex number `i` in
the bulk is not zero, as positions in the bulk. -/
theorem merge_normal (i : Fin Dᶜ.card) (a : Fin r) (c : ℂ) :
    merge D h t r s (0,Pi.single i (Pi.single a c,0)) =
      Pi.single (outerVertex D i).val (Pi.single (Fin.natAdd h a) c,0) := by
  funext j
  by_cases hj : j ∈ D
  · have hne : j ≠ (outerVertex D i).val :=
      fun he => Finset.mem_compl.mp (outerVertex D i).prop (he ▸ hj)
    apply Prod.ext <;> ext b <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) b <;>
      simp [merge,pinned_zero D _ hj,hne]
  obtain ⟨w,hw⟩ := (outerVertex D).surjective ⟨j,Finset.mem_compl.mpr hj⟩
  have he : (outerVertex D w).val = j := congrArg Subtype.val hw
  subst j
  by_cases hi : w = i
  · subst w
    apply Prod.ext <;> ext b <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) b <;>
      simp [merge,anchorPos_castSucc,Pi.single_apply,disjoint_indices,Fin.natAdd_inj]
  · have hne : (outerVertex D w).val ≠ (outerVertex D i).val :=
      fun he => hi ((outerVertex D).injective (Subtype.ext he))
    apply Prod.ext <;> ext b <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) b <;>
      simp [merge,anchorPos_castSucc,hi,hne]

variable {f : Positions n (h+r) (t+s) → ℂ}

/-- A holomorphic derivative in a tangential position is the restriction of a holomorphic derivative
in the bulk. -/
theorem tangent_word (hf : BoundedDerivs f) (i : Fin n) (a : Fin h) :
    tangential i a (f ∘ merge D h t r s) =
      wirt i (Fin.castAdd r a) f ∘ merge D h t r s := by
  funext x
  have hf' := hf.1.differentiable (by simp) (merge D h t r s x)
  have hd := (hf'.hasFDerivAt.comp x (merge D h t r s).hasFDerivAt).fderiv
  simp only [tangential,holo,hd,ContinuousLinearMap.comp_apply,merge_tangent,
    Function.comp_apply,wirt]

/-- A holomorphic derivative in a normal position is the restriction of a holomorphic derivative in
the bulk. -/
theorem normal_word (hf : BoundedDerivs f) (i : Fin Dᶜ.card) (a : Fin r) :
    normalDeriv i a (f ∘ merge D h t r s) =
      wirt (outerVertex D i).val (Fin.natAdd h a) f ∘ merge D h t r s := by
  funext x
  have hf' := hf.1.differentiable (by simp) (merge D h t r s x)
  have hd := (hf'.hasFDerivAt.comp x (merge D h t r s).hasFDerivAt).fderiv
  simp only [normalDeriv,holo,hd,ContinuousLinearMap.comp_apply,merge_normal,
    Function.comp_apply,wirt]

/-- The condition on a pair `x` of a vertex and a holomorphic direction of the bulk: if the vertex
is on the defect, the direction is along the defect. -/
def Allowed (h r : ℕ) (x : Fin n × Fin (h+r)) := x.1 ∈ D → x.2.val < h

variable {D}

/-- **Every derivative on the configurations is a word in the bulk**: it is the restriction of a
word of allowed holomorphic derivatives of one coefficient of the test form. -/
theorem Derived.word {F : Coefficient D h t r s} (hf : Derived D F) :
    ∃ (M : Finset (PosDir n (h+r) (t+s))) (l : List (Fin n × Fin (h+r))),
      (∀ x ∈ l, Allowed D h r x) ∧
        ∀ b, F b = positionWord l (Form.coeff M b.a) ∘ merge D h t r s := by
  induction hf with
  | coeff M => exact ⟨M,[],by simp,fun b => rfl⟩
  | tangent hf i a ih =>
    obtain ⟨M,l,hl,he⟩ := ih
    refine ⟨M,l ++ [(i,Fin.castAdd r a)],?_,fun b => ?_⟩
    · simp only [List.mem_append,List.mem_singleton]
      rintro x (hx|rfl)
      · exact hl x hx
      · exact fun _ => a.isLt
    · have hb : BoundedDerivs (Form.coeff M b.a) := ⟨b.test.1 M,b.test.2.1 M⟩
      dsimp only
      rw [he b,tangent_word D (hb.positionWord l)]
      simp only [positionWord,List.foldl_append,List.foldl_cons,List.foldl_nil]
  | normal hf i a ih =>
    obtain ⟨M,l,hl,he⟩ := ih
    refine ⟨M,l ++ [((outerVertex D i).val,Fin.natAdd h a)],?_,fun b => ?_⟩
    · simp only [List.mem_append,List.mem_singleton]
      rintro x (hx|rfl)
      · exact hl x hx
      · exact fun hi => (Finset.mem_compl.mp (outerVertex D i).prop hi).elim
    · have hb : BoundedDerivs (Form.coeff M b.a) := ⟨b.test.1 M,b.test.2.1 M⟩
      dsimp only
      rw [he b,normal_word D (hb.positionWord l)]
      simp only [positionWord,List.foldl_append,List.foldl_cons,List.foldl_nil]

end HTProof.Graph.Defect
end
