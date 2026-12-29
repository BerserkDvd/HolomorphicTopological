module

public import HTProof.Universal.DefectBerezin
public import HTProof.Universal.DefectFactors
public import HTProof.Universal.DefectRank

/-!
# The differentials along the defect and normal to it

Layer U, for statement U8 of `SPEC.md` with a defect (section 7). The defect `ℂ^h × ℝ^t` lies in the
bulk `ℂ^(h+r) × ℝ^(t+s)`, and the vertices in `D` lie on the defect. Their normal coordinates are
zero, and so are the differentials of these coordinates. The other differentials of the positions
and those of the Schwinger times form the set `Dir D m h t r s`. Two injective maps go into this
set:

* `leftDir` includes the differentials of the positions of all vertices along the defect, and those
  of the times;
* `rightDir` includes the differentials of the normal positions of the vertices in the bulk, and
  those of the times.

Only the differentials of the times lie in both images (`left_pos`, `right_pos`). The linear maps
`tangentForms` and `normalForms` of `DefectFactors.lean` are the linear extensions of the two maps
(`left_eq`, `right_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n p m h t r s H T : ℕ} (D : Finset (Fin n))

/-- A direction along the defect is not a normal direction. -/
theorem complementary (i : Fin h ⊕ Fin t) (j : Fin r ⊕ Fin s) :
    tangent h t r s i ≠ normal h t r s j := by
  have hn {a b : ℕ} (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := by
    intro he
    have hh : x.val = a + y.val := congrArg Fin.val he
    omega
  change Sum.map (Fin.castAdd r) (Fin.castAdd s) i ≠ Sum.map (Fin.natAdd h) (Fin.natAdd t) j
  cases i <;> cases j <;> simp [hn]

variable (v : Fin p → Fin n) (i : Fin H → Fin (h+r)) (j : Fin T → Fin (t+s))
  (hv : Function.Injective v) (hi : Function.Injective i) (hj : Function.Injective j)
  (hk : ∀ w a, Kept D (pos (v w) (Sum.map i j a) : J n m h t r s))

/-- The map of differentials given by a map `v` of the vertices, a map `i` of the holomorphic
directions and a map `j` of the topological directions. The differentials of the times are mapped to
themselves. By the hypothesis `hk` the images lie in the set `Dir D m h t r s`. -/
def includeDir (hk : ∀ w a, Kept D (pos (v w) (Sum.map i j a) : J n m h t r s)) :
    GraphDir p m H T → Dir D m h t r s := fun u =>
  match ofLex u with
  | .inl b => ⟨pos (v (ofLex b).1) (Sum.map i j (ofLex (ofLex b).2)),hk _ _⟩
  | .inr e => ⟨time e,fun w _ _a => (pos_ne_time w _ e).symm⟩

include hv hi hj in
/-- If `v`, `i` and `j` are injective, so is the map of differentials. -/
theorem incl_injective : Function.Injective (includeDir D v i j hk) := by
  intro x y he
  have eq := congrArg Subtype.val he
  rcases GraphDir.cases x with ⟨a,c,rfl⟩ | ⟨e,rfl⟩ <;>
    rcases GraphDir.cases y with ⟨b,d,rfl⟩ | ⟨f,rfl⟩
  · obtain ⟨h1,h2⟩ := pos_inj.mp eq
    have h3 : c = d := ofLex.injective (hi.sumMap hj h2)
    exact pos_inj.mpr ⟨hv h1,h3⟩
  · exact False.elim (pos_ne_time _ _ _ eq)
  · exact False.elim (pos_ne_time _ _ _ eq.symm)
  · rw [time_inj.mp eq]

include hv hi hj in
/-- The linear map `embed` is the linear extension of `includeDir`. -/
theorem embed_eq : embed D m h t r s v i j = extLin (includeDir D v i j hk) := by
  apply (Pi.basisFun ℂ (GraphDir p m H T)).ext
  intro u
  rw [Pi.basisFun_apply,extLin_single (incl_injective D v i j hv hi hj hk)]
  have he (z : Dir D m h t r s) :
      proj D m h t r s (Pi.single z.val 1) = Pi.single z 1 := by
    funext w
    change (Pi.single z.val 1 : J n m h t r s → ℂ) w.val = _
    by_cases hw : w = z
    · simp [hw]
    · rw [Pi.single_eq_of_ne hw,Pi.single_eq_of_ne (mt Subtype.ext hw)]
  rcases GraphDir.cases u with ⟨a,c,rfl⟩ | ⟨e,rfl⟩
  · change embed D m h t r s v i j (posVec a c) = _
    rw [embed_pos]
    exact he (includeDir D v i j hk (pos a c))
  · change embed D m h t r s v i j (timeVec e) = _
    rw [embed_time]
    exact he (includeDir D v i j hk (time e))

/-- The differentials of the positions of all vertices along the defect and of the times, as
differentials on the configurations with the vertices in `D` on the defect. -/
def leftDir (m h t r s : ℕ) : GraphDir n m h t → Dir D m h t r s :=
  includeDir D id (Fin.castAdd r) (Fin.castAdd s)
    (fun _ a _ _ b he => complementary a b (pos_inj.mp he).2)

/-- The differentials of the normal positions of the vertices in the bulk and of the times, as
differentials on the configurations with the vertices in `D` on the defect. The vertices in the bulk
are numbered by `outerVertex D`. -/
def rightDir (m h t r s : ℕ) : GraphDir Dᶜ.card m r s → Dir D m h t r s :=
  includeDir D (fun j => (outerVertex D j).val) (Fin.natAdd h) (Fin.natAdd t)
    (fun w _ _ hz _ he => Finset.mem_compl.mp (outerVertex D w).prop ((pos_inj.mp he).1.symm ▸ hz))

/-- The map `leftDir` is injective. -/
theorem left_inj : Function.Injective (leftDir D m h t r s) :=
  incl_injective _ _ _ _ Function.injective_id (Fin.castAdd_injective _ _)
    (Fin.castAdd_injective _ _) _

/-- The map `rightDir` is injective. -/
theorem right_inj : Function.Injective (rightDir D m h t r s) :=
  incl_injective _ _ _ _ (Subtype.val_injective.comp (outerVertex D).injective)
    (Fin.natAdd_injective _ _) (Fin.natAdd_injective _ _) _

/-- The linear map `tangentForms` is the linear extension of `leftDir`. -/
theorem left_eq : tangentForms D m h t r s = extLin (leftDir D m h t r s) :=
  embed_eq _ _ _ _ Function.injective_id (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _) _

/-- The linear map `normalForms` is the linear extension of `rightDir`. -/
theorem right_eq : normalForms D m h t r s = extLin (rightDir D m h t r s) :=
  embed_eq _ _ _ _ (Subtype.val_injective.comp (outerVertex D).injective)
    (Fin.natAdd_injective _ _) (Fin.natAdd_injective _ _) _

/-- The differential of a position along the defect is not in the image of `rightDir`. -/
theorem left_pos (w : Fin n) (u : Fin h ⊕ₗ Fin t) (k) :
    leftDir D m h t r s (pos w u) ≠ rightDir D m h t r s k := by
  intro he
  have hh := congrArg Subtype.val he
  rcases GraphDir.cases k with ⟨a,b,rfl⟩ | ⟨e,rfl⟩
  · exact complementary (ofLex u) (ofLex b) (pos_inj.mp hh).2
  · exact pos_ne_time _ _ _ hh

/-- The differential of a normal position is not in the image of `leftDir`. -/
theorem right_pos (w : Fin Dᶜ.card) (u : Fin r ⊕ₗ Fin s) (k) :
    rightDir D m h t r s (pos w u) ≠ leftDir D m h t r s k := by
  intro he
  rcases GraphDir.cases k with ⟨a,b,rfl⟩ | ⟨e,rfl⟩
  · exact left_pos D _ _ _ he.symm
  · exact pos_ne_time _ _ _ (congrArg Subtype.val he)

end HTProof.Graph.Defect
end
