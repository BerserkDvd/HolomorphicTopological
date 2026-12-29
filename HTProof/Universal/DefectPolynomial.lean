module

public import HTProof.Universal.DefectScalar
public import HTProof.Universal.DefectWord
public import HTProof.Universal.GraphCollisionAction

/-!
# The polynomial of a graph whose vertices collide

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Consider a connected graph with
a vertex on the defect, and let `localValue D G u a` be the limit of the integral over its upper
faces for small Schwinger times, with the test form `a`. This file shows that this limit is given by
a polynomial in the momenta of the vertices:

  `localValue D G u a = action a (mixedPoly D G u t hg hd hc)`   (`local_polynomial`).

A monomial in the momenta acts on a test form by the corresponding holomorphic derivatives in the
positions of the vertices. Then all vertices are put at the same point of the defect, and the
coefficient of the volume form of the defect is integrated over the defect (`action`).

In the polynomial `mixedPoly` the momenta of a vertex on the defect are those along the defect
(`poly_allowed`), and the polynomial is zero if the graph is not tight (`poly_zero`). Total
derivatives along the defect have the integral zero, so different polynomials can have the same
action. The polynomial `mixedPoly` is a choice.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical
variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- The polynomials in the momenta of `n` vertices, with one variable for each vertex and each
holomorphic direction of the bulk. -/
abbrev Momenta (n h r : ℕ) := MvPolynomial (Fin n × Fin (h+r)) ℂ

/-- The polynomials in which the vertices in `D` have only momenta along the defect. -/
def allowedSpan (D : Finset (Fin n)) (h r : ℕ) : Submodule ℂ (Momenta n h r) :=
  Submodule.span ℂ {p | ∃ l : List (Fin n × Fin (h+r)),
    (∀ x ∈ l, Allowed D h r x) ∧ p = variablesOf l}

/-- A point of the defect as a point of the bulk. -/
def embedPoint (r s : ℕ) (z : Space h t) : Space (h+r) (t+s) :=
  (Fin.append z.1 0,Fin.append z.2 0)

/-- If all vertices have the position `z` along the defect and the normal positions are zero, all
vertices are at the point `z` of the defect. -/
theorem merge_diagonal (D : Finset (Fin n)) (z : Space h t) :
    merge D h t r s (fun _ => z,0) = fun _ => embedPoint r s z := by
  funext i
  simp [merge,embedPoint]

/-- **The action of a polynomial in the momenta on a test form.** A monomial acts by holomorphic
derivatives in the positions. All vertices are then put at the same point of the defect, and the
coefficient of the volume form of the defect is integrated over the defect. -/
def action (a : Probe n h t r s) : Module.Dual ℂ (Momenta n h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z : Space h t, positionWord (Finsupp.toMultiset d).toList a.scalar
      (fun _ => embedPoint r s z)

/-- The action of the monomial of a word `l` of derivatives is the integral over the defect of the
derivative of `a.scalar` along `l`, with all vertices at the same point. -/
theorem action_word (a : Probe n h t r s) (l : List (Fin n × Fin (h+r))) :
    action a (variablesOf l) =
    ∫ z : Space h t, positionWord l a.scalar (fun _ => embedPoint r s z) := by
  obtain ⟨d,hd,hl⟩ := variablesOf_monomial l
  rw [hd,← positionWord_perm a.bounded hl]
  exact Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

/-- The derivatives of the coefficients of `a.scalarize v` are those of the function `a.scalar`,
times the coefficients of the volume form of the defect at the vertex `v`. -/
theorem scalarize_word (a : Probe n h t r s) (v : Fin n) (l : List (Fin n × Fin (h+r)))
    (M : Finset (PosDir n (h+r) (t+s))) (x : Positions n (h+r) (t+s)) :
    positionWord l (Form.coeff M (a.scalarize v).a) x =
      positionWord l a.scalar x * Grassmann.coeff M (rootVolume v h t r s) := by
  have hh := positionWord_sum_mul Finset.univ (fun _ : Unit => a.scalar)
    (fun _ => Grassmann.coeff M (rootVolume v h t r s)) (fun _ => a.bounded) l x
  have he : Form.coeff M (a.scalarize v).a = fun y => a.scalar y *
      Grassmann.coeff M (rootVolume v h t r s) := by
    funext y
    simp [Form.coeff,Probe.scalarize]
  rw [he]
  simpa using hh

/-- On the test forms `a.scalarize v`, which consist of a function times the volume form of the
defect at the vertex `v`, every functional in `jetSpan` is the action of a polynomial in the
momenta. -/
theorem polynomial_of_span {p : Probe n h t r s → ℂ} (hp : p ∈ jetSpan D h t r s)
    (v : Fin n) : ∃ P ∈ allowedSpan D h r, ∀ a : Probe n h t r s,
      p (a.scalarize v) = action a P := by
  unfold jetSpan at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨F,hF,rfl⟩ := hp
    obtain ⟨M,l,hl,he⟩ := hF.word
    let c := Grassmann.coeff M (rootVolume v h t r s)
    refine ⟨c • variablesOf l,Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,hl,rfl⟩),?_⟩
    intro a
    rw [diagonal,he,map_smul,smul_eq_mul,action_word,mul_comm,← integral_mul_const]
    simp only [Function.comp_apply,merge_diagonal,scalarize_word,c]
  | zero => exact ⟨0,Submodule.zero_mem _,fun a => (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,hP,hx⟩ := hx
    obtain ⟨Q,hQ,hy⟩ := hy
    exact ⟨P+Q,Submodule.add_mem _ hP hQ,fun a => by rw [Pi.add_apply,hx,hy,map_add]⟩
  | smul c x _ hx =>
    obtain ⟨P,hP,hx⟩ := hx
    exact ⟨c • P,Submodule.smul_mem _ _ hP,fun a => by rw [Pi.smul_apply,hx,map_smul]⟩

variable (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))

/-- There is a polynomial whose action on every test form is the limit `localValue`, and in which
the vertices on the defect have only momenta along the defect. It can be chosen to be zero if the
graph does not satisfy the condition `Laman`. -/
theorem exists_polynomial (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) :
    ∃ P ∈ allowedSpan D h r, (¬ Laman D G h t r s → P = 0) ∧
      ∀ a : Probe n h t r s, localValue D G u a = action a P := by
  by_cases ht : Laman D G h t r s
  · obtain ⟨v,hv⟩ := hd
    obtain ⟨P,hP,hp⟩ := polynomial_of_span
      (local_marked D G u (h := h) (t := t) hg ⟨v,hv⟩ hc).1 v
    exact ⟨P,hP,fun h => (h ht).elim,fun a => (local_scalar u hg hv hc a).trans (hp a)⟩
  · refine ⟨0,Submodule.zero_mem _,fun _ => rfl,fun a => ?_⟩
    rw [map_zero]
    cases m with
    | zero => exact (tendsto_const_nhds (x := (0 : ℂ)) (f :=
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)))).limUnder_eq
    | succ m =>
      let d : Diagram h t r s := ⟨n,m,k,D,hd,G,hg,_,a.test,u⟩
      exact (d.localValue_eq hc a).trans ((d.retest a).collision_zero hc ht)

/-- **The polynomial of a graph** in the momenta of the vertices. Its action on every test form is
the limit `localValue` of the graph (`local_polynomial`). -/
def mixedPoly (t : ℕ) (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) :
    Momenta n h r :=
  (exists_polynomial D G u (t := t) hg hd hc).choose

variable (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)

/-- In the polynomial of a graph the vertices on the defect have only momenta along the defect. -/
theorem poly_allowed :
    mixedPoly D G u t hg hd hc ∈ allowedSpan D h r :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.1

/-- The polynomial is zero if the graph does not satisfy the condition `Laman`. -/
theorem poly_zero (ht : ¬ Laman D G h t r s) :
    mixedPoly D G u t hg hd hc = 0 :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.2.1 ht

/-- **The limit of a graph whose vertices collide** is the action of its polynomial on the test
form. -/
theorem local_polynomial (a : Probe n h t r s) :
    localValue D G u a = action a (mixedPoly D G u t hg hd hc) :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.2.2 a

/-- For a graph as in `Diagram` the limit `Diagram.collision` is the action of its polynomial on its
test form. -/
theorem Diagram.collision_polynomial (d : Diagram h t r s) (hc : 0 < r+s) :
    d.collision = action (⟨d.a,d.test⟩ : Probe d.n h t r s)
      (mixedPoly d.D d.G d.q t d.connected d.marked hc) := by
  rw [← local_polynomial,d.localValue_eq hc]
  rfl

end HTProof.Graph.Defect
end
