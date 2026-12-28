module

public import HTProof.Universal.DefectWord

/-!
# The mixed momentum polynomial

Section 7, U8(d). The collision acts on arbitrary probes by a single
polynomial in holomorphic momenta followed by integration over the defect.
Choose a representative in the span of allowed words. The choice need
not be unique because total tangential derivatives integrate to zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical
variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}

abbrev Momenta (n h r : ℕ) := MvPolynomial (Fin n × Fin (h+r)) ℂ

def allowedSpan (D : Finset (Fin n)) (h r : ℕ) : Submodule ℂ (Momenta n h r) :=
  Submodule.span ℂ {p | ∃ l : List (Fin n × Fin (h+r)),
    (∀ x ∈ l, Allowed D h r x) ∧ p = variablesOf l}

def embedPoint (r s : ℕ) (z : Space h t) : Space (h+r) (t+s) :=
  (Fin.append z.1 0,Fin.append z.2 0)

theorem merge_diagonal (D : Finset (Fin n)) (z : Space h t) :
    merge D h t r s (fun _ => z,0) = fun _ => embedPoint r s z := by
  funext i
  simp [merge,embedPoint]

def action (a : Probe n h t r s) : Module.Dual ℂ (Momenta n h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z : Space h t, positionWord (Finsupp.toMultiset d).toList a.scalar
      (fun _ => embedPoint r s z)

theorem action_word (a : Probe n h t r s) (l : List (Fin n × Fin (h+r))) :
    action a (variablesOf l) =
    ∫ z : Space h t, positionWord l a.scalar (fun _ => embedPoint r s z) := by
  obtain ⟨d,hd,hl⟩ := variablesOf_monomial l
  rw [hd,← positionWord_perm a.bounded hl]
  exact Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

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

def mixedPoly (t : ℕ) (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) :
    Momenta n h r :=
  (exists_polynomial D G u (t := t) hg hd hc).choose

variable (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)

theorem poly_allowed :
    mixedPoly D G u t hg hd hc ∈ allowedSpan D h r :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.1

theorem poly_zero (ht : ¬ Laman D G h t r s) :
    mixedPoly D G u t hg hd hc = 0 :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.2.1 ht

theorem local_polynomial (a : Probe n h t r s) :
    localValue D G u a = action a (mixedPoly D G u t hg hd hc) :=
  (exists_polynomial D G u (t := t) hg hd hc).choose_spec.2.2 a

theorem Diagram.collision_polynomial (d : Diagram h t r s) (hc : 0 < r+s) :
    d.collision = action (⟨d.a,d.test⟩ : Probe d.n h t r s)
      (mixedPoly d.D d.G d.q t d.connected d.marked hc) := by
  rw [← local_polynomial,d.localValue_eq hc]
  rfl

end HTProof.Graph.Defect
end
