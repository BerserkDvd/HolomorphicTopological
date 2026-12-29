module

public import HTProof.Universal.DefectMarkedAction

/-!
# Contraction of a set of vertices in the bulk

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a nonempty set of
vertices in the bulk, such that `Γ[C]` is connected and `τ(Γ[C]) = 0`. When the times of the edges
of `Γ[C]` tend to zero, the vertices in `C` meet at a point, which can be anywhere in the bulk. The
contribution of `C` to the anomaly is that of the bulk: up to a constant factor, the polynomial of
statement U6 for `Γ[C]` acts, by derivatives in the positions of the vertices in `C`, on the product
of the test form and the propagators of the other edges (`Diagram.insertion_bulk`,
`Diagram.bulk_symbol`). It is zero if `Γ[C]` is not a Laman graph. As in U6, the momentum of the
last vertex does not occur in the polynomial (`bulkPoly`).

This is deduced from the case in which the graph has no other vertices (`local_bulkAction`). There
the test form is a function `g` of the positions times a constant form `b`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory MvPolynomial
open scoped Classical
variable {n m H T h t r s : ℕ}

/-- The action of polynomials in the momenta of all vertices on a function `g` of their positions: a
monomial gives the integral over the bulk of the corresponding holomorphic derivative of `g`, with
all vertices at the same point. -/
def bulkAction (g : Positions n H T → ℂ) :
    Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z : Space H T, positionWord (Finsupp.toMultiset d).toList g (fun _ => z)

/-- The action of a product of momenta, given as a word. -/
theorem bulkAction_word {g : Positions n H T → ℂ} (hg : BoundedDerivs g)
    (l : List (Fin n × Fin H)) :
    bulkAction g (variablesOf l) = ∫ z : Space H T, positionWord l g (fun _ => z) := by
  obtain ⟨d,hd,hl⟩ := variablesOf_monomial l
  rw [hd,← positionWord_perm hg hl]
  exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

/-- The momentum of one of the first `n` vertices, as the momentum of a vertex among `n+1`. -/
def nonroot (i : Fin n × Fin H) : Fin (n+1) × Fin H := (i.1.castSucc,i.2)

/-- The action `diagonalJet` of the bulk, in which the last vertex has no momentum, in terms of
`bulkAction`. -/
theorem diagonalJet_bulk {g : Positions (n+1) H T → ℂ} (hg : BoundedDerivs g) (c : ℂ)
    (P : MvPolynomial (Fin n × Fin H) ℂ) :
    diagonalJet (fun x => g x * c) P = c * bulkAction g (rename nonroot P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,hp,hq,map_add,map_add,mul_add]
  | monomial d a =>
    rw [show monomial d a = a • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm c a,diagonalJet_monomial,
      ← variablesOf_list,rename_variablesOf,bulkAction_word hg,mul_comm c,← integral_mul_const]
    apply congrArg (a * ·)
    refine integral_congr_ae (.of_forall fun z => ?_)
    have he := positionWord_sum_mul Finset.univ (fun _ : Unit => g) (fun _ => c)
      (fun _ => hg) ((Finsupp.toMultiset d).toList.map nonroot) (fun _ => z)
    rw [← positionWord_castSucc]
    simp only [Fintype.sum_unique] at he
    exact he

/-- The coefficient of the volume of one point in the constant form `b`, after the differentials of
all positions are identified, with the sign and the normalization of the term of the whole graph in
the bulk. -/
def bulkMass : {n : ℕ} → Grassmann (PosDir n H T) → ℂ
  | 0, _ => 0
  | _+1, b => ∑ I, diagonalVolume I * Grassmann.coeff I b

/-- The polynomial of statement U6 for the graph `G` and the word `q` of derivatives in the shifts,
as a polynomial in the momenta of all vertices. It is zero if `G` is not a Laman graph. -/
def bulkPoly (G : Graph n m) (T : ℕ) (q : List (Fin m × Fin H)) :
    MvPolynomial (Fin n × Fin H) ℂ :=
  if G.Laman H T then G.substituteI T q MvPolynomial.X else 0

/-- **The limit of the upper faces at small scales, without vertices on the defect**, for a test
form which is a function `g` times a constant form `b`: the polynomial `bulkPoly` acts on `g`. -/
theorem local_bulkAction (G : Graph n m) (q : List (Fin m × Fin (h+r)))
    (B : Probe n h t r s) (hg : G.Connected) (hc : 0 < r+s)
    {b : Grassmann (PosDir n (h+r) (t+s))} {g : Positions n (h+r) (t+s) → ℂ}
    (hf : BoundedDerivs g) (he : ∀ x, B.a x = g x • b) :
    localValue (emptySet n) G q.get B = bulkMass b * bulkAction g (bulkPoly G (t+s) q) := by
  cases m with
  | zero =>
    have hz : bulkPoly G (t+s) q = 0 := by
      unfold bulkPoly
      split
      · cases n <;> rfl
      · rfl
    rw [hz,map_zero,mul_zero]
    exact (tendsto_const_nhds (x := (0 : ℂ)) (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))).limUnder_eq
  | succ m =>
    cases n with
    | zero => exact Fin.elim0 (G.src 0)
    | succ n =>
      have hd : 0 < h+r+(t+s) := by omega
      rw [localValue,(bulk_limit G q.get B hg hd).limUnder_eq,wholeTerm,bulkPoly]
      split
      case isFalse => rw [map_zero,mul_zero]
      have hr : aeval (R := ℂ) (fun i : Fin n × Fin (h+r) => MvPolynomial.X (nonroot i)) =
          rename nonroot := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [aeval_X,rename_X]
      rw [substituteI]
      change _ = bulkMass b * bulkAction g
        (aeval (fun i : Fin n × Fin (h+r) => MvPolynomial.X (nonroot i)) _)
      rw [hr,diagonalAction,LinearMap.sum_apply,bulkMass,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I _
      have hx : Form.coeff I B.a = fun x => g x * Grassmann.coeff I b := by
        funext x
        rw [Form.coeff,he,map_smul,smul_eq_mul]
      rw [LinearMap.smul_apply,smul_eq_mul,hx,diagonalJet_bulk hf,mul_assoc]

/-- If no vertex lies on the defect, derivatives in all directions are allowed. -/
theorem allowed_empty (P : Momenta n h r) : P ∈ allowedSpan (emptySet n) h r := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => exact Submodule.add_mem _ hp hq
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,by simp [Allowed,emptySet],rfl⟩)


/-- The action `bulkAction` is the action `orbitAction` for the space of all translations of the
bulk. -/
theorem bulk_orbit {D C : Finset (Fin n)}
    (O : Orbit (innerMarks D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (g : Positions C.card (h+r) (t+s) → ℂ) :
    bulkAction g = orbitAction D C O volume g := by
  simp only [orbitAction,bulkAction,ho]

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n)) (hc : 0 < r+s)
  (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
  (hg : (d.G.induced C).Connected) (hd : innerMarks d.D C = emptySet C.card)

include hc ht hn hg hd

/-- **The contribution of a set `C` of vertices in the bulk** at fixed times of the other edges is,
up to a constant factor, the action of the polynomial `bulkPoly` of `Γ[C]` on the test form times
the propagators of the other edges. -/
theorem insertion_bulk
    (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (b : Grassmann (PosDir C.card (h+r) (t+s)))
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (hy : Normalized (innerMarks d.D C) (d.G.induced C) b y)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion C τ = d.relativeFactor C * (bulkMass b *
      exteriorAction d.D d.G C d.q d.a y τ O volume
        (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  obtain ⟨B,g,hr,hB,hf,hp⟩ := exterior_probe d.D d.G C d.q d.a y τ O volume
    d.connected d.test hτ b
  have ha (P : Momenta C.card h r) : P ∈ allowedSpan (innerMarks d.D C) h r := by
    rw [hd]
    exact allowed_empty P
  rw [d.insertion_of_probe C hc ht hn hg τ hτ hy hr,← hp _ (ha _),← bulk_orbit O ho]
  congr 1
  rw [hd,local_bulkAction _ _ B hg hc hf hB]

/-- There are a space `O` of all translations of the bulk and constant forms `b` and `y`, such that
the formula of `insertion_bulk` holds for all positive times of the other edges. -/
theorem bulk_symbol :
    ∃ (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s)))
      (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s)),
      (∀ z, O.e z = z) ∧ Normalized (innerMarks d.D C) (d.G.induced C) b y ∧
      ∀ τ : ↥(d.G.edgeSet C)ᶜ → ℝ, (∀ i, 0 < τ i) →
        d.insertion C τ = d.relativeFactor C * (bulkMass b *
          exteriorAction d.D d.G C d.q d.a y τ O volume
            (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  have ht' : tau (innerMarks d.D C) (d.G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ ht'
  have ho : ∃ O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s)), ∀ z, O.e z = z := by
    rw [hd]
    obtain ⟨O,_,ho⟩ := bulkOrbit_exists (h := h) (t := t) (r := r) (s := s)
      (⟨0,Finset.card_pos.mpr hn⟩ : Fin C.card)
    exact ⟨O,ho⟩
  obtain ⟨O,ho⟩ := ho
  exact ⟨O,b,y,ho,hy,d.insertion_bulk C hc ht hn hg hd O ho b y hy⟩

end Diagram
end HTProof.Graph.Defect
end
