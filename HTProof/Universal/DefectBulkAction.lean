module

public import HTProof.Universal.DefectMarkedAction

/-!
# Unmarked clusters in a mixed exterior

Section 7, U8(d). In this channel the centre ranges over the entire
bulk. Use the original bulk insertion polynomial, with the last
vertex omitted in accordance with HTProof's momentum convention.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory MvPolynomial
open scoped Classical
variable {n m H T h t r s : ℕ}

def bulkAction (g : Positions n H T → ℂ) :
    Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z : Space H T, positionWord (Finsupp.toMultiset d).toList g (fun _ => z)

theorem bulkAction_word {g : Positions n H T → ℂ} (hg : BoundedDerivs g)
    (l : List (Fin n × Fin H)) :
    bulkAction g (variablesOf l) = ∫ z : Space H T, positionWord l g (fun _ => z) := by
  obtain ⟨d,hd,hl⟩ := variablesOf_monomial l
  rw [hd,← positionWord_perm hg hl]
  exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

def nonroot (i : Fin n × Fin H) : Fin (n+1) × Fin H := (i.1.castSucc,i.2)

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

def bulkMass : {n : ℕ} → Grassmann (PosDir n H T) → ℂ
  | 0, _ => 0
  | _+1, b => ∑ I, diagonalVolume I * Grassmann.coeff I b

def bulkPoly (G : Graph n m) (T : ℕ) (q : List (Fin m × Fin H)) :
    MvPolynomial (Fin n × Fin H) ℂ :=
  if G.Laman H T then G.substituteI T q MvPolynomial.X else 0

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

theorem allowed_empty (P : Momenta n h r) : P ∈ allowedSpan (emptySet n) h r := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => exact Submodule.add_mem _ hp hq
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,by simp [Allowed,emptySet],rfl⟩)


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
