module

public import HTProof.Fields.IntrinsicSymbol
public import HTProof.Fields.IntrinsicStokes

/-!
# Mixed part of the defect Maurer–Cartan operator

Section 7, D3. Sum the connected two-colour symbols with both
kinds of vertex present. The pure defect contribution with its
own propagators is accounted for separately by the defect theory.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator JetWord Koszul Graph TensorProduct
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)

section Term
variable (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField G.odd (h+r) (t+s) σ J) (T : TestField A.odd h t σ J)
  (ω : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

def etaTerm (p : Matching (JetWord.owner x)) : Local G.odd A r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let y := JetWord.labels x
    let C := colors D (JetWord.owner x) y p
    (ω D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D (JetWord.owner x) y) p) •
      (realize A (y ∘ freeLabel p) hp.2 G.odd
        (outputSymbol D hd hu (freeOwner p) (graph p) hp.1 C (allowed D _ y p) hc t
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ))
  else 0

theorem etaTerm_eq (p : Matching (JetWord.owner x)) :
    (term D hd hu G A (ambientTest G A F T) ω ℏ x u c p).collision =
      (integral G.odd A F T).rTensor R (etaTerm D hd hu hc G A ω ℏ x u c p) := by
  unfold term etaTerm
  split
  · dsimp only
    rw [Graph.Defect.Intrinsic.Series.collision,map_smul,map_smul,LinearMap.rTensor_tmul]
    exact congrArg (_ • ·) (output_symbol_eq D hd hu _ _ _ _ _ hc G A _ _ _ F T _)
  · rw [Graph.Defect.Intrinsic.Series.collision,map_zero,map_zero]

end Term

def obstruction : Response σ R := (expansion φ ψ B Y χ P.bound).collision

theorem obstruction_eq {b : ℕ} (hb : P.ideal^b = ⊥) (hc : 0 < r+s) :
    obstruction φ ψ B Y χ =
      ∑ d ∈ (expansion φ ψ B Y χ b).support.filter (fun d => d.Tight),
        d.collision • expansion φ ψ B Y χ b d := by
  rw [obstruction,independent φ ψ B Y χ P.nil hb]
  exact Graph.Defect.Intrinsic.Series.collision_eq _ hc

variable (hc : 0 < r+s)

def etaTuple (e : Fin (n+1) → B.Index ⊕ Y.Index) : Local G.odd A r ⊗[ℂ] R :=
  if hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    ∑ p, etaTerm (marked e) hd.1 hd.2 hc G A χ P.hbar
      (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

def etaOrder (k : ℕ) : Local G.odd A r ⊗[ℂ] R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, etaTuple B Y χ hc e

def mixedEta : Local G.odd A r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), etaOrder B Y χ hc k

/-- Every term of the mixed sum has a vertex of each kind. -/
theorem mixedEta_eq_zero (he : IsEmpty B.Index ∨ IsEmpty Y.Index) : mixedEta B Y χ hc = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [etaOrder, Finset.sum_eq_zero, smul_zero]
  intro e _
  refine dite_eq_right ?_
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rcases he with he | he
  · cases h' : e j with
    | inl b => exact he.elim b
    | inr y => simp [marked, h'] at hj
  · cases h' : e i with
    | inl b => simp [marked, h'] at hi
    | inr y => exact he.elim y

theorem etaTuple_eq (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    (tuple φ ψ B Y χ e).collision =
      (integral G.odd A φ ψ).rTensor R (etaTuple B Y χ hc e) := by
  unfold tuple etaTuple
  split
  · simp only [Graph.Defect.Intrinsic.Series.collision,map_sum]
    exact Finset.sum_congr rfl fun p _ => etaTerm_eq _ _ _ hc G A φ ψ _ _ _ _ _ p
  · rw [Graph.Defect.Intrinsic.Series.collision,map_zero,map_zero]

theorem obstruction_eta :
    obstruction φ ψ B Y χ = (integral G.odd A φ ψ).rTensor R (mixedEta B Y χ hc) := by
  simp only [obstruction,expansion,order,mixedEta,etaOrder,
    Graph.Defect.Intrinsic.Series.collision,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun z : Response σ R => (Nat.factorial (k+2) : ℂ)⁻¹ • z)
    (Finset.sum_congr rfl fun e _ => etaTuple_eq φ ψ B Y χ hc e)

end HTProof.Pairing.Defect.Intrinsic
end
