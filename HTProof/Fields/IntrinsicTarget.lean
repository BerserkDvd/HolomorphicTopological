module

public import HTProof.Fields.IntrinsicDegree
public import HTProof.Fields.IntrinsicEquations

/-!
# The mixed operation takes values in odd defect couplings

Section 7, F2. Projecting to the allowed normal jets either kills
the monomial or preserves the parity of every surviving field.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator Koszul Graph TensorProduct MvPolynomial
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s k n m : ℕ}
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (hd : 0 < h+t) (hc : 0 < r+s)

theorem defect_degree (odd : ι → Bool) (A : PairingData κ h t) (x : JetWord (Label ι κ r) h) :
    JetWord.degree (Sum.elim odd A.odd) (defectWord x) = JetWord.degree (theory odd A r).odd x := by
  have he : oddPlaces (Sum.elim odd A.odd) (defectWord x).label =
      oddPlaces (theory odd A r).odd x.label := by
    change oddPlaces (Sum.elim odd A.odd) (fun i => (asJet (x.label i)).1) = _
    ext i
    simp only [oddPlaces,Finset.mem_filter]
    cases x.label i with
    | inl y => cases y; rfl
    | inr y => rfl
  exact congrArg Finset.card he

/-- **The total parities of a tuple** of words of the bulk theory and of words on the defect. With
their coefficients the former have the parity `h+r+(t+s)` and the latter the parity `h+t`. -/
theorem words_profile {β γ : Type} {b : β → JetWord ι (h+r)} {u : β → ℕ}
    {y : γ → JetWord (Label ι κ r) h} {v : γ → ℕ}
    (hb : ∀ i, (-1 : ℂ)^(JetWord.degree G.odd (b i) + u i) = (-1 : ℂ)^(h+r+(t+s)))
    (hy : ∀ i, (-1 : ℂ)^(JetWord.degree (theory G.odd A r).odd (y i) + v i) = (-1 : ℂ)^(h+t))
    (e : Fin n → β ⊕ γ) :
    Profile (JetWord.degree (Sum.elim G.odd A.odd) ∘
      (Sum.elim (bulkWord κ ∘ b) (defectWord ∘ y) ∘ e))
      (Sum.elim u v ∘ e) (profile (marked e) h t r s) := by
  intro i
  simp only [Function.comp_apply,profile,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  cases e i with
  | inl i =>
    have he : JetWord.degree (Sum.elim G.odd A.odd) (bulkWord κ (b i)) =
        JetWord.degree G.odd (b i) := rfl
    simpa [he,show h+t+(r+s) = h+r+(t+s) by omega] using hb i
  | inr i => simpa [defect_degree] using hy i

theorem tuple_profile (e : Fin n → B.Index ⊕ Y.Index) :
    Profile (JetWord.degree (Sum.elim G.odd A.odd) ∘
      (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e))
      (Sum.elim B.parity Y.parity ∘ e) (profile (marked e) h t r s) :=
  words_profile B.degree_eq Y.degree_eq e

theorem realize_mem (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (P : Parameters R) (I : Ideal R)
    (a : Fin k → ι ⊕ κ) (hk : 0 < k) (U : Jets (Fin k) (h+r)) (z : R) (j : ℕ)
    (hz : z ∈ I) (he : P.parity z = (-1 : ℂ)^j • z)
    (hp : (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) a).card + j) = (-1 : ℂ)^(h+t+1)) :
    realize A a hk G.odd U ⊗ₜ[ℂ] z ∈
      couplings P.parity (theory G.odd A r).odd h I (h+t+1) := by
  induction U using MvPolynomial.induction_on' with
  | add U V hu hv =>
    rw [map_add,TensorProduct.add_tmul]
    exact Submodule.add_mem _ hu hv
  | monomial d c =>
    erw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,realize_monomial,← TensorProduct.smul_tmul',← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [projectWord]
    split
    · let y := project ∘ (packed a hk d).label
      have hy : oddPlaces (theory G.odd A r).odd y = oddPlaces (Sum.elim G.odd A.odd) a := by
        change oddPlaces _ (fun i => project (a i,normalIndex d i)) = _
        ext i
        simp only [oddPlaces,Finset.mem_filter]
        cases a i <;> rfl
      rw [← hy] at hp
      exact (theory G.odd A r).class_mem P.parity I y
        (jetClass _ _ (tensorJets (packed a hk d).jet)) z _ j hz he hp
    · rw [zero_tmul]
      exact Submodule.zero_mem _

/-- The output of a graph which is not tight is zero. -/
theorem outputSymbol_zero (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (w : Fin k → Fin (n+1)) (C : Graph (n+1) m) (hg : C.Connected)
    (E : Finset (Fin m)) (he : E ⊆ C.edgeSet D) (Q : EdgeJets m (Fin k) (h+r))
    (hl : ¬ Graph.Defect.Intrinsic.Laman D C E h t r s) :
    outputSymbol D hm hu w C hg E he hc t Q = 0 := by
  simp only [outputSymbol,edgeSymbol,Graph.Defect.Intrinsic.poly_zero D C E _ hg hm hu he hc hl,
    map_zero,mul_zero,smul_zero,Finset.sum_const_zero]

theorem output_tight (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (w : Fin k → Fin (n+1)) (C : Graph (n+1) m) (hg : C.Connected)
    (E : Finset (Fin m)) (he : E ⊆ C.edgeSet D) (Q : EdgeJets m (Fin k) (h+r))
    (hn : outputSymbol D hm hu w C hg E he hc t Q ≠ 0) :
    Graph.Defect.Intrinsic.tau D C E Finset.univ h t r s = 0 :=
  by_contra fun ht => hn (outputSymbol_zero hc D hm hu w C hg E he Q fun hl => ht hl.1)

end HTProof.Pairing.Defect.Intrinsic
end
