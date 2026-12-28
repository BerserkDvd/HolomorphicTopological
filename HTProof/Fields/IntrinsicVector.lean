module

public import HTProof.Fields.IntrinsicTarget

/-!
# The filtered coupled Maurer–Cartan vector

Section 7, F2 and D3. The arity bound holds before summing over
matchings. In particular the mixed and full defect operations
belong to the odd coupling space and start in ideal order two.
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
include hd

/-- **The parity of a mixed graph.** The contribution of a matching to the vector field has the
parity `h+t+1`. Its coefficients are in every ideal which contains the product of the coefficients
of the words. -/
theorem etaTerm_mem (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) {I : Ideal R}
    (hp : Profile (JetWord.degree (Sum.elim G.odd A.odd) ∘ x) u (profile D h t r s))
    (hI : collect (JetWord.degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ ∈ I)
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^u i • c i) (p : Matching (JetWord.owner x)) :
    etaTerm D hm hu hc G A χ P.hbar x u c p ∈
      couplings P.parity (theory G.odd A r).odd h I (h+t+1) := by
  unfold etaTerm
  split
  swap
  · exact Submodule.zero_mem _
  rename_i hf
  dsimp only
  by_cases hw : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (JetWord.labels x))
      (pair G A D (JetWord.owner x) (JetWord.labels x)) p = 0
  · rw [hw, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  by_cases hn : outputSymbol D hm hu (freeOwner p) (graph p) hf.1
      (colors D (JetWord.owner x) (JetWord.labels x) p) (allowed D _ (JetWord.labels x) p) hc t
      (differences _ _ _ (arrange p (tensorJets (JetWord.jets x)))) = 0
  · rw [hn, map_zero, zero_tmul]
    exact Submodule.zero_mem _
  refine realize_mem G A P _ _ hf.2 _ _ (∑ i, u i) (Ideal.mul_mem_left _ _ hI) ?_
    (output_parity G A D (JetWord.labels x) p hw hd hm (output_tight hc D hm hu _ _ hf.1 _ _ _ hn)
      u ?_)
  · rw [map_mul, map_pow, P.even, reflect_collect _ _ _ _ ht, mul_smul_comm]
  · rwa [JetWord.count_owner]

theorem term_mem (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (JetWord.degree (Sum.elim G.odd A.odd) ∘ x) u (profile D h t r s))
    (hv : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^u i • c i)
    (p : Matching (JetWord.owner x)) :
    etaTerm D hm hu hc G A χ P.hbar x u c p ∈
      couplings P.parity (theory G.odd A r).odd h (P.ideal^(n+1)) (h+t+1) :=
  etaTerm_mem χ hd hc D hm hu G A x u c hp (collect_mem _ _ _ hv) ht p

theorem tuple_mem (y : Fin (n+1) → B.Index ⊕ Y.Index) :
    etaTuple B Y χ hc y ∈
      couplings P.parity (theory G.odd A r).odd h (P.ideal^(n+1)) (h+t+1) := by
  unfold etaTuple
  split
  · refine Submodule.sum_mem _ fun p _ =>
      term_mem χ hd hc _ _ _ G A _ _ _ (tuple_profile B Y y) ?_ ?_ p
    · intro i
      simp only [Function.comp_apply]
      cases y i with
      | inl j => exact B.mem j
      | inr j => exact Y.mem j
    · intro i
      simp only [Function.comp_apply]
      cases y i with
      | inl j => exact B.homogeneous j
      | inr j => exact Y.homogeneous j
  · exact Submodule.zero_mem _

theorem mixed_quadratic :
    mixedEta B Y χ hc ∈ couplings P.parity (theory G.odd A r).odd h (P.ideal^2) (h+t+1) := by
  rw [mixedEta]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (couplings_mono _ _ _ _ (Ideal.pow_le_pow_right (Nat.le_add_left 2 k))
      (Submodule.sum_mem _ fun y _ => tuple_mem B Y χ hd hc y))

def mixedVector : (theory G.odd A r).SpaceAt P (h+t+1) :=
  ⟨mixedEta B Y χ hc,couplings_mono _ _ _ _ (Ideal.pow_le_self (by decide : 2 ≠ 0))
    (mixed_quadratic B Y χ hd hc)⟩

variable (hA : A.fields.Compatible)

def defectMC : (theory G.odd A r).SpaceAt P (h+t+1) :=
  (theory G.odd A r).eta hd (compatible G.odd A hA r) P δ + mixedVector B Y χ hd hc

theorem eta_quadratic :
    (defectMC B Y χ hd hc hA).val ∈
      couplings P.parity (theory G.odd A r).odd h (P.ideal^2) (h+t+1) :=
  Submodule.add_mem _ ((theory G.odd A r).eta_quadratic hd (compatible G.odd A hA r) P δ)
    (mixed_quadratic B Y χ hd hc)

theorem mc_iff (hG : G.fields.Compatible) :
    Equations B Y χ hG hA hd hc ↔
      G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g = 0 ∧ defectMC B Y χ hd hc hA = 0 :=
  and_congr_right' ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩

end HTProof.Pairing.Defect.Intrinsic
end
