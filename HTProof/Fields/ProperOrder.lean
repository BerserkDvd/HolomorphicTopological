module

public import HTProof.Fields.ExteriorBlock
public import HTProof.Fields.WardRemainder

/-!
# All proper collisions in the connected sum

Layer D, for D3. The complete proper part at fixed arity is
a sum of connected exterior amplitudes on inner Laman outputs.
It uses the original ordering on the fields that survive the
first matching, with the marked vertex last in the quotient.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul IntegralSum TensorProduct Operator JetWord
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {H T n m k : ℕ} {L : ℝ}

theorem TestField.edge_cut (φ : TestField odd H T σ J) (a : Fin k → ι)
    (ρ : Fin k → Fin (n+1)) (F : Graph (n+1) m) (r : R) (hk : 0 < k) (hg : F.Connected)
    (hd : 0 < H+T) (hL : 0 < L) (U : Jets (Letter m (Fin k)) H) :
    value (TestIntegral.properFaces L)
      (φ.edgePolynomial a ρ F r hk hg (differences _ _ _ U)) =
      ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (n+1))),
        if accepts F B H T (fun _ _ => True) then
          F.insertionSign B (H+T) • (φ.afterCollision a ρ F B L U ⊗ₜ[ℂ] r) else 0 := by
  cases m with
  | zero =>
    have hz (P : EdgeJets 0 (Fin k) H) : φ.edgePolynomial a ρ F r hk hg P = 0 := by
      induction P using MvPolynomial.induction_on' with
      | add P Q hp hq => rw [map_add,hp,hq,zero_add]
      | monomial p c => rw [TestField.edgePolynomial_monomial]; simp [TestField.edgeWord]
    rw [hz,map_zero]
    simp [TestField.afterCollision]
  | succ m =>
    rw [φ.proper_evaluation a ρ F r hk hg hd hL,TensorProduct.sum_tmul,properLamanSets,
      Finset.sum_filter]
    simp only [accepts,hg,true_and,and_true,← TensorProduct.smul_tmul']

namespace Operator.PairingData

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)

theorem connectedTerm_proper (hd : 0 < H+T) (hL : 0 < L) (p : Matching (JetWord.owner x)) :
    value (TestIntegral.properFaces L) (G.connectedTerm φ h x t r p) =
    ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (n+1))),
      φ.cutTerm B (labels x) (oddPlaces G.odd (labels x)) (G.fields.coeff (labels x))
        t r h (tensorJets (jets x)) L p := by
  unfold connectedTerm
  split
  · rename_i hp
    rw [map_smul,TestField.edge_cut _ _ _ _ _ _ _ hd hL,Finset.smul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [TestField.cutTerm,count_owner]
    by_cases ha : accepts (graph p) B H T (fun _ _ => True)
    · rw [ite_eq_left ha,ite_eq_left (And.intro ha hp.2),smul_smul,mul_comm]
      rfl
    · rw [ite_eq_right ha,ite_eq_right (fun h => ha h.1),smul_zero]
  · rename_i hn
    rw [map_zero]
    symm
    refine Finset.sum_eq_zero fun B _ => ?_
    exact ite_eq_right (fun hh => hn ⟨hh.1.1,hh.2⟩)

def survivingBlock (L : ℝ) (B : Finset (Fin (n+1))) : Response σ R :=
  ∑ u : Inside (JetWord.owner x) B, if allowedFirst B u H T then
    ∑ y : Next B u.val, φ.survivingTerm B (labels x) (oddPlaces G.odd (labels x))
      (G.fields.coeff (labels x)) t r h (tensorJets (jets x)) L u y else 0

theorem proper_tuple (hd : 0 < H+T) (hL : 0 < L) (hp : TotalParity (degree G.odd ∘ x) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ z, Commute h z) :
    ∑ p, value (TestIntegral.properFaces L) (G.connectedTerm φ h x t r p) =
    ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (n+1))),
      G.survivingBlock φ h x t r L B := by
  simp_rw [G.connectedTerm_proper φ h x t r hd hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact φ.cutTerm_sum B _ _ _ t r h _ L hd (monotone_owner x)
    (by rw [count_owner]; exact hp) (G.fields.pair_parity _) hr hh

variable {β : Type} [Fintype β] (P : Parameters R) (X : β → JetWord ι H)
  (v : β → ℕ) (c : β → R)

theorem properOrder_split (hd : 0 < H+T) (hL : 0 < L)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) (k : ℕ) :
    G.properOrder φ P X v c L k =
      (Nat.factorial (k+3) : ℂ)⁻¹ • ∑ e : Fin (k+3) → β,
        ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+3))),
          G.survivingBlock φ P.hbar (X ∘ e) (v ∘ e) (c ∘ e) L B := by
  rw [properOrder,connectedOrder,map_smul,map_sum]
  refine congrArg (fun z : Response σ R => (Nat.factorial (k+3) : ℂ)⁻¹ • z) ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum]
  exact G.proper_tuple φ P.hbar _ _ _ hd hL (fun i => hp (e i))
    (fun i j => P.graded (p := v (e i)) (q := v (e j)) (ht (e i)) (ht (e j))) P.central

end Operator.PairingData
end HTProof.Pairing
end
