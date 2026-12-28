module

public import HTProof.Fields.SlotAmplitude
public import HTProof.Fields.WardRemainder
public import HTProof.Fields.TaylorCuts

/-!
# Two independent tuples in the variation of W

Layer D, for D3. Expand the marked direction into the actual
matchings and monomials of eta. The outer and inner tuples now
carry their separate factorials. Their combined length is the
order in the parameter ideal.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul Taylor
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (L : ℝ)

def markedFamily : Family β (Response σ R)
  | _+1,_+2,e,g =>
    ∑ s : G.MatchTerm (X ∘ g), G.slotAverage φ P.hbar L (X ∘ e) (G.matchWord (X ∘ g) s)
      (G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (G.matchWord (X ∘ g) s)
        (G.matchCoeff (X ∘ g) (v ∘ g) (c ∘ g) P.hbar s))
  | _,_,_,_ => 0

theorem markedFamily_large (hc : ∀ i, c i ∈ P.ideal) {b : ℕ} (hb : P.ideal^b = ⊥)
    (m n : ℕ) (e : Fin m → β) (g : Fin n → β) (hn : b ≤ m+n) : G.markedFamily φ P X v c L m n e g = 0 := by
  match m,n with
  | 0,_ | _+1,0 | _+1,1 => rfl
  | k+1,j+2 =>
    rw [markedFamily]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hm := Ideal.mul_mem_mul (collect_mem (degree G.odd ∘ (X ∘ e)) (v ∘ e) (c ∘ e)
      (I := P.ideal) (fun i => hc (e i)))
      (G.match_mem (X ∘ g) (v ∘ g) (c ∘ g) P.hbar (fun i => hc (g i)) s)
    rw [← Submodule.pow_add _ (n := j+2) (by omega)] at hm
    have hz := Ideal.pow_le_pow_right (I := P.ideal) hn hm
    rw [hb,Ideal.mem_bot] at hz
    rw [lastCoeff,hz,smul_zero,map_zero]

variable [Fintype β]

theorem markedFamily_sum (k : ℕ) (e : Fin (k+1) → β) :
    ∑ s : G.EtaIndex X P.bound, G.slotAverage φ P.hbar L (X ∘ e) (G.etaWord X P.bound s)
      (G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (G.etaWord X P.bound s)
        (G.etaCoeff P.hbar X v c P.bound s)) =
    ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
      ∑ g, G.markedFamily φ P X v c L (k+1) (j+2) e g := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [markedFamily,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [etaCoeff,etaWord,lastCoeff,mul_smul_comm,smul_comm,map_smul]
  rfl

theorem markedEtaOrder_weights (hd : 0 < H+T)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) (k : ℕ) :
    G.markedEtaOrder φ P X v c L k =
      ∑ j ∈ Finset.range (P.bound-2), weight (G.markedFamily φ P X v c L) (k+1) (j+2) := by
  rw [markedEtaOrder,G.markedOrder_slots φ L P X v c _ _ _ hp ht
    (G.etaWord_parity X v P.bound hd hp)
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht)]
  simp_rw [G.markedFamily_sum φ P X v c L]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight,Taylor.total,← Finset.smul_sum]

end HTProof.Pairing.Operator.PairingData
end
