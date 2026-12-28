module

public import HTProof.Fields.InsertionFamily
public import HTProof.Fields.ThetaCoefficient

/-!
# The finite double Taylor sum vanishes

Layer D, statement D1. Work in the odd extension. Before summing
over cuts the product of the original parameters kills every term
of total arity at least the nilpotence bound. Thus truncating the
two Taylor sums separately preserves the polarized identity.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct LoopPolynomial Taylor OddExtension
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] {n k H T : ℕ} (G : PairingData ι H T)
  (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  {I : Ideal R} {b : ℕ}

def thetaFamily := G.nested hd (includeBase τ h) (theta R) X v (includeBase τ ∘ c)

variable (hG : G.fields.Compatible) (hh : ∀ x, Commute h x) (he : τ h = h)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)
  (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))
  (hb : I^b = ⊥) (hc : ∀ i, c i ∈ I)

include hh he hp ht hr hb hc in
theorem thetaFamily_large (e : Fin (n+1) → β) (hn : b ≤ n+1) (B : Finset (Fin (n+1))) :
    cutValue (G.thetaFamily hd h τ X v c) e B = 0 := by
  by_cases hB : B.Nonempty
  · let x := X ∘ e
    let w := JetWord.owner x
    let f := count (oddPlaces G.odd (labels x)) w
    have hf : TotalParity f (v ∘ e) (H+T) := by
      unfold f w
      rw [count_owner]
      exact fun i => hp (e i)
    have hs : SuperCommutes (v ∘ e) (c ∘ e) := fun i j => hr (e i) (e j)
    have hz := oddAgainst τ (v ∘ e) (c ∘ e) (fun i => ht (e i))
    have ha : collect f (v ∘ e) ((includeBase τ ∘ c) ∘ e) Finset.univ = 0 := by
      rw [Function.comp_assoc,← collect_map,collect_cutoff f (v ∘ e) (c ∘ e) hb (fun i => hc (e i)) hn,
        map_zero]
    rw [thetaFamily,G.nested_cut _ _ _ _ _ _ e (Nat.sub_add_cancel
      (Finset.card_pos.mpr hB)).symm hp]
    have hv := central τ he hh
    rw [G.thetaBlock_eq w (labels x) (v ∘ e) ((includeBase τ ∘ c) ∘ e) _ _ _ _ _ _
        hf hz (hv _),
      G.gradedBlock_eq w (labels x) (v ∘ e) ((includeBase τ ∘ c) ∘ e) _ _ _ _ _
        hf (hs.map (includeBase τ)) hv,ha,times_zero,map_zero,smul_zero]
  · exact G.nested_small hd (includeBase τ h) (theta R) X v (includeBase τ ∘ c) _ _ _ _
      (Or.inr (by rw [Finset.not_nonempty_iff_eq_empty.mp hB,Finset.card_empty]; decide))

include hG hh he hp ht hr hb hc in
theorem thetaFamily_cuts (n : ℕ) (e : Fin n → β) :
    ∑ B, cutValue (truncate (G.thetaFamily hd h τ X v c) b) e B = 0 := by
  cases n with
  | zero =>
    refine Finset.sum_eq_zero fun B _ => ?_
    have hu : ¬ allowed b Bᶜ.card B.card := by
      have he := Finset.card_le_univ B
      rw [Fintype.card_fin] at he
      unfold allowed
      omega
    simp [cutValue,truncate,hu]
  | succ n =>
    have hs (i j : β) : (includeBase τ ∘ c) i * (includeBase τ ∘ c) j =
        interchange (v i) (v j) • ((includeBase τ ∘ c) j * (includeBase τ ∘ c) i) := by
      rw [Function.comp_apply,Function.comp_apply,← map_mul,hr,map_smul,map_mul]
    have hz (i : β) : theta R * (includeBase τ ∘ c) i =
        (-1 : ℂ)^v i • ((includeBase τ ∘ c) i * theta R) := by
      rw [Function.comp_apply,theta_mul,ht,map_smul,smul_mul_assoc]
    refine Eq.trans ?_ (G.nested_sum hd (includeBase τ h) (theta R) X v (includeBase τ ∘ c)
      e hG (central τ he hh) hp hs hz)
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [cutValue,truncate]
    split
    · rfl
    · rename_i ha
      symm
      by_cases hn : b ≤ n+1
      · exact G.thetaFamily_large hd h τ X v c hh he hp ht hr hb hc e hn B
      · have hcard : B.card + Bᶜ.card = n+1 := by simp
        unfold allowed at ha
        exact G.nested_small _ _ _ _ _ _ _ _ _ _ (by omega)

include hG hh he hp ht hr hb hc in
theorem thetaFamily_zero [Fintype β] :
    ∑ i ∈ Finset.range (b-1), ∑ j ∈ Finset.range (b-2),
      weight (G.thetaFamily hd h τ X v c) (i+1) (j+2) = 0 :=
  unpolarize _ b (G.thetaFamily_cuts hd h τ X v c hG hh he hp ht hr hb hc)

end HTProof.Pairing.Operator.PairingData
end
