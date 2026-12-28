module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.GradedProduct

/-!
# Reordering letters of different total parities

Layer F, for D3. The sign of the collected test parameters
is the product of the total letter sign and the sign of their
differential parts. The two signs need not be constant on a word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open scoped Classical

variable {k : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
  (f t : Fin k → ℕ) (r : Fin k → R) (s u : Finset (Fin k)) (τ : Equiv.Perm (Fin k))

def HasParity (v : Fin k → ℕ) (B : Finset (Fin k)) : Prop :=
  ∀ i, (-1 : ℂ)^(v i) = if i ∈ B then -1 else 1

theorem parity_exchange {v : Fin k → ℕ} {B : Finset (Fin k)} (hv : HasParity v B) (i j) :
    interchange (v i) (v j) = if i ∈ B ∧ j ∈ B then -1 else 1 := by
  rw [interchange,pow_mul,hv]
  by_cases hi : i ∈ B <;> simp [hi,hv j]

private def pass (i j : Fin k) :=
  interchange (t i) (f j) * (if τ j < τ i then
    interchange (f i) (f j) * interchange (f i+t i) (f j+t j) else 1)

private theorem pass_swap (hr : SuperCommutes t r) (i j : Fin k) :
    pass f t τ i j • (r i * r j) = pass f t τ j i • (r j * r i) := by
  have aux (a b) (h : τ a < τ b) :
      pass f t τ a b • (r a * r b) = pass f t τ b a • (r b * r a) := by
    rw [pass,pass,ite_eq_right h.not_gt,ite_eq_left h,mul_one,hr,smul_smul]
    congr 1
    rw [show interchange (f b+t b) (f a+t a) = interchange (f a+t a) (f b+t b) by
      rw [interchange,interchange,mul_comm]]
    unfold interchange
    rw [add_mul,mul_add,mul_add,pow_add,pow_add,pow_add,mul_comm (t b),mul_comm (f b)]
    linear_combination -(-1 : ℂ)^(t a*f b) * (-1 : ℂ)^(t a*t b) *
      ((-1 : ℂ)^(f a*t b))^2 * (negOne_sq (f a*f b)) -
      (-1 : ℂ)^(t a*f b) * (-1 : ℂ)^(t a*t b) * (negOne_sq (f a*t b))
  rcases lt_trichotomy (τ i) (τ j) with h|h|h
  · exact aux i j h
  · rw [τ.injective h]
  · exact (aux j i h).symm

theorem collect_letters (hf : HasParity f s) (hu : HasParity (fun i => f i+t i) u)
    (hr : SuperCommutes t r) :
    collect (f ∘ τ.symm) (t ∘ τ.symm) (r ∘ τ.symm) Finset.univ =
      (letterSign s τ * letterSign u τ) • collect f t r Finset.univ := by
  have hp : (List.ofFn τ.symm).Perm (List.ofFn (id : Fin k → Fin k)) :=
    Equiv.Perm.ofFn_comp_perm τ.symm id
  have h := perm_pairs r _ (pass_swap f t r τ hr) hp
  have ha : koszulPairs (pass f t τ) (List.ofFn τ.symm) =
      koszulPairs (fun i j => interchange ((t ∘ τ.symm) i) ((f ∘ τ.symm) j))
        (indices Finset.univ) := by
    rw [indices_univ,pairs_ofFn,pairs_ofFn]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp [pass,hij,hij.not_gt]
    · simp [hij]
  have hb : koszulPairs (pass f t τ) (List.ofFn id) =
      (letterSign s τ * letterSign u τ) *
        koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) := by
    rw [indices_univ,pairs_ofFn,pairs_ofFn,letterSign,letterSign,← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · by_cases ht : τ j < τ i
      · simp only [id_eq,hij,ht,pass,ite_true,true_and,parity_exchange hf,
          parity_exchange hu i j]
        rw [mul_comm]
      · simp [pass,hij,ht]
    · simp [hij]
  rw [ha,hb,List.map_ofFn,List.map_ofFn,mul_smul] at h
  rw [collect,collect,indices_univ,List.map_ofFn,List.map_ofFn]
  rw [indices_univ] at h
  exact h

end HTProof.Pairing.Koszul
end
