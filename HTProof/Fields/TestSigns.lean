module

public import HTProof.Fields.LetterCoefficients
public import HTProof.Fields.IntegratedJets
public import HTProof.Universal.PositionReindex

/-!
# The two Grassmann signs of a test tuple

Layer F, for D3. Reindexing the letters moves both differential
monomials and parameter monomials. Their product has the sign
of the fields whenever all scalar components are nonzero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open Koszul Grassmann
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {k H T : ℕ}

theorem monomial_exchange [Fintype σ] (I K : Finset σ) :
    monomial I * monomial K = interchange I.card K.card • (monomial K * monomial I) := by
  let z (B : Finset σ) : List (σ → ℂ) := List.ofFn (fun j : Fin B.card => Pi.single (B.orderEmbOfFin rfl j) (1 : ℂ))
  have he (B : Finset σ) : monomial B = ((z B).map (ExteriorAlgebra.ι ℂ)).prod := by
    dsimp only [z]
    rw [monomial_eq_prod_θ B rfl,List.map_ofFn]
    rfl
  rw [he I,he K,prod_mul_prod_comm]
  simp [z,interchange]

def directionsAt (i : Fin k) : Directions H T ↪ PosDir k H T :=
  ⟨fun t => toLex (i,t),fun _ _ h => congrArg (fun z : PosDir k H T => (ofLex z).2) h⟩

theorem directionsAt_monomial (i : Fin k) (I : Finset (Directions H T)) :
    monomial (I.map (directionsAt i)) =
      (List.ofFn (fun j : Fin I.card => θ (toLex (i,I.orderEmbOfFin rfl j)))).prod := by
  have he := Finset.orderEmbOfFin_unique (Finset.card_map (f := directionsAt i) (s := I))
    (f := fun j => directionsAt i (I.orderEmbOfFin rfl j))
    (fun j => Finset.mem_map_of_mem _ (I.orderEmbOfFin_mem rfl j))
    (fun _ _ h => Prod.Lex.right _ ((I.orderEmbOfFin rfl).strictMono h))
  rw [monomial_eq_prod_θ (I.map (directionsAt i)) (Finset.card_map _),← he]
  rfl

theorem directionsAt_relabel (τ : Equiv.Perm (Fin k)) (i : Fin k) (I : Finset (Directions H T)) :
    Grassmann.relabel (permPosDir τ) (monomial (I.map (directionsAt i))) =
      monomial (I.map (directionsAt (τ i))) := by
  let π : Equiv.Perm (PosDir k H T) :=
    ⟨permPosDir τ,permPosDir τ.symm,fun j => by simp [permPosDir],
      fun j => by simp [permPosDir]⟩
  rw [directionsAt_monomial,directionsAt_monomial,map_list_prod,List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  exact relabel_θ π _

private theorem ordered_relabel (τ : Equiv.Perm (Fin k)) {l : ℕ}
    (f : Fin l → Grassmann (PosDir k H T)) :
    Grassmann.relabel (permPosDir τ) (orderedProduct f) = orderedProduct (Grassmann.relabel (permPosDir τ) ∘ f) := by
  induction l with
  | zero => simp [orderedProduct]
  | succ l ih =>
    rw [orderedProduct,map_mul,ih,orderedProduct]
    rfl

variable (φ : TestField odd H T σ J) (a : Fin k → ι) (j : Fin k → J) (τ : Equiv.Perm (Fin k))

def oddForms := Finset.univ.filter fun i => Odd (φ.forms (a i) (j i)).card

theorem forms_parity : HasParity (fun i => (φ.forms (a i) (j i)).card) (φ.oddForms a j) := by
  intro i
  rcases Nat.even_or_odd (φ.forms (a i) (j i)).card with h|h
  · simp [oddForms,h.neg_one_pow,Nat.not_odd_iff_even.mpr h]
  · simp [oddForms,h.neg_one_pow,h]

theorem differentials_move :
    φ.differentials (a ∘ τ.symm) (j ∘ τ.symm) =
      letterSign (φ.oddForms a j) τ • Grassmann.relabel (permPosDir τ) (φ.differentials a j) := by
  let f (i : Fin k) := monomial ((φ.forms (a i) (j i)).map (directionsAt (τ i)))
  have he : Grassmann.relabel (permPosDir τ) (φ.differentials a j) = orderedProduct f := by
    rw [differentials,ordered_relabel]
    exact congrArg orderedProduct (funext fun i => directionsAt_relabel τ i _)
  rw [he,← ordered_move]
  · apply congrArg orderedProduct
    funext i
    simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  · intro i u
    rw [show f i * f u = _ from monomial_exchange _ _]
    rw [Finset.card_map,Finset.card_map,parity_exchange (φ.forms_parity a j) i u]

theorem coefficient_move [Fintype σ] (hn : ∀ i, φ.fn (a i) (j i) ≠ 0) :
    φ.coefficient (a ∘ τ.symm) (j ∘ τ.symm) =
      (letterSign (φ.oddForms a j) τ * letterSign (oddPlaces odd a) τ) •
        φ.coefficient a j := by
  refine collect_letters _ _ _ _ _ τ (φ.forms_parity a j) ?_
    (fun i u => monomial_exchange (φ.params (a i) (j i)) (φ.params (a u) (j u)))
  intro i
  rw [φ.parity _ _ (hn i)]
  cases he : odd (a i) <;> simp [oddPlaces,he]

theorem separated_move :
    φ.separated (a ∘ τ.symm) (j ∘ τ.symm) =
      letterSign (φ.oddForms a j) τ • permForm τ (φ.separated a j) := by
  funext x
  have hp : ∏ i, φ.fn ((a ∘ τ.symm) i) ((j ∘ τ.symm) i) (x i) =
      ∏ i, φ.fn (a i) (j i) (x (τ i)) := by
    refine Fintype.prod_equiv τ.symm _ _ fun i => ?_
    simp
  rw [separated,separatedForm,hp,φ.differentials_move,Pi.smul_apply,permForm,
    separated,separatedForm,map_smul,smul_comm]

theorem separated_zero (i : Fin k) (hi : φ.fn (a i) (j i) = 0) :
    φ.separated a j = 0 := by
  funext x
  rw [separated,separatedForm,Finset.prod_eq_zero (Finset.mem_univ i)
    (show φ.fn (a i) (j i) (x i) = 0 by rw [hi]; rfl),zero_smul]
  rfl

end HTProof.Pairing.TestField
end
