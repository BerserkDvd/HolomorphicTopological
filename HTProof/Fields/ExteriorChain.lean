module

public import HTProof.Fields.EdgeAmplitude

/-!
# Position derivatives inside a quotient amplitude

Layer F, for D3. Resolve a derivative at an original vertex into
its action on the surviving letters before identifying vertices.
The exterior shifts act on a separate set of variables.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {k n m r H T : ℕ} (ρ : Fin k → Fin n)

def positionVar (m : ℕ) (i : Fin n × Fin H) : EdgeJets m (Fin k) H :=
  ∑ j, if ρ j = i.1 then freeVar m (j,i.2) else 0

variable (π : Fin n → Fin r) (F : Graph r m) {a : TestForm k H T} {L : ℝ}
  (hg : F.Connected) (hm : 0 < m) (hd : 0 < H+T) (ha : IsTestData a) (hL : 0 < L)

include hg hm hd ha hL in
theorem edgeValue_positions (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H))
    (w : List (Fin n × Fin H)) :
    edgeValue F (π ∘ ρ) a L (edgeSymbol q l * (w.map (positionVar ρ m)).prod) =
      F.WL (partialJet π w (partialJet ρ l a)) q.get L := by
  induction w generalizing l with
  | nil =>
    rw [List.map_nil,List.prod_nil,mul_one,edgeValue_symbol _ _ _ _ ha,partialJet_twice]
  | cons i w ih =>
    rw [partialJet_chain ha,F.WL_sum _ _
      (fun j => (ha.partialJet ρ (l ++ [(j,i.2)])).partialJet _ _) hg hm hd q.get hL,
      List.map_cons,List.prod_cons,positionVar,← Finset.sum_filter,Finset.sum_mul,
      Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : edgeSymbol q (l ++ [(j,i.2)]) = edgeSymbol q l * freeVar m (j,i.2) := by
      simp only [edgeSymbol,List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      ring
    rw [← ih,he,mul_assoc]

def wordAction (ρ : Fin k → Fin n)
    (w : OperatorWord (Fin n × Fin H) (Fin m × Fin H)) : EdgeJets m (Fin k) H :=
  w.coeff • ((w.positions.map (positionVar ρ m)).prod * (w.shifts.map (shiftVar k)).prod)

theorem expansion_action (P : MvPolynomial ((Fin n × Fin H) ⊕ (Fin m × Fin H)) ℂ) :
    ((expandOperator P).map (wordAction ρ)).sum =
      aeval (Sum.elim (positionVar ρ m) (shiftVar k)) P := by
  apply MvPolynomial.funext
  intro x
  rw [map_list_sum,List.map_map,eval_aeval]
  let u := fun i => eval x (positionVar ρ m i)
  let v := fun i => eval x (shiftVar k (m := m) i)
  have he : (fun i => eval x (Sum.elim (positionVar ρ m) (shiftVar k) i)) =
      Sum.elim u v := by funext i; cases i <;> rfl
  rw [he,← expandOperator_symbol]
  apply congrArg List.sum
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply,wordAction,OperatorWord.symbol,smul_eq_C_mul,map_mul,eval_C,
    map_list_prod,List.map_map]
  rfl

include hg hm hd ha hL in
theorem edgeValue_wordAction (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H))
    (w : OperatorWord (Fin n × Fin H) (Fin m × Fin H)) :
    edgeValue F (π ∘ ρ) a L (edgeSymbol q l * wordAction ρ w) =
      w.coeff * F.WL (partialJet π w.positions (partialJet ρ l a)) (q ++ w.shifts).get L := by
  rw [wordAction,mul_smul_comm,map_smul,smul_eq_mul,
    ← edgeValue_positions ρ π F hg hm hd ha hL]
  congr 2
  simp only [edgeSymbol,List.map_append,List.prod_append]
  ring

end HTProof.Pairing
end
