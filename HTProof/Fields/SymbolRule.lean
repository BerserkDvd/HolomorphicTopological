module

public import HTProof.Fields.AdjacentJets
public import HTProof.Fields.WordSpan

/-!
# Descent from words of arbitrary length

Layer F, statement F2. A family of linear rules on jet polynomials
respecting adjacent exchanges and killing total momenta defines a
single linear map on the space `In` of interactions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open MvPolynomial
open scoped Classical

variable {ι M : Type} [AddCommGroup M] [Module ℂ M] {H T l : ℕ}

structure SymbolRule (odd : ι → Bool) (H : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] where
  act : ∀ {k : ℕ}, (Fin k → ι) → Jets (Fin k) H →ₗ[ℂ] M
  swap : ∀ {k : ℕ} (a : Fin k → ι) (u : Fin k → MvPolynomial (Fin H) ℂ)
    (i j : Fin k), i.val+1 = j.val →
    act (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange odd (a i) (a j) • act a (tensorJets u)
  total_zero : ∀ {k : ℕ} (a : Fin k → ι) (p : Fin H) (P : Jets (Fin k) H),
    act a (total p * P) = 0

namespace PairingData

variable {G : PairingData ι H T} (F : SymbolRule G.odd H M)

def onLists : signedLists G.odd H M :=
  tupleRule (fun w => F.act (fun i => (w i).1) (tensorJets (fun i => ∏ p,
    (X p : MvPolynomial (Fin H) ℂ) ^ (w i).2 p)))
    (fun w i j h => F.swap (fun i => (w i).1) (fun i => ∏ p, (X p : MvPolynomial (Fin H) ℂ) ^ (w i).2 p) i j h)

theorem onLists_apply (w : Fin l → Jet ι H) :
    (onLists F).val (List.ofFn w) =
      F.act (fun i => (w i).1) (tensorJets (fun i => ∏ p,
        (X p : MvPolynomial (Fin H) ℂ) ^ (w i).2 p)) :=
  congrArg (fun t : Σ n, Fin n → Jet ι H =>
    F.act (fun i => (t.2 i).1) (tensorJets (fun i => ∏ p,
        (X p : MvPolynomial (Fin H) ℂ) ^ (t.2 i).2 p)))
    (List.equivSigmaTuple.apply_symm_apply ⟨l,w⟩)

theorem product_ofFn (w : Fin l → Jet ι H) :
    jetProduct G.odd (List.ofFn w) = orderedProduct (fun i => jet G.odd (w i).1 (w i).2) := by
  induction l with
  | zero => simp [jetProduct,orderedProduct]
  | succ l ih =>
    rw [List.ofFn_succ,orderedProduct]
    exact congrArg (jet G.odd (w 0).1 (w 0).2 * ·) (ih _)

theorem onLists_realize (a : Fin l → ι) (P : Jets (Fin l) H) :
    evalList G.odd (onLists F) ((G.fields.letters a).realize P) = F.act a P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial p c =>
    have he : (G.fields.letters a).word p =
        jetProduct G.odd (List.ofFn (fun i => (a i, fun b => p (i,b)))) :=
      (product_ofFn (G := G) (fun i => (a i, fun b => p (i,b)))).symm
    rw [Letters.realize_monomial,map_smul,he,evalList_product,onLists_apply]
    change c • F.act a (tensorJets (separate p)) = _
    rw [tensor_separate,← map_smul,← map_smul,smul_eq_mul,mul_one]

theorem onLists_derivative (b : Fin H) (x : Alg G.odd H) :
    evalList G.odd (onLists F) ((derivatives G.odd H).D b x) = 0 := by
  refine jetProduct_induction G.odd (fun y =>
    evalList G.odd (onLists F) ((derivatives G.odd H).D b y) = 0) ?_ ?_ ?_ x
  · intro L
    let a := fun i => (L.get i).1
    let p := Finsupp.equivFunOnFinite.symm (fun ia : Fin L.length × Fin H =>
      (L.get ia.1).2 ia.2)
    have he : jetProduct G.odd L = (G.fields.letters a).realize (monomial p 1) := by
      rw [jetProduct_get,Letters.realize_monomial,one_smul]
      rfl
    rw [he,← Letters.realize_total,onLists_realize,F.total_zero]
  · intro y z hy hz
    rw [map_add,map_add,hy,hz,zero_add]
  · intro c y hy
    rw [map_smul,map_smul,hy,smul_zero]

def descend : In G.odd H →ₗ[ℂ] M :=
  (totalsOp G.odd H).liftQ ((evalList G.odd (onLists F)).comp (positive G.odd H).subtype) (by
    refine iSup_le fun b => ?_
    rintro _ ⟨x,rfl⟩
    exact onLists_derivative F b x.val)

theorem descend_word (x : JetWord ι H) :
    descend F (G.wordClass x) = F.act x.label (tensorJets x.jet) := by
  have hz {k : ℕ} (hk : 0 < k) (a : Fin k → ι) (P : Jets (Fin k) H) :
      constant G.odd H ((G.fields.letters a).realize P) = 0 := by
    induction P using MvPolynomial.induction_on' with
    | add P Q h h' => rw [map_add,map_add,h,h',zero_add]
    | monomial p c =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Letters.realize_monomial,map_smul,Letters.word,orderedProduct,map_mul]
        change c • (constant G.odd H (jet G.odd (a 0) _) * _) = _
        rw [constant_jet,zero_mul,smul_zero]
  change evalList G.odd (onLists F)
    (remove G.odd H ((G.fields.letters x.label).realize (tensorJets x.jet))).val = _
  rw [remove_val,hz x.pos,map_zero,sub_zero,onLists_realize]

end PairingData
end HTProof.Pairing.Operator
end
