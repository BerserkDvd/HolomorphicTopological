module

public import HTProof.Fields.OperatorParity
public import HTProof.Fields.BracketOutput

/-!
# Parity of products and bracket inputs

Layer F, F2. Extend the parity calculation to ordered products and the
classes of jet polynomials used in graph contractions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open scoped Classical

open Graph

variable {ι : Type} (odd : ι → Bool) {l H T : ℕ}

theorem reflect_product (x : Fin l → Alg odd H) (c : Fin l → ℂ)
    (hx : ∀ i, reflectFields odd H (x i) = c i • x i) :
    reflectFields odd H (orderedProduct x) = (∏ i, c i) • orderedProduct x := by
  induction l with
  | zero => simp [orderedProduct]
  | succ l ih =>
    rw [orderedProduct,map_mul,hx,ih _ (fun i => c i.succ) (fun i => hx i.succ),
      Fin.prod_univ_succ,smul_mul_assoc,mul_smul_comm,smul_smul]

namespace PairingData

variable (G : PairingData ι H T) (a : Fin l → ι)

theorem reflect_realize (P : Jets (Fin l) H) :
    reflectFields G.odd H ((G.fields.letters a).realize P) =
      (-1 : ℂ)^(oddPlaces G.odd a).card • (G.fields.letters a).realize P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,smul_add]
  | monomial p c =>
    rw [Letters.realize_monomial,map_smul,Letters.word,
      reflect_product G.odd (fun i => (G.fields.letters a).jet i (fun j => p (i,j)))
        (fun i => fieldSign G.odd (a i)) (fun i => reflect_jet _ _ _),
      smul_comm c]
    simp only [fieldSign,← Finset.prod_filter,Finset.prod_const,oddPlaces]

theorem reflect_class (P : JetClass l H) :
    reflectIn G.odd H (G.realizeClass a P) =
      (-1 : ℂ)^(oddPlaces G.odd a).card • G.realizeClass a P := by
  obtain ⟨Q,rfl⟩ := ((totals (Fin l) H).restrictScalars ℂ).mkQ_surjective P
  change reflectIn G.odd H (G.realizeClass a (jetClass _ _ Q)) = _
  rw [realizeClass_apply,reflectIn_mk,reflect_remove,reflect_realize,map_smul,map_smul]
  rfl

end PairingData

end HTProof.Pairing.Operator
end
