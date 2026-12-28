module

public import HTProof.Fields.DefectLast

/-!
# The exterior amplitude on the local quotient of normal jets

Section 7, F3. Multiply in the prescribed normal derivatives and
lift the tangential polynomial. Normal derivatives travel with their
letters. Exchanging neighboring letters and differentiating a whole
defect word give precisely the relations in the local quotient.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect LoopPolynomial

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R)
  (a : Fin l → Jet ι r)

def normalMonomial (h : ℕ) (z : Jet ι r) : MvPolynomial (Fin (h+r)) ℂ :=
  ∏ i, MvPolynomial.X (Fin.natAdd h i) ^ z.2 i

def liftJets (h : ℕ) (a : Fin l → Jet ι r) : Jets (Fin l) h →ₗ[ℂ] Jets (Fin l) (h+r) :=
  (LinearMap.mulRight ℂ (tensorJets (normalMonomial h ∘ a))).comp
    (rename (Prod.map id (Fin.castAdd r))).toLinearMap

theorem lift_tensor (u : Fin l → MvPolynomial (Fin h) ℂ) :
    liftJets h a (tensorJets u) =
      tensorJets (fun i => rename (Fin.castAdd r) (u i) * normalMonomial h (a i)) := by
  simp only [liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,tensorJets,map_prod,map_mul,Finset.prod_mul_distrib,rename_rename]
  rfl

theorem lift_total (j : Fin h) (P : Jets (Fin l) h) :
    liftJets h a (total j * P) = total (Fin.castAdd r j) * liftJets h a P := by
  simp only [liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,total,map_mul,map_sum,rename_X,mul_assoc]
  rfl


def defectRule (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) :
    SymbolRule (fun i : Jet ι r => G.odd i.1) h (Response σ R) where
  act := fun a => (last G φ ℏ L D x b (Prod.fst ∘ a)).comp (liftJets h a)
  swap := by
    intro m a u i j hij
    simp only [LinearMap.comp_apply,lift_tensor]
    exact last_swap G φ ℏ L D x b (Prod.fst ∘ a) hG (by omega)
      (fun i => rename (Fin.castAdd r) (u i) * normalMonomial h (a i)) i j hij
  total_zero := by
    intro m a p P
    rw [LinearMap.comp_apply,lift_total]
    exact last_total G φ ℏ L D x b _ hc hL hn hd (Fin.castAdd r p) (fun _ => p.isLt) _

variable (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)

def defectMap (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) : Local G.odd h r →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := Pairing.Defect.labels G.odd h t r)
    (defectRule G φ ℏ L D x b hG hc hL hn hd)

theorem defectMap_word (y : JetWord (Jet ι r) h) :
    defectMap G φ ℏ L D x b hG hc hL hn hd ((Pairing.Defect.labels G.odd h t r).wordClass y) =
      last G φ ℏ L D x b (liftWord y).label (tensorJets (liftWord y).jet) := by
  refine (PairingData.descend_word (G := Pairing.Defect.labels G.odd h t r)
    (defectRule G φ ℏ L D x b hG hc hL hn hd) y).trans ?_
  change last G φ ℏ L D x b _ (liftJets h y.label (tensorJets y.jet)) = _
  rw [lift_tensor]
  rfl

theorem defectMap_pack (z : Fin l → ι) (hl : 0 < l) (P : Jets (Fin l) (h+r)) :
    defectMap G φ ℏ L D x b hG hc hL hn hd (pack G.odd h t r z hl P) =
      last G φ ℏ L D x b z P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,pack_monomial G z hl d]
    erw [defectMap_word,lift_packed]
    simp only [tensor_separate]

def bulkMap (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D) : In G.odd (h+r) →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := G) (bulkRule G φ ℏ L D x b hG hc hL hn hd hu)

theorem bulkMap_word (hu : Fin.last _ ∉ D) (y : JetWord ι (h+r)) :
    bulkMap G φ ℏ L D x b hG hc hL hn hd hu (G.wordClass y) =
      last G φ ℏ L D x b y.label (tensorJets y.jet) := by
  rw [bulkMap,PairingData.descend_word]
  rfl

end HTProof.Pairing.Marked
end
