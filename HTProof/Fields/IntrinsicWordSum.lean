module

public import HTProof.Fields.DeformationWordSum
public import HTProof.Fields.IntrinsicTarget

/-!
# Factor the ordered coefficients out of the two-colour collision

Once the typed words are fixed, the field degrees and integrations
determine every Koszul crossing. The coefficient degrees in a
presentation need only agree modulo two. Thus all the dependence on
the parameters at the inputs goes through their ordered product.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator Koszul TensorProduct
namespace WordSum
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s n : ℕ}

theorem collect_eq (f u d : Fin n → ℕ) (hu : Profile f u d) (c : Fin n → R) :
    collect f u c Finset.univ =
      koszulPairs (fun i j => interchange (f i + d i) (f j)) (indices Finset.univ) •
        (List.ofFn c).prod := by
  have he : (fun i j => interchange (u i) (f j)) =
      (fun i j => interchange (f i + d i) (f j)) := by
    funext i j
    have hp : (-1 : ℂ)^(f i + d i) = (-1 : ℂ)^u i := by
      rw [pow_add,← hu i,pow_add,← mul_assoc,negOne_sq,one_mul]
    rw [interchange,interchange,pow_mul,pow_mul,hp]
  rw [collect,he,indices_univ,List.map_ofFn,Function.comp_id]

abbrev Letter (ι κ : Type) (h r : ℕ) :=
  JetWord ι (h+r) ⊕ JetWord (Label ι κ r) h

def flatten : Letter ι κ h r → JetWord (ι ⊕ κ) (h+r) := Sum.elim (bulkWord κ) defectWord

section Rule
open JetWord
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (χ : Orientation) (hc : 0 < r+s) (ℏ : R)

def kernel (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (p : Matching (JetWord.owner x)) :
    R →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let y := JetWord.labels x
    let C := colors D (JetWord.owner x) y p
    let z := realize A (y ∘ freeLabel p) hp.2 G.odd
      (outputSymbol D hd hu (freeOwner p) (graph p) hp.1 C (allowed D _ y p) hc t
        (differences _ _ _ (arrange p (tensorJets (jets x)))))
    (χ D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D (JetWord.owner x) y) p) •
      (TensorProduct.mk ℂ _ R z).comp (LinearMap.mulLeft ℂ (ℏ ^ loops (n+1) p.val.card))
  else 0

theorem kernel_collect (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    etaTerm D hd hu hc G A χ ℏ x u c p =
      kernel G A χ hc ℏ D hd hu x p (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) := by
  unfold kernel etaTerm
  split <;> rfl

def rule (z : Fin (n+1) → Letter ι κ h r) : R →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  let x := flatten ∘ z
  let f := degree (Sum.elim G.odd A.odd) ∘ x
  let D := marked z
  if hp : D.Nonempty ∧ Dᶜ.Nonempty then
    let sign := koszulPairs (fun i j => interchange (f i + profile D h t r s i) (f j))
      (indices Finset.univ)
    sign • ∑ p, kernel G A χ hc ℏ D hp.1 hp.2 x p
  else 0

end Rule

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (hc : 0 < r+s)

def letter : B.Index ⊕ Y.Index → Letter ι κ h r := Sum.map B.word Y.word

theorem tuple (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    etaTuple B Y χ hc e = rule G A χ hc P.hbar (letter B Y ∘ e)
      (List.ofFn (Sum.elim B.coeff Y.coeff ∘ e)).prod := by
  have hm : marked (letter B Y ∘ e) = marked e := by
    ext i
    simp only [marked,Finset.mem_filter,Function.comp_apply]
    unfold letter
    cases e i <;> rfl
  have hw : flatten ∘ (letter B Y ∘ e) =
      Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> rfl
  unfold etaTuple rule
  dsimp only
  simp only [hm]
  rw [hw]
  split
  · rw [LinearMap.smul_apply,LinearMap.sum_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kernel_collect,collect_eq _ _ _ (tuple_profile B Y e),map_smul]
  · rfl

theorem order (k : ℕ) :
    etaOrder B Y χ hc k =
      (Nat.factorial (k+2) : ℂ)⁻¹ • Defect.WordSum.ordered (letter B Y)
        (Sum.elim B.coeff Y.coeff) (rule (n := k+1) G A χ hc P.hbar) := by
  simp only [etaOrder,Defect.WordSum.ordered,tuple]

end WordSum
end HTProof.Pairing.Defect.Intrinsic
end
