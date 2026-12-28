module

public import HTProof.Fields.DefectInsertClass

/-!
# The two exterior maps

Section 7, D3. A tuple of ordinary vertices defines one linear
map for each possible kind of insertion. The unmarked bulk case
is accounted for in the pure bulk Ward identity.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

open Koszul JetWord LoopPolynomial
variable {n k : ℕ} {radius : Λ} (hradius : 0 < radius) {L : Λ} (hL : 0 < L)

def extended {α β : Type} (x : Fin n → α ⊕ β) (q : Prop) : Finset (Fin (n+1)) :=
  Finset.univ.filter (Fin.lastCases q (fun j => j ∈ marked x))

@[simp] theorem extended_last {α β : Type} (x : Fin n → α ⊕ β) (q : Prop) :
    Fin.last _ ∈ extended x q ↔ q := by simp [extended]

variable (x : Fin n → B.Index ⊕ Y.Index)
  (y : Fin (k+1) → B.Index ⊕ Y.Index)

abbrev input := Sum.elim B.word (liftWord ∘ Y.word) ∘ x
abbrev signsAt := Sum.elim B.parity Y.parity ∘ x
abbrev scalars := Sum.elim B.coeff Y.coeff ∘ x

def scalarProduct := collect (degree G.odd ∘ input B Y x)
  (signsAt B Y x) (scalars B Y x) Finset.univ

def lastParam := Marked.crossed (∑ i, signsAt B Y x i) (scalarProduct B Y x)

def weightSign (radius : Λ) (D : Finset (Fin n)) (h t r s : ℕ) :=
  if Graph.Defect.Weights.face radius then faceSign D h t r s else volumeSign D h t r s

def applyBulk : In G.odd (h+r) ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  if hn : 0 < n then
    if hd : (extended x False).Nonempty then
      weightSign radius (extended x False) h t r s •
        LoopPolynomial.carry (Marked.bulkMap G φ P.hbar radius (extended x False) (input B Y x)
          (lastParam B Y x) hG hc hradius hn hd (by simp))
    else 0
  else 0

def applyDefect : Local G.odd h r ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  if hn : 0 < n then
    weightSign radius (extended x True) h t r s •
      LoopPolynomial.carry (Marked.defectMap G φ P.hbar radius (extended x True) (input B Y x)
        (lastParam B Y x) hG hc hradius hn ⟨Fin.last _,by simp⟩)
  else 0

def innerBulk (codim : 0 < r+s) : In G.odd (h+r) ⊗[ℂ] R :=
  if (marked y).Nonempty then 0
  else G.wordBracket (Nat.lt_of_lt_of_le codim (by omega : r+s ≤ h+r+(t+s))) (words B Y y) (parities B Y y) (coefficients B Y y) P.hbar

def innerDefect (codim : 0 < r+s) : Local G.odd h r ⊗[ℂ] R :=
  faceSign (marked y) h t r s • etaTuple codim B Y y

def pairValue : Response σ R :=
  applyBulk φ B Y hG hc hL x (innerBulk B Y y hc) +
    applyDefect φ B Y hG hc hL x (innerDefect B Y y hc)

def inserted (D : Finset (Fin (n+1))) : Response σ R :=
  if D.Nonempty then
    weightSign L D h t r s • Marked.contracted G φ P.hbar L D (input B Y x) hc
      (∑ i, signsAt B Y x i) (scalarProduct B Y x) (marked y)
      (words B Y y) (parities B Y y) (coefficients B Y y)
  else 0

theorem pairValue_eq (hn : 0 < n) (hk : 0 < k) :
    pairValue φ B Y hG hc hL x y =
      inserted φ B Y hc x y (L := L) (extended x (marked y).Nonempty) := by
  have hp := tuple_profile B Y y
  rw [pairValue,inserted,innerBulk,innerDefect,etaTuple]
  by_cases he : (marked y).Nonempty
  · rw [ite_eq_left he,map_zero,zero_add,dite_eq_left he,applyDefect,dite_eq_left hn,
      show (marked y).Nonempty = True from propext (iff_true_intro he),
      ite_eq_left (show (extended x True).Nonempty from ⟨Fin.last _,by simp⟩),
      LinearMap.smul_apply,lastParam]
    exact congrArg (weightSign L (extended x True) h t r s • ·)
      (Marked.defect_contract G φ P.hbar L (extended x True) (input B Y x) hG hc hL hn
        ⟨Fin.last _,by simp⟩ (∑ i, signsAt B Y x i) (scalarProduct B Y x) (marked y)
        (words B Y y) (parities B Y y) (coefficients B Y y) he hk hp)
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    rw [ite_eq_right he,dite_eq_right he,smul_zero,map_zero,add_zero,applyBulk,dite_eq_left hn,
      show (marked y).Nonempty = False from propext (iff_false_intro he),hz]
    rw [hz] at hp
    split
    · rename_i hd
      rw [LinearMap.smul_apply,lastParam]
      exact congrArg (weightSign L (extended x False) h t r s • ·)
        (Marked.bulk_contract G φ P.hbar L (extended x False) (input B Y x) hG hc hL hn hd
          (∑ i, signsAt B Y x i) (scalarProduct B Y x) (words B Y y) (parities B Y y)
          (coefficients B Y y) (by simp) hp)
    · rw [LinearMap.zero_apply]

end HTProof.Pairing.Defect.Oriented
end
