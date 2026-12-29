module

public import HTProof.Fields.DefectExchange
public import HTProof.Fields.DefectTotals

/-!
# The amplitude as a function of the letters at the last vertex

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). Fix words `x 0, …, x (n-1)` at the
first `n` vertices. The sum over the graphs is a linear function `last` of a polynomial in the
derivatives of the letters `a i` at the last vertex. The coefficient `b` can depend on the number of
the odd letters among them. This gives the sign for moving these letters past the coefficients of
the other vertices.

* `last_swap`: the exchange of two neighbouring letters gives their Koszul sign.
* `last_total`: the function vanishes on total derivatives, for a vertex on the defect only on those
  along the defect.
* So it defines a linear map on the interactions in the bulk, if the last vertex is in the bulk
  (`bulkRule`). The case of a vertex on the defect is in `DefectLastRule.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R) (a : Fin l → ι)

/-- **The amplitude as a function of the letters `a i` at the last vertex**, or more precisely of a
polynomial in their derivatives. The words `x v` are at the other vertices. The coefficient is `b k`
for `k` odd letters at the last vertex. -/
def last : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  (amplitude G φ ℏ L D (b (oddPlaces G.odd a).card) (appendOwner (JetWord.owner x) l)
    (Fin.append (labels x) a)).comp (appendPolynomial (tensorJets (jets x)) l)

/-- The exchange of two neighbouring letters at the same vertex changes the amplitude by their
Koszul sign. -/
theorem adjacent (hG : G.fields.Compatible) (hd : 0 < h+r+(t+s)) (c : R)
    (w : Fin l → Fin (n+1)) (hw : Monotone w)
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (i j : Fin l) (hij : i.val+1 = j.val) (he : w i = w j) :
    amplitude G φ ℏ L D c w (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange G.odd (a i) (a j) • amplitude G φ ℏ L D c w a (tensorJets u) := by
  have hv (p) : w (Equiv.swap i j p) = w p := by
    by_cases hi : p = i
    · simp [hi,he]
    by_cases hj : p = j
    · simp [hj,he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have e : Reindex w w (Equiv.swap i j) := ⟨hv⟩
  have hm := amplitude_move G φ ℏ L D c a hG hd e (tensorJets u)
  rw [Equiv.symm_swap,withinSign_mono hw hv,adjacentSign _ _ _ _ hij] at hm
  rw [← rename_tensorJets,Equiv.symm_swap]
  exact hm

/-- The exchange of two neighbouring letters at the last vertex gives their Koszul sign. -/
theorem last_swap (hG : G.fields.Compatible) (hd : 0 < h+r+(t+s))
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ) (i j : Fin l) (hij : i.val+1 = j.val) :
    last G φ ℏ L D x b (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange G.odd (a i) (a j) • last G φ ℏ L D x b a (tensorJets u) := by
  have hc : (oddPlaces G.odd (a ∘ Equiv.swap i j)).card = (oddPlaces G.odd a).card := by
    simpa only [Equiv.symm_swap,Finset.card_map] using
      congrArg Finset.card (oddPlaces_move G.odd a (Equiv.swap i j))
  simp only [last,LinearMap.comp_apply,append_tensor,hc,append_swap]
  have he := adjacent G φ ℏ L D (Fin.append (labels x) a) hG hd (b (oddPlaces G.odd a).card)
    _ (append_mono _ (monotone_owner x) l) (Fin.append (jets x) u)
    (Fin.natAdd (size x) i) (Fin.natAdd (size x) j)
    (by simp [hij,Nat.add_assoc]) (by simp [appendOwner])
  rw [Fin.append_right,Fin.append_right] at he
  exact he

/-- Let there be at least two vertices, and one of them on the defect. The amplitude is zero on a
total derivative of the letters at the last vertex, in all directions if this vertex is in the bulk,
and in the directions along the defect if it is on the defect. -/
theorem last_total (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)
    (j : Fin (h+r)) (hv : Allowed D h r (Fin.last _,j)) (P : Jets (Fin l) (h+r)) :
    last G φ ℏ L D x b a (total j * P) = 0 := by
  rw [last,LinearMap.comp_apply,append_total (JetWord.owner x)]
  exact amplitude_total hc hL _ _ _ G φ ℏ _ hn hd _ j hv _

/-- The amplitude with the last vertex in the bulk is graded symmetric in the letters at this vertex
and zero on total derivatives. These are the properties (`SymbolRule`) by which it defines a linear
map on the interactions in the bulk. -/
def bulkRule (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D) :
    SymbolRule G.odd (h+r) (Response σ R) where
  act := last G φ ℏ L D x b
  swap := fun a u i j hij => last_swap G φ ℏ L D x b a hG (by omega) u i j hij
  total_zero := fun a j P => last_total G φ ℏ L D x b a hc hL hn hd j (fun e => (hu e).elim) P

end HTProof.Pairing.Marked
end
