module

public import HTProof.Fields.IntrinsicIsolate

/-!
# The amplitude respects the relations of an interaction at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude `last G A φ ℏ L D x b a P` is the
sum over the connected graphs at the scale `L`, with the signs `volumeOrientation`, for the words
`x` at the first `n` vertices and the letters `a`, with the polynomial `P` in their derivatives, at
the last vertex.

* `last_swap`: if two neighbouring letters at the last vertex are exchanged, the amplitude is
  multiplied by their Koszul sign. `adjacent` is the statement for letters at any vertex.
* `last_total`: it is zero on total derivatives. If the last vertex is on the defect, only the
  directions along the defect are allowed here.

So the amplitude is a function of the interaction at the last vertex. `bulkRule` and `defectRule`
collect the two properties for words of the bulk and for words on the defect. The linear maps are
defined in `IntrinsicLastMap.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 155000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial

/-- If two neighbouring letters at the same vertex are exchanged, the amplitude is multiplied by
their Koszul sign. -/
theorem adjacent (ht : 0 < h+t) (c : R)
    (w : Fin l → Fin (n+1))
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (i j : Fin l) (hij : i.val+1 = j.val) (he : w i = w j) :
    amplitude G A φ ℏ L D c w (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange (Sum.elim G.odd A.odd) (a i) (a j) • amplitude G A φ ℏ L D c w a (tensorJets u) := by
  have e : Reindex w w (Equiv.swap i j) := ⟨(Lambda.adjacent i j hij he).owner⟩
  have hm := amplitude_move G A φ ℏ L D c a ht e (Lambda.adjacent i j hij he) (tensorJets u)
  rw [Equiv.symm_swap,adjacentSign _ _ _ _ hij] at hm
  rw [← rename_tensorJets,Equiv.symm_swap]
  exact hm

/-- If two neighbouring letters at the last vertex are exchanged, the amplitude is multiplied by
their Koszul sign. -/
theorem last_swap (ht : 0 < h+t)
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ) (i j : Fin l) (hij : i.val+1 = j.val) :
    last G A φ ℏ L D x b (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange (Sum.elim G.odd A.odd) (a i) (a j) • last G A φ ℏ L D x b a (tensorJets u) := by
  have hc : (oddPlaces (Sum.elim G.odd A.odd) (a ∘ Equiv.swap i j)).card = (oddPlaces (Sum.elim G.odd A.odd) a).card := by
    simpa only [Equiv.symm_swap,Finset.card_map] using
      congrArg Finset.card (oddPlaces_move (Sum.elim G.odd A.odd) a (Equiv.swap i j))
  simp only [last,LinearMap.comp_apply,append_tensor,hc,append_swap]
  have he := adjacent G A φ ℏ L D (Fin.append (JetWord.labels x) a) ht (b (oddPlaces (Sum.elim G.odd A.odd) a).card)
    (appendOwner (JetWord.owner x) l) (Fin.append (jets x) u)
    (Fin.natAdd (size x) i) (Fin.natAdd (size x) j)
    (by simp [hij,Nat.add_assoc]) (by simp [appendOwner])
  rw [Fin.append_right,Fin.append_right] at he
  exact he

/-- The amplitude is zero on a total derivative at the last vertex in the direction `j`. If the last
vertex is on the defect, `j` has to be a direction along the defect. -/
theorem last_total (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)
    (j : Fin (h+r)) (hv : Allowed D h r (Fin.last _,j)) (P : Jets (Fin l) (h+r)) :
    last G A φ ℏ L D x b a (total j * P) = 0 := by
  rw [last,LinearMap.comp_apply,append_total (JetWord.owner x)]
  exact amplitude_total G A φ ℏ L D _ _ hn hd ht hc hL _ j hv _

/-- The amplitude as a function of the word of the bulk at the last vertex, which is not on the
defect, with the relations of an interaction. -/
def bulkRule (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D) :
    SymbolRule G.odd (h+r) (Response σ R) where
  act := fun a => last G A φ ℏ L D x b (Sum.inl ∘ a)
  swap := by
    intro m a u i j hij
    exact last_swap G A φ ℏ L D x b (Sum.inl ∘ a) ht u i j hij
  total_zero := fun a j P =>
    last_total G A φ ℏ L D x b _ ht hc hL hn hd j (fun e => (hu e).elim) P

/-- The amplitude as a function of the word on the defect at the last vertex, with the relations of
an interaction. The normal derivatives of a letter belong to its label, and the total derivatives
are those along the defect. -/
def defectRule (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) :
    SymbolRule (theory G.odd A r).odd h (Response σ R) where
  act := fun a => (last G A φ ℏ L D x b (Prod.fst ∘ asJet ∘ a)).comp
    (Marked.liftJets h (asJet ∘ a))
  swap := by
    intro m a u i j hij
    have he (z : Label ι κ r) : Sum.elim G.odd A.odd (asJet z).1 = (theory G.odd A r).odd z := by
      cases z <;> rfl
    have hs := last_swap G A φ ℏ L D x b (Prod.fst ∘ asJet ∘ a) ht
      (fun i => rename (Fin.castAdd r) (u i) * Marked.normalMonomial h (asJet (a i))) i j hij
    simp only [LinearMap.comp_apply,Marked.lift_tensor,Function.comp_apply,Operator.exchange,he] at hs ⊢
    exact hs
  total_zero := by
    intro m a j P
    rw [LinearMap.comp_apply,Marked.lift_total]
    exact last_total G A φ ℏ L D x b _ ht hc hL hn hd (Fin.castAdd r j) (fun _ => j.isLt) _

end HTProof.Pairing.Defect.Intrinsic.Volume
end
