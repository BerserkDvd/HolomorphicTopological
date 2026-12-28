module

public import HTProof.Fields.PlaneWaves
public import HTProof.Fields.IntrinsicLambdaWord
public import HTProof.Fields.FormSources

/-!
# The brackets of words with background letters

Layer F, for the proof of D1 for theories with a defect. For the `λ`-brackets see `PlaneWaves.lean`.
A word with background letters has a body, the word without its background letters (`WordReading`),
and a momentum, the sum of the momenta of the background letters (`wordMomentum`). If the background
fields are plane waves, it is the body times the plane wave with this momentum, times a number
(`wordWeight`).

`PairingData.waveBracket` is the `λ`-bracket of words at given momenta, as a sum over matchings with
coefficients in the parameter algebra. The value is an interaction times the plane wave with the
sum of the momenta. `mixedWave` is the same for the sums over graphs with vertices in the bulk and
on the defect. Here the bulk momenta have all components and the output has the components along the
defect.

`mixLabel` and `lineLabel` describe the letters of the pair of theories with background fields for
the bulk: a background field and its restriction to the defect, with its normal derivatives.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Lambda MvPolynomial TensorProduct Koszul Graph
open scoped Classical

namespace Wave

variable {ι ν S : Type} {H T n : ℕ}

/-- The word `y` is the word `x` without its background letters. -/
structure WordReading (c : ν → ι ⊕ S) (x : JetWord ν H) (y : JetWord ι H) where
  reading : Reading c x.label y.label
  jet_eq : ∀ j, y.jet j = x.jet (reading.place j)

/-- The sum of the momenta of the background letters of a word. -/
def wordMomentum (c : ν → ι ⊕ S) (m : S → Mom H) (x : JetWord ν H) : Mom H :=
  ∑ i, letterMomentum c m (x.label i)

/-- The number given by the background letters of a word. -/
def wordWeight (c : ν → ι ⊕ S) (a : S → ℂ) (m : S → Mom H) (x : JetWord ν H) : ℂ :=
  ∏ i, Sum.elim (fun _ => 1) (fun s => a s * MvPolynomial.eval (m s) (x.jet i)) (c (x.label i))

end Wave

/-- The `λ`-bracket of words at the momenta `μ`, times the plane wave with the sum of the momenta.
The coefficients are multiplied in their order, with the sign for passing the words. -/
def Operator.PairingData.waveBracket {ι R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ}
    (G : PairingData ι H T) (y : Fin (n+1) → JetWord ι H) (μ : Fin (n+1) → Mom H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) : Wave.WaveIn G.odd H ⊗[ℂ] R :=
  ∑ p : Matching (JetWord.owner y), Wave.waveClass G.odd H (AddMonoidAlgebra.single (∑ i, μ i)
    (Lambda.term p μ (oddPlaces G.odd (JetWord.labels y)) (G.fields.coeff (JetWord.labels y))
      (G.fields.letters (JetWord.labels y)) 1 T (tensorJets (JetWord.jets y)))) ⊗ₜ[ℂ]
        (h ^ loops (n+1) p.val.card *
          collect (JetWord.degree G.odd ∘ y) t r Finset.univ)

namespace Defect.Intrinsic

open Wave

variable {ι κ S R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

/-- The labels in a vertex of a mixed graph: a letter of the bulk, a background letter, or a letter
of the defect. -/
def mixLabel : (ι ⊕ S) ⊕ κ → (ι ⊕ κ) ⊕ S
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr s) => .inr s
  | .inr k => .inl (.inr k)

/-- The labels on the defect. The restriction of a background field with its normal derivatives is a
background letter for each multi-index of normal derivatives. -/
def lineLabel : Label (ι ⊕ S) κ r → Label ι κ r ⊕ S × (Fin r → ℕ)
  | .inl (.inl i, b) => .inl (.inl (i, b))
  | .inl (.inr s, b) => .inr (s, b)
  | .inr k => .inl (.inr k)

/-- The amplitude of a normal derivative of a plane wave on the defect. -/
def lineAmplitude (a : S → ℂ) (m : S → Mom (h+r)) (q : S × (Fin r → ℕ)) : ℂ :=
  a q.1 * ∏ j, m q.1 (Fin.natAdd h j) ^ q.2 j

/-- The momentum along the defect. -/
def lineMomentum (m : S → Mom (h+r)) (q : S × (Fin r → ℕ)) : Mom h :=
  fun j => m q.1 (Fin.castAdd r j)

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- The bulk theory with a background letter for each element of `S`. -/
abbrev withBackground (S : Type) : PairingData (ι ⊕ S) (h+r) (t+s) := G.withSources fun _ => false

/-- The theory of the defect with the restrictions of the background letters. -/
theorem background_line : Background (theory (withBackground G S).odd A r) (theory G.odd A r)
    (lineLabel (S := S)) where
  odd_eq i := by rcases i with ⟨i | i, b⟩ | i <;> rfl
  pair_eq i j := by
    rcases i with ⟨i | i, b⟩ | i <;> rcases j with ⟨j | j, b'⟩ | j <;> rfl

/-- The `λ`-bracket of words in the bulk and on the defect, for the graphs with both kinds of
vertices, times the plane wave with the total momentum along the defect. -/
def mixedWave (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
    (ω : Orientation) (ℏ : R) (y : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) (μ : Fin (n+1) → Mom (h+r)) : WaveIn (theory G.odd A r).odd h ⊗[ℂ] R :=
  (ofClass (Defect.Momentum.tangent μ)).rTensor R
    (Momentum.bracket D hm hu hc G A ω ℏ y u c μ)

end Defect.Intrinsic
end HTProof.Pairing
end
