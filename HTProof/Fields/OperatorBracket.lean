module

public import HTProof.Fields.PairingData
public import HTProof.Fields.GradedInputs

/-!
# The bracket with values in interactions

Layer F, statement F2. An interaction is the integral of a local
operator over space. Total derivatives and constants count as zero, so
the space of interactions `In` is the space `Op` of the operators
without constant term modulo the total derivatives. An interaction
does not determine a local operator. Removing the constant term
commutes with total differentiation. The bracket therefore takes
values in `In`. It is defined on graded symmetric words, jointly in
all inputs of the prescribed lengths, with no choice of a realization
of the fields.
-/

@[expose] public section

noncomputable section

namespace HTProof.Pairing.Operator

variable {ι : Type} {H : ℕ}

namespace PairingData

variable {n l T : ℕ} (G : PairingData ι H T) {w : Fin l → Fin (n+1)}

def fields : Fields (derivatives G.odd H) T ι where
  odd := G.odd
  jet := jet G.odd
  step := step G.odd
  commute := commute G.odd
  pair := G.pair
  parity := G.parity

variable (hbar : Alg G.odd H) (hh : ∀ i, (derivatives G.odd H).D i hbar = 0)
  (hw : Monotone w) (hd : 0 < H+T)

/-- Fixed input lengths. The output can have any positive length. -/
def bracket (hh : ∀ i, (derivatives G.odd H).D i hbar = 0) (hw : Monotone w) (hd : 0 < H+T) :
    Inputs G.odd w H →ₗ[ℂ] In G.odd H :=
  (project G.odd H).comp (G.fields.bracket hbar hw hd hh)

include hh hw hd in
theorem bracket_word (a : Fin l → ι) (P : Jets (Fin l) H) :
    G.bracket hbar hh hw hd (inputWord G.odd w a P) =
      (totalsOp G.odd H).mkQ (remove G.odd H
        (wickBracket w (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) hbar T P)) := by
  change project G.odd H (G.fields.bracket hbar hw hd hh (inputWord G.fields.odd w a P)) = _
  rw [Fields.bracket_word, project_mk]
  rfl

end PairingData

end HTProof.Pairing.Operator
end
