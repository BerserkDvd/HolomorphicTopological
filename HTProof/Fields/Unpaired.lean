module

public import HTProof.Fields.OperatorBracket

/-!
# Unpaired letters

F2. Either orientation of an edge through an unpaired letter gives zero.
This test uses only the pairing on the fields.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing
open Operator

/-- The letter `i` is not paired with any letter. -/
def Unpaired {ι : Type} {H T : ℕ} (G : PairingData ι H T) (i : ι) : Prop :=
  ∀ j, G.pair i j = 0 ∧ G.pair j i = 0

/-- A pair which contains an unpaired letter has the pairing zero. -/
theorem Unpaired.coeff_eq_zero {ι : Type} {H T k : ℕ} {G : PairingData ι H T} {a : Fin k → ι}
    {i : Fin k} (hi : Unpaired G (a i)) (e : Edge k) (he : i ∈ ends e) :
    G.fields.coeff a e = 0 := by
  unfold Fields.coeff
  split_ifs
  · rfl
  · simp only [ends, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (hi _).1
    · exact (hi _).2

end HTProof.Pairing
end
