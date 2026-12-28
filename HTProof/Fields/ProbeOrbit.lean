module

public import HTProof.Fields.ProbeCoefficient

/-!
# The graded symmetrization measured by a single test field

Layer F, F3. The parameter coefficient selects bijections, and
the field components select compatible labels. Moving each
surviving assignment to the identity leaves just the letter sign.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Koszul Operator Graph MvPolynomial
open scoped Classical

variable {ι : Type} {k n H T : ℕ}

variable (odd : ι → Bool) (b : Fin n → ι) (P : Jets (Fin n) H) (a : Fin n → ι)

/-- Sum over all compatible bijections, including the whole stabilizer
of a repeated label. -/
def orbit : Jets (Fin n) H :=
  ∑ π : Equiv.Perm (Fin n), if b = a ∘ π then
    letterSign (oddPlaces odd b) π • rename (Prod.map π id) P else 0

theorem orbit_zero (h : ∀ π : Equiv.Perm (Fin n), b ≠ a ∘ π) : orbit odd b P a = 0 :=
  Finset.sum_eq_zero fun π _ => ite_eq_right (h π)

section
variable {odd : ι → Bool} {a : Fin (k+1) → ι} (D : Detector odd a H T)
  (p : Fin (k+1) × Fin H → ℂ) (b : Fin (k+1) → ι) (π : Equiv.Perm (Fin (k+1)))
  (P : Jets (Fin (k+1)) H)

private theorem perm_term (hb : b = a ∘ π) :
    let φ := field odd a T p
    vertexJet (φ.separated b π) P • φ.coefficient b π =
      vertexJet (φ.separated a id) (letterSign (oddPlaces odd b) π •
        rename (Prod.map π id) P) • φ.coefficient a id := by
  intro φ
  have hn : ∀ i, φ.fn (b i) (π i) ≠ 0 := by
    intro i
    simp only [φ,field,hb,Function.comp_apply,ite_true]
    exact mode_nonzero _ _ _
  have he : b ∘ π.symm = a := by ext i; simp [hb]
  have hj : ⇑π ∘ ⇑π.symm = id := by ext i; simp
  have hv := φ.separated_move b π π
  have hc := φ.coefficient_move b π π hn
  rw [he,hj] at hv hc
  rw [hv,hc,map_smul,vertexJet_move π (φ.separated_regular b (Nat.succ_pos _) π) _
    (by rw [← hv]; exact φ.separated_regular _ (Nat.succ_pos _) _),smul_eq_mul,smul_smul]
  congr 1
  have hz := letterSign_sq (φ.oddForms b π) π
  have hw := letterSign_sq (oddPlaces odd b) π
  generalize letterSign (φ.oddForms b π) π = z, letterSign (oddPlaces odd b) π = w at hz hw ⊢
  linear_combination -vertexJet (φ.separated b π) P * (w*w*hz + hw)

private theorem wrong_label (hb : b ≠ a ∘ π) :
    vertexJet ((field odd a T p).separated b π) P = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  let φ := field odd a T p
  have hz := φ.separated_zero b π i (ite_eq_right hi)
  have ha := φ.separated_regular b (Nat.succ_pos _) π
  rw [hz] at ha
  have he := vertexJet_move (Equiv.refl _) ha 0 (by simpa using ha) P
  have hh : Prod.map (⇑(Equiv.refl (Fin (k+1)))) (id : Fin H → Fin H) = id := rfl
  simp only [zero_smul,zero_mul,hh,rename_id,AlgHom.id_apply] at he
  exact (congrArg (fun f => vertexJet f P) hz).trans he

theorem Detector.integrate_orbit (hp : Conserved p) :
    Grassmann.coeff D.K ((field odd a T p).integrateJets b P) =
      (probeMass H T * D.c) * eval p (orbit odd b P a) := by
  rw [TestField.integrateJets_apply,map_sum,orbit,map_sum,Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun π : Equiv.Perm (Fin (k+1)) => ⇑π)
    (fun _ _ h => Equiv.ext (congrFun h)) _ _ ?_ ?_
  · intro j hj
    rw [map_smul,D.vanish p b j (fun h => hj ⟨Equiv.ofBijective j h,rfl⟩),smul_zero]
  · intro π
    split
    · rename_i hb
      rw [perm_term p b π P hb,field_separated,map_smul (Grassmann.coeff D.K),
        probeForm_eval 0 p hp,D.diag,smul_eq_mul]
      ring
    · rename_i hb
      rw [wrong_label p b π P hb,zero_smul,map_zero,map_zero,mul_zero]

end

end HTProof.Pairing.Probe
end
