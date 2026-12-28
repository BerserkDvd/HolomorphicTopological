module

public import HTProof.Fields.OrderedJets
public import HTProof.Fields.JetContraction

/-!
# Total derivatives in sums over pairings

Layer F, statement F2. Fix a list of input letters and the vertex of
each. Each pairing numbers the edges and the surviving letters. It
carries a constant factor, which can include the field pairing,
Koszul sign, and loop parameter. The same root is used throughout.

Differentiating one input gives zero if it is away from the root and
the derivative of the original sum otherwise. The result is uniform
in the choice of pairings and their constant factors.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {n l H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
variable (d : Derivatives H A) (w : Fin l → Fin (n + 1))

/-- A pairing with a connected Laman graph and k surviving letters.
The equivalence assigns the two ends of each pair and the unpaired letters
to distinct positions in the original list. -/
structure Term (T : ℕ) where
  m : ℕ
  k : ℕ
  G : Graph (n + 1) (m + 1)
  connected : G.Connected
  laman : G.Laman H T
  e : Fin l ≃ Letter (m + 1) (Fin k)
  r : Fin k → Fin (n + 1)
  atVertex : ∀ i, w i = owner G r (e i)
  weight : A
  constant : ∀ a, d.D a weight = 0

/-- The Leibniz sum on the letters at one input. -/
noncomputable def atInput (v : Fin (n + 1)) (a : Fin H) : Jets (Fin l) H :=
  ∑ i, if w i = v then X (i,a) else 0

variable {d w} (L : Letters d l)

namespace Term

variable (p : Term d w T)

def survivors : Letters d p.k where
  jet i := L.jet (p.e.symm (.inr (.inr i)))
  step i := L.step (p.e.symm (.inr (.inr i)))

noncomputable def reorder : Jets (Fin l) H →ₐ[ℂ] Jets (Letter (p.m + 1) (Fin p.k)) H :=
  rename (Prod.map p.e id)

theorem reorder_atInput (v : Fin (n + 1)) (a : Fin H) :
    p.reorder (atInput w v a) = inputTotal p.G p.r v a := by
  rw [atInput, map_sum, inputTotal]
  refine Fintype.sum_equiv p.e _ _ (fun i => ?_)
  rw [p.atVertex i, apply_ite p.reorder, map_zero, reorder, rename_X]
  rfl

noncomputable def action : Jets (Fin l) H →ₗ[ℂ] A :=
  (LinearMap.mulLeft ℂ p.weight).comp ((p.survivors L).realize.comp
    ((contract p.G p.r p.connected p.laman).comp p.reorder.toLinearMap))

theorem action_apply (P : Jets (Fin l) H) :
    p.action L P = p.weight * (p.survivors L).realize
      (contract p.G p.r p.connected p.laman (p.reorder P)) := rfl

theorem action_total (P : Jets (Fin l) H) (v : Fin (n + 1)) (a : Fin H) :
    p.action L (atInput w v a * P) =
      if v = Fin.last n then d.D a (p.action L P) else 0 := by
  rw [action_apply, map_mul p.reorder, p.reorder_atInput, contract_total, action_apply]
  split
  · rw [Letters.realize_total, d.leibniz, p.constant, zero_mul, zero_add]
  · rw [zero_mul, map_zero, mul_zero]

/-- If no letters survive, a differentiated input gives zero even
before passing to the quotient by total derivatives. -/
theorem action_total_empty (hk : p.k = 0) (P : Jets (Fin l) H) (v : Fin (n + 1)) (a : Fin H) :
    p.action L (atInput w v a * P) = 0 := by
  have he : (total a : Jets (Fin p.k) H) = 0 := by simp [total, hk]
  rw [action_apply, map_mul p.reorder, p.reorder_atInput, contract_total, he, ite_self,
    zero_mul, map_zero, mul_zero]

end Term

variable {β : Type} (s : Finset β) (p : β → Term d w T)

/-- The weighted sum on a fixed list of letters, allowing the number
of pairs to vary from summand to summand. -/
noncomputable def bracket : Jets (Fin l) H →ₗ[ℂ] A :=
  ∑ i ∈ s, (p i).action L

/-- F2 on ordered letters. In the root convention the primitive is
the same sum with the derivative removed, or zero. -/
theorem bracket_total (P : Jets (Fin l) H) (v : Fin (n + 1)) (a : Fin H) :
    bracket L s p (atInput w v a * P) =
      d.D a (if v = Fin.last n then bracket L s p P else 0) := by
  simp only [bracket, LinearMap.sum_apply, Term.action_total]
  split <;> simp

/-- Sum of the total derivative subspaces, one for each input and direction. -/
noncomputable def inputDerivatives (w : Fin l → Fin (n + 1)) (H : ℕ) :
    Submodule ℂ (Jets (Fin l) H) :=
  Submodule.span ℂ {Q | ∃ (v : Fin (n + 1)) (a : Fin H) (P : Jets (Fin l) H), Q = atInput w v a * P}

theorem bracket_maps_derivatives :
    inputDerivatives w H ≤ (outputDerivatives d).comap (bracket L s p) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, a, P, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, bracket_total]
  exact Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range (d.D a) from ⟨_,rfl⟩)

/-- The induced map on jet polynomials modulo total derivatives at every input. -/
noncomputable def bracketOnQuotient :
    (Jets (Fin l) H ⧸ inputDerivatives w H) →ₗ[ℂ] (A ⧸ outputDerivatives d) :=
  (inputDerivatives w H).mapQ (outputDerivatives d) (bracket L s p)
    (bracket_maps_derivatives L s p)

theorem bracketOnQuotient_mk (P : Jets (Fin l) H) :
    bracketOnQuotient L s p (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk (bracket L s p P) := rfl

end HTProof.Pairing
