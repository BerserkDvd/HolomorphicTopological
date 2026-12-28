module

public import HTProof.Fields.IteratedBracket
public import HTProof.Fields.LoopPolynomial

/-!
# The bracket of interactions with a loop parameter

Layer F, statement F2. Keep the loop variable independent of the
operator algebra. For any complex algebra and any element h of
it, each matching contributes its ordinary coefficient tensored
with h raised to the loop number. The bracket factors through the
graded input quotient before specializing the loop variable.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct Polynomial LoopPolynomial
open scoped Classical

variable {ι R S : Type} {n l H T : ℕ} {w : Fin l → Fin (n+1)}
  [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

theorem input_induction {odd : ι → Bool} {motive : Inputs odd w H → Prop} (x : Inputs odd w H)
    (word : ∀ a P, motive (inputWord odd w a P))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (zero : motive 0) : motive x := by
  obtain ⟨v,rfl⟩ := (inputRelations odd w H).mkQ_surjective x
  induction v using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | single a P => exact word a P
  | add v u hv hu => rw [map_add]; exact add _ _ hv hu

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (p : Matching w) (P : Jets (Fin l) H)
  (h : R) (hw : Monotone w) (hd : 0 < H+T)

theorem output_scale (c : ℂ) :
    G.output a c p P = (c ^ loops (n+1) p.val.card) • G.output a 1 p P := by
  unfold output
  split <;> simp

def loopOutput : JetClass (unused p).card H ⊗[ℂ] R :=
  G.output a 1 p P ⊗ₜ[ℂ] (h ^ loops (n+1) p.val.card)

/-- Recover the polynomial tensor from the family of scalar brackets.
The word formula below determines this map on a spanning set. -/
def loopBracket : Inputs G.odd w H →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  ((aeval h).toLinearMap.lTensor (In G.odd H)).comp
    ((values (In G.odd H)).leftInverse.comp
      (LinearMap.pi fun c : ℂ => G.bracket (algebraMap ℂ _ c)
        (fun i => derivative_scalar G.odd i c) hw hd))

theorem loopBracket_word :
    G.loopBracket h hw hd (inputWord G.odd w a P) =
      ∑ q : Matching w, (G.realizeClass (a ∘ freeLabel q)).rTensor R (G.loopOutput a q P h) := by
  have he : (LinearMap.pi fun c : ℂ => G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)
      hw hd) (inputWord G.odd w a P) =
      values (In G.odd H) (∑ q : Matching w, G.realizeClass (a ∘ freeLabel q) (G.output a 1 q P)
        ⊗ₜ[ℂ] (X ^ loops (n+1) q.val.card : ℂ[X])) := by
    funext c
    rw [LinearMap.pi_apply,bracket_output,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [output_scale _ _ _ _ c,map_smul,values_tmul,eval_pow,eval_X]
  rw [loopBracket,LinearMap.comp_apply,LinearMap.comp_apply,he,
    LinearMap.leftInverse_apply_of_inj (values_ker _)]
  simp [loopOutput]

/-- With a nilpotent loop parameter all matchings of sufficiently
large loop number disappear before passing to interactions. -/
theorem loopOutput_cutoff {b : ℕ} (hb : h ^ b = 0) (hp : b ≤ loops (n+1) p.val.card) :
    G.loopOutput a p P h = 0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
  rw [loopOutput,hj,pow_add,hb,zero_mul,TensorProduct.tmul_zero]

theorem loopBracket_cutoff {b : ℕ} (hb : h ^ b = 0) :
    G.loopBracket h hw hd (inputWord G.odd w a P) =
      ∑ q : Matching w with loops (n+1) q.val.card < b,
        (G.realizeClass (a ∘ freeLabel q)).rTensor R (G.loopOutput a q P h) := by
  rw [loopBracket_word]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hn => ?_
  have he : b ≤ loops (n+1) q.val.card := le_of_not_gt (fun hl => hn (Finset.mem_filter.mpr ⟨hq,hl⟩))
  rw [loopOutput_cutoff _ _ _ _ _ hb he,map_zero]

theorem loopBracket_map (φ : R →ₐ[ℂ] S) (x : Inputs G.odd w H) :
    φ.toLinearMap.lTensor _ (G.loopBracket h hw hd x) = G.loopBracket (φ h) hw hd x := by
  induction x using input_induction with
  | word a P => simp [loopBracket_word,loopOutput]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | zero => simp

theorem loopBracket_eval (x : Inputs G.odd w H) (c : ℂ) :
    values _ (G.loopBracket (X : ℂ[X]) hw hd x) c =
      G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c) hw hd x := by
  induction x using input_induction with
  | word a P =>
    rw [loopBracket_word,bracket_output,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [loopOutput,LinearMap.rTensor_tmul,values_tmul,eval_pow,eval_X,
      output_scale _ _ _ _ c,map_smul]
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy,map_add]
  | zero => simp

/-- Scalar bracket identities between presentations of possibly
different lengths persist for every choice of the loop parameter. -/
theorem loopBracket_eq {m j : ℕ} {v : Fin m → Fin (j+1)} (hv : Monotone v)
    (x : Inputs G.odd w H) (y : Inputs G.odd v H)
    (e : ∀ c : ℂ, G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar _ i c) hw hd x =
      G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar _ i c) hv hd y) :
    G.loopBracket h hw hd x = G.loopBracket h hv hd y := by
  unfold loopBracket
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  congr 2
  exact funext e

theorem loopBracket_permute (hG : G.fields.Compatible) (ρ : Equiv.Perm (Fin (n+1)))
    (hp : Koszul.Parity (oddPlaces G.odd a) w (H+T)) :
    G.loopBracket h (Tuple.monotone_sort (ρ ∘ w)) hd (G.groupedInput a (ρ ∘ w) P) =
      G.loopBracket h (Tuple.monotone_sort w) hd (G.groupedInput a w P) := by
  apply loopBracket_eq
  intro c
  exact G.bracket_permute a _ _ hG ρ hp hd P

end Operator.PairingData
end HTProof.Pairing
end
