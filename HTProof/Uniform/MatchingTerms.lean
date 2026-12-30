module

public import HTProof.Fields.MatchingAmplitude
public import HTProof.Strings.SurfaceMaps
public import HTProof.Uniform.Bracket

/-!
# The term of a matching as an element of the algebra of words

Layer F, for statement M4 (c) of `SPEC.md`, section 8. Let the letters `φ_(a 1), …, φ_(a l)` be placed at the vertices
of a graph, let `σ` map each of them to the next one of its word, and let `p` be a matching. In the brackets of
`Bracket.lean` the term of `p` is an interaction, that is, a class modulo total derivatives. Here the same term is an
element of the algebra of cyclic words, with nothing divided out (`gluedWords`). It is also defined if no letter
remains.

By `gluedWords_move` and `exists_matchings` the terms change by the sign of Koszul for the letters at each vertex, if
the letters are numbered in another way.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open scoped Classical

variable {ι A : Type} (q : Types ι A) {H T n l : ℕ} (R : Type) [Ring R] [Algebra ℂ R]

/-! ## The term of a matching -/

section Definition

variable (G : PairingData ι H T) (ε : ℂ) {w : Fin l → Fin (n + 1)} (a : Fin l → ι) (σ : Perm (Fin l)) (p : Matching w)

/-- **The operator of a matching.** It maps a polynomial in the derivatives of the letters to a polynomial in the
derivatives of the remaining letters. The signs, the pairings and the factor `ε` for every loop are those of
`PairingData.output`. It is zero unless the matching is not empty and has a Laman graph. -/
def operatorJet : Jets (Fin l) H →ₗ[ℂ] Jets (Fin (unused p).card) H :=
  if p.val.Nonempty ∧ (graph p).Laman H T then
    ε ^ loops (n + 1) p.val.card •
      (diagonal (H + T) (n + 1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) • wickJet p T
  else 0

/-- If a letter remains, the class of the polynomial modulo total derivatives is the output of the bracket. -/
theorem jetClass_operatorJet (hu : (unused p).Nonempty) (P : Jets (Fin l) H) :
    jetClass _ _ (operatorJet G ε a p P) = G.output a ε p P := by
  rw [operatorJet, PairingData.output]
  by_cases h : p.val.Nonempty ∧ (graph p).Laman H T
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hu⟩]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    rfl

/-- The two conditions can be omitted, because without them the operator of the graph is zero. -/
theorem operatorJet_eq : operatorJet G ε a p = ε ^ loops (n + 1) p.val.card •
    (diagonal (H + T) (n + 1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) • wickJet p T := by
  rw [operatorJet]
  split_ifs with h
  · rfl
  · have h1 : wickJet p T = (0 : Jets (Fin l) H →ₗ[ℂ] _) := LinearMap.ext fun P =>
      PairingData.wickJet_off_laman p P h
    rw [h1, smul_zero, smul_zero]

/-- **The term of a matching**: the words along the boundary of the surface, with the polynomial `operatorJet` in the
derivatives of their letters, times the weight of the surface. -/
def gluedWords : Jets (Fin l) H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  (TensorProduct.mk ℂ (Words G.odd H) (Coeff A R)).flip (surface p σ q a R) ∘ₗ
    traces G.odd H (a ∘ freeLabel p) (newWords p σ) ∘ₗ operatorJet G ε a p

theorem gluedWords_apply (P : Jets (Fin l) H) : gluedWords q R G ε a σ p P =
    traces G.odd H (a ∘ freeLabel p) (newWords p σ) (operatorJet G ε a p P) ⊗ₜ[ℂ] surface p σ q a R := rfl

variable {G a p}

/-- The term is zero if the pairing of one of the pairs is zero. -/
theorem operatorJet_eq_zero (h : ∏ e ∈ p.val, G.fields.coeff a e = 0) : operatorJet G ε a p = 0 := by
  rw [operatorJet_eq, wickFactor, h, mul_zero, mul_zero, zero_smul, smul_zero]

/-- The term is zero unless the matching is not empty and has a Laman graph. -/
theorem gluedWords_support {P : Jets (Fin l) H} (h : gluedWords q R G ε a σ p P ≠ 0) :
    p.val.Nonempty ∧ (graph p).Laman H T := by
  by_contra h1
  refine h ?_
  rw [gluedWords_apply, operatorJet, ite_eq_right h1, LinearMap.zero_apply, map_zero, zero_tmul]

variable {q σ}

/-- The two letters of a pair with a pairing which is not zero have opposite types. So the type of the index is constant
along the index lines. -/
theorem constant_of_coeff (hq : Opposite q G) (hσ : q.Closed a σ) (h : ∏ e ∈ p.val, G.fields.coeff a e ≠ 0) :
    Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) (q.src ∘ a) := by
  refine constant_types hσ fun e he => hq _ _ ?_
  have h1 := Finset.prod_ne_zero_iff.mp h e he
  rwa [show G.fields.coeff a e = G.pair (a (ofLex e).1) (a (ofLex e).2) from
    ite_eq_right (p.prop.ordered e he).ne] at h1

end Definition

/-! ## Another numbering of the letters -/

section Move

variable {q} {G : PairingData ι H T} (ε : ℂ) {w w' : Fin l → Fin (n + 1)} {π : Perm (Fin l)} (h : Reindex w w' π)
  (a : Fin l → ι) (σ : Perm (Fin l)) (p : Matching w)

/-- The partners of the letters after another numbering. -/
theorem partner_move (x : Fin l) :
    Surface.partner (places (h.move p)) (π x) = π (Surface.partner (places p) x) := by
  have h1 (y : Positions p) : Surface.flip _ _ (moveSlots (h.edges p) (h.free p) (swapEnds (Reindex.turned π p) y)) =
      moveSlots (h.edges p) (h.free p) (swapEnds (Reindex.turned π p) (Surface.flip _ _ y)) := by
    rcases y with i | i | i
    · by_cases hi : i ∈ Reindex.turned π p <;> simp [Surface.flip, moveSlots, swapEnds, hi]
    · by_cases hi : i ∈ Reindex.turned π p <;> simp [Surface.flip, moveSlots, swapEnds, hi]
    · simp [Surface.flip, moveSlots, swapEnds]
  apply (places (h.move p)).injective
  rw [h.places_move]
  simp only [Surface.partner, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h.places_move, h1]

/-- The boundary of the surface after another numbering of the letters. -/
theorem embeds_move : Lines.Embeds (Surface.boundary (places (h.move p)) (π.permCongr σ))
    (Surface.rest (places (h.move p))) (Surface.boundary (places p) σ) (Surface.rest (places p)) π :=
  Surface.embeds_boundary π.injective (fun x => by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply])
    (partner_move h p) fun x hx => absurd (π.surjective x) hx

/-- The new words after another numbering of the letters. -/
theorem newWords_move : newWords (h.move p) (π.permCongr σ) = (h.free p).permCongr (newWords p σ) := by
  refine Equiv.ext fun k => ?_
  obtain ⟨k, rfl⟩ := (h.free p).surjective k
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact (embeds_move h σ p).next_map _ (Surface.rest_injective _) (h.free_apply p k) (h.free_apply p _)

/-- The surface does not depend on the numbering of the letters. -/
theorem surface_move
    (hc : Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) (q.src ∘ a)) :
    surface (h.move p) (π.permCongr σ) q (a ∘ π.symm) R = surface p σ q a R := by
  have h0 : (h.move p).val.card = p.val.card := by simp [Reindex.move]
  have h1 : genus (h.move p) (π.permCongr σ) = genus p σ := by
    refine Surface.genus_congr (n + 1) 0 ?_ (cycleCount_conj π σ) ?_
    · rw [Fintype.card_fin, Fintype.card_fin, h0]
    · refine Eq.trans (congrArg cycleCount (Equiv.ext fun x => ?_))
        (cycleCount_conj π (Surface.boundary (places p) σ))
      obtain ⟨x, rfl⟩ := π.surjective x
      rw [(embeds_move h σ p).step, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [surface, surface, h1]
  refine congrArg (fun y => (_ * y) ⊗ₜ[ℂ] (1 : R)) ?_
  have h2 : (q.src ∘ a ∘ π.symm) ∘ π = q.src ∘ a := funext fun x => by simp
  refine (Fintype.prod_equiv ((embeds_move h σ p).closedEquiv (Surface.rest_injective _) (Surface.rest_injective _))
    _ _ fun c => ?_).symm
  refine congrArg (fun t => MvPolynomial.X (some t)) ?_
  refine Eq.trans ?_ ((embeds_move h σ p).closedEquiv_out (a := q.src ∘ a ∘ π.symm) (Surface.rest_injective _)
    (Surface.rest_injective _) (by rw [h2]; exact hc) c).symm
  exact (congrFun h2 _).symm

variable (hd : 0 < H + T) (hG : G.fields.Compatible)
include hd hG

/-- The operator of a matching after another numbering of the letters. -/
theorem operatorJet_move (P : Jets (Fin l) H) :
    operatorJet G ε (a ∘ π.symm) (h.move p) (MvPolynomial.rename (Prod.map π id) P) =
      (withinSign (oddPlaces G.odd a) w π * letterSign (freeOdd p (oddPlaces G.odd a)) (h.free p)) •
        MvPolynomial.rename (Prod.map (h.free p) id) (operatorJet G ε a p P) := by
  have h0 : (h.move p).val.card = p.val.card := by simp [Reindex.move]
  rw [operatorJet_eq, operatorJet_eq, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h.jet_move p hd, oddPlaces_move,
    h.factor (s := oddPlaces G.odd a) p (G.fields.pair_parity a) (G.fields.transports a hG π),
    show loops (n + 1) (h.move p).val.card = loops (n + 1) p.val.card by rw [h0], map_smul, map_smul]
  simp only [smul_smul]
  congr 1
  have ha := edgeOrder_sq (h.edges p) (H + T)
  have ho := orientation_sq (Reindex.turned π p) (H + T)
  generalize edgeOrder (h.edges p) (H + T) = x, orientation (Reindex.turned π p) (H + T) = y,
    letterSign (freeOdd p (oddPlaces G.odd a)) (h.free p) = z at *
  linear_combination ε ^ loops (n + 1) p.val.card * diagonal (H + T) (n + 1) * withinSign (oddPlaces G.odd a) w π *
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p * z * (y ^ 2 * ha + ho)

variable (hq : Opposite q G) {σ} (hσ : q.Closed a σ)
include hq hσ

/-- **Another numbering of the letters.** The term of a matching changes by the sign of Koszul for the letters at each
vertex. -/
theorem gluedWords_move (P : Jets (Fin l) H) :
    gluedWords q R G ε (a ∘ π.symm) (π.permCongr σ) (h.move p) (MvPolynomial.rename (Prod.map π id) P) =
      withinSign (oddPlaces G.odd a) w π • gluedWords q R G ε a σ p P := by
  rw [gluedWords_apply, gluedWords_apply, operatorJet_move ε h a p hd hG]
  by_cases h0 : ∏ e ∈ p.val, G.fields.coeff a e = 0
  · rw [operatorJet_eq_zero ε h0]
    simp only [LinearMap.zero_apply, map_zero, smul_zero, zero_tmul]
  have h1 : (a ∘ π.symm) ∘ freeLabel (h.move p) = (a ∘ freeLabel p) ∘ (h.free p).symm := funext fun k => by
    obtain ⟨k, rfl⟩ := (h.free p).surjective k
    simp [h.free_apply]
  rw [surface_move R h a σ p (constant_of_coeff hq hσ h0), h1, newWords_move, map_smul, traces_renumber,
    show oddPlaces G.odd (a ∘ freeLabel p) = freeOdd p (oddPlaces G.odd a) from G.fields.free_odd a p, smul_smul,
    mul_assoc, letterSign_sq, mul_one, smul_tmul']

end Move

/-- **Another numbering of the letters**, for all matchings together. A bijection `ρ` of the letters which respects the
vertices gives a bijection of the matchings, which respects the letters without a partner. The terms change by the sign
of Koszul for the letters at each vertex. -/
theorem exists_matchings {l' : ℕ} (ρ : Fin l ≃ Fin l') {w : Fin l → Fin (n + 1)} {w' : Fin l' → Fin (n + 1)}
    (hρ : ∀ s, w' (ρ s) = w s) {G : PairingData ι H T} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hq : Opposite q G) {a : Fin l → ι} {σ : Perm (Fin l)} (hσ : q.Closed a σ) :
    ∃ M : Matching w ≃ Matching w', (∀ p s, ρ s ∈ unused (M p) ↔ s ∈ unused p) ∧
      ∀ p P, gluedWords q R G ε (a ∘ ρ.symm) (ρ.permCongr σ) (M p) (MvPolynomial.rename (Prod.map ρ id) P) =
        (∏ v, letterSign ((oddPlaces G.odd a).filter fun s => w s = v) ρ) • gluedWords q R G ε a σ p P := by
  obtain rfl : l = l' := Fin.equiv_iff_eq.mp ⟨ρ⟩
  have h : Reindex w w' ρ := ⟨hρ⟩
  exact ⟨h.equiv, h.mem_free, fun p P => gluedWords_move R ε h a p hd hG hq hσ P⟩

end HTProof.Uniform
end
