module

public import HTProof.Fields.AppendJets
public import HTProof.Uniform.MatchingTerms

/-!
# The words at one vertex

Layer F, for statement M4 (c) of `SPEC.md`, section 8. The sum of the terms of all matchings (`gluedSum`) is a function
of the letters at the vertices, of their derivatives, and of the permutation which maps each letter to the next one of
its word. Here the letters at all vertices but one are fixed, and the sum is a function of the letters at this vertex
`v` (`slotSum`).

* `gluedSum_tuple`: for a tuple of products of closed words the sum is the value of this function at the member `v`.
* `slotSum_renumber`: if the letters at `v` are written in another order, the sum changes by the sign of Koszul.
* `slotSum_total`: a total derivative at `v` gives zero, if `v` is not the last vertex. The operator of a graph is an
  integral over the positions of all vertices but the last one, which is at the origin.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets index place owner_place labels_place jets_place place_strict
  appendPolynomial)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## The sum as a function of the letters at one vertex -/

section Slot

variable (q R) in
/-- **The sum of the terms of all matchings** of the letters `φ_(a 1), …, φ_(a l)` at the vertices `w`. -/
def gluedSum (G : PairingData ι H T) (ε : ℂ) {n l : ℕ} (w : Fin l → Fin (n + 1)) (a : Fin l → ι) (σ : Perm (Fin l)) :
    Jets (Fin l) H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R := ∑ p : Matching w, gluedWords q R G ε a σ p

variable (G : PairingData ι H T) (ε : ℂ) {n N : ℕ} (v : Fin (n + 1)) (w : Fin N → Fin (n + 1)) (a : Fin N → ι)
  (τ : Perm (Fin N)) (P : Jets (Fin N) H)

variable (q R) in
/-- The sum over the matchings as a function of the letters `φ_(i 1), …, φ_(i k)` at the vertex `v`, of the permutation
`π` which maps each of them to the next one of its word, and of their derivatives. The letters `φ_(a 1), …, φ_(a N)` at
the other vertices, the permutation `τ` and the polynomial `P` in their derivatives are fixed. -/
def slotSum {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) : Jets (Fin k) H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  gluedSum q R G ε (Fin.append w fun _ => v) (Fin.append a i) (sideBySide τ π) ∘ₗ appendPolynomial P k

variable {G τ a}

omit [Ring R] [Algebra ℂ R] in
/-- The words of all letters are closed. -/
theorem closed_append {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (hτ : q.Closed a τ) (h : q.Closed i π) :
    q.Closed (Fin.append a i) (sideBySide τ π) := fun s => by
  induction s using Fin.addCases with
  | left s => rw [sideBySide_left, Fin.append_left, Fin.append_left]; exact hτ s
  | right s => rw [sideBySide_right, Fin.append_right, Fin.append_right]; exact h s

/-- Another numbering of the letters at the vertex `v` in the polynomial for all letters. -/
theorem rename_append {k k' : ℕ} (ρ : Fin k ≃ Fin k') (Q : Jets (Fin k) H) :
    MvPolynomial.rename (Prod.map (renumberSecond N ρ) id) (appendPolynomial P k Q) =
      appendPolynomial P k' (MvPolynomial.rename (Prod.map ρ id) Q) := by
  change MvPolynomial.rename _ (MvPolynomial.rename _ P * MvPolynomial.rename _ Q) =
    MvPolynomial.rename _ P * MvPolynomial.rename _ (MvPolynomial.rename _ Q)
  rw [map_mul]
  simp only [MvPolynomial.rename_rename]
  refine congrArg₂ (· * ·) (congrArg (fun f => MvPolynomial.rename f P) (funext fun x => Prod.ext ?_ rfl))
    (congrArg (fun f => MvPolynomial.rename f Q) (funext fun x => Prod.ext ?_ rfl))
  · exact renumberSecond_left ρ x.1
  · exact renumberSecond_right ρ x.1

omit [Ring R] [Algebra ℂ R] in
theorem mem_oddPlaces_filter {l m : ℕ} (b : Fin l → ι) (u : Fin l → Fin m) (v : Fin m) (s : Fin l) :
    s ∈ (oddPlaces G.odd b).filter (fun s => u s = v) ↔ G.odd (b s) = true ∧ u s = v := by
  rw [Finset.mem_filter, oddPlaces, Finset.mem_filter, and_iff_right (Finset.mem_univ s)]

variable {v w}

/-- The sign of Koszul for another order of the letters at the vertex `v`. -/
theorem sign_slot {k k' : ℕ} (i : Fin k → ι) (ρ : Fin k ≃ Fin k') :
    ∏ u, letterSign ((oddPlaces G.odd (Fin.append a i)).filter fun s => Fin.append w (fun _ => v) s = u)
      (renumberSecond N ρ) = letterSign (oddPlaces G.odd i) ρ := by
  rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ v), letterSign_renumberSecond]
  · refine congrArg (fun s => letterSign s ρ) (Finset.ext fun j => ?_)
    rw [Finset.mem_filter, mem_oddPlaces_filter, oddPlaces, Finset.mem_filter, Fin.append_right, Fin.append_right]
    simp
  · intro u _ hu
    rw [letterSign_renumberSecond, show (Finset.univ.filter fun j => Fin.natAdd N j ∈
      (oddPlaces G.odd (Fin.append a i)).filter fun s => Fin.append w (fun _ => v) s = u) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun j _ hj => ?_]
    · simp [letterSign]
    · have h := (Finset.mem_filter.mp hj).2
      rw [Fin.append_right] at h
      exact hu h.symm

/-- **The letters at the vertex `v` in another order.** -/
theorem slotSum_renumber (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hτ : q.Closed a τ)
    {k k' : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (ρ : Fin k ≃ Fin k') (Q : Jets (Fin k) H) :
    slotSum q R G ε v w a τ P (i ∘ ρ.symm) (ρ.permCongr π) (MvPolynomial.rename (Prod.map ρ id) Q) =
      letterSign (oddPlaces G.odd i) ρ • slotSum q R G ε v w a τ P i π Q := by
  obtain ⟨M, -, h2⟩ := exists_matchings (q := q) R (renumberSecond N ρ) (w := Fin.append w fun _ : Fin k => v)
    (w' := Fin.append w fun _ : Fin k' => v)
    (fun s => by
      induction s using Fin.addCases with
      | left s => rw [renumberSecond_left, Fin.append_left, Fin.append_left]
      | right s => rw [renumberSecond_right, Fin.append_right, Fin.append_right])
    ε hd hG hq (closed_append hτ h)
  rw [slotSum, slotSum, LinearMap.comp_apply, LinearMap.comp_apply, gluedSum, gluedSum, LinearMap.sum_apply,
    LinearMap.sum_apply, Finset.smul_sum, ← M.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sign_slot (v := v) (w := w) (a := a) i ρ, ← h2, append_renumberSecond, renumberSecond_sideBySide, rename_append]

/-- **A total derivative at a vertex which is not the last one** gives zero. -/
theorem slotSum_total (hv : ∀ s, w s ≠ v) (hn : v ≠ Fin.last n) {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k))
    (b : Fin H) (Q : Jets (Fin k) H) : slotSum q R G ε v w a τ P i π (total b * Q) = 0 := by
  have h1 : appendPolynomial P k (total b * Q) =
      atInput (Fin.append w fun _ : Fin k => v) v b * appendPolynomial P k Q := by
    have h2 : MvPolynomial.rename (Prod.map (Fin.natAdd N) id) (total b : Jets (Fin k) H) =
        atInput (Fin.append w fun _ : Fin k => v) v b := by
      simp [atInput, Fin.sum_univ_add, total, hv]
    change MvPolynomial.rename _ P * MvPolynomial.rename _ (total b * Q) = _ * (MvPolynomial.rename _ P * _)
    rw [map_mul, h2, mul_left_comm]
    rfl
  rw [slotSum, LinearMap.comp_apply, h1, gluedSum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h2 : wickJet p T (atInput (Fin.append w fun _ : Fin k => v) v b * appendPolynomial P k Q) = 0 := by
    change applyI _ T _ (arrange p _) = 0
    rw [map_mul, arrange_input, applyI_total, ite_eq_right hn, zero_mul]
  rw [gluedWords_apply, operatorJet_eq, LinearMap.smul_apply, LinearMap.smul_apply, h2, smul_zero, smul_zero, map_zero,
    zero_tmul]

end Slot

/-! ## The members of a tuple -/

section Tuple

variable {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (v : Fin (n + 1))

/-- The members of a tuple except the one at `v`. -/
abbrev otherWords (u : Fin n) : TraceWord q H := x (v.succAbove u)

/-- The place of a letter of one of the other members among all letters. -/
def otherPlace (s : Fin (JetWord.size (lists (otherWords x v)))) : Fin (JetWord.size (lists x)) :=
  let p := ofLex (index (lists (otherWords x v)) s)
  place (lists x) (v.succAbove p.1) p.2

theorem otherPlace_place (u : Fin n) (j : Fin (otherWords x v u).len) :
    otherPlace x v (place (lists (otherWords x v)) u j) = place (lists x) (v.succAbove u) j := by
  have h : index (lists (otherWords x v)) (place (lists (otherWords x v)) u j) = toLex ⟨u, j⟩ :=
    OrderIso.apply_symm_apply _ _
  rw [otherPlace, h]
  rfl

/-- **The letters of a tuple** are those of the other members and those of the member at `v`. -/
theorem places_bijective : Function.Bijective (Fin.append (otherPlace x v) (place (lists x) v)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨append_surjective fun s => ?_, ?_⟩
  · refine place_cases x (P := fun s => (∃ i, otherPlace x v i = s) ∨ ∃ j, place (lists x) v j = s) (fun u => ?_) s
    induction u using Fin.succAboveCases v with
    | x => exact fun j => .inr ⟨j, rfl⟩
    | p u => exact fun j => .inl ⟨_, otherPlace_place x v u j⟩
  · have h (m : ℕ) (y : Fin m → TraceWord q H) : JetWord.size (lists y) = ∑ u, (y u).len := by
      rw [JetWord.size, Fintype.card_lex, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun u _ => Fintype.card_fin _
    rw [Fintype.card_fin, Fintype.card_fin, h, h, Fin.sum_univ_succAbove _ v, add_comm]

/-- A statement about all letters follows from those for the letters of each member. -/
theorem places_cases {S : Fin (JetWord.size (lists (otherWords x v)) + (x v).len) → Prop}
    (h1 : ∀ u (j : Fin (otherWords x v u).len), S (Fin.castAdd _ (place (lists (otherWords x v)) u j)))
    (h2 : ∀ j, S (Fin.natAdd _ j)) (s) : S s := by
  induction s using Fin.addCases with
  | left s => exact place_cases (otherWords x v) (P := fun s => S (Fin.castAdd _ s)) h1 s
  | right s => exact h2 s

/-- The sign of Koszul is one if the order of the odd letters does not change. -/
theorem letterSign_eq_one {k k' : ℕ} (s : Finset (Fin k)) (ρ : Fin k ≃ Fin k')
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → ρ i < ρ j) : letterSign s ρ = 1 := by
  rw [letterSign]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with h1 h2
  · exact absurd h2.1 (h i h2.2.1 j h2.2.2 h1).not_gt
  · rfl
  · rfl

theorem rename_equiv {k k' : ℕ} (ρ : Fin k ≃ Fin k') (u : Fin k → MvPolynomial (Fin H) ℂ) :
    MvPolynomial.rename (Prod.map ρ id) (tensorJets u) = tensorJets (u ∘ ρ.symm) := by
  rw [tensorJets, map_prod, tensorJets]
  refine Fintype.prod_equiv ρ _ _ fun i => ?_
  rw [MvPolynomial.rename_rename, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- **The sum over the matchings for a tuple** as a function of its member at `v`. -/
theorem gluedSum_tuple {G : PairingData ι H T} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hq : Opposite q G) : gluedSum q R G ε (owner (lists x)) (labels (lists x)) (nextAll x)
      (tensorJets (jets (lists x))) = slotSum q R G ε v (v.succAbove ∘ owner (lists (otherWords x v)))
        (labels (lists (otherWords x v))) (nextAll (otherWords x v)) (tensorJets (jets (lists (otherWords x v))))
          (x v).label (x v).next (tensorJets (x v).jet) := by
  let E := Equiv.ofBijective _ (places_bijective x v)
  have hE1 (u : Fin n) (j : Fin (otherWords x v u).len) :
      E (Fin.castAdd _ (place (lists (otherWords x v)) u j)) = place (lists x) (v.succAbove u) j :=
    (Fin.append_left _ _ _).trans (otherPlace_place x v u j)
  have hE2 (j : Fin (x v).len) : E (Fin.natAdd _ j) = place (lists x) v j := Fin.append_right _ _ _
  let W := Fin.append (v.succAbove ∘ owner (lists (otherWords x v))) fun _ : Fin (x v).len => v
  let a := Fin.append (labels (lists (otherWords x v))) (x v).label
  let σ := sideBySide (nextAll (otherWords x v)) (x v).next
  have hw (s) : owner (lists x) (E s) = W s :=
    places_cases x v (S := fun s => owner (lists x) (E s) = W s)
      (fun u j => by rw [hE1, owner_place]; exact ((Fin.append_left _ _ _).trans (by
        rw [Function.comp_apply, owner_place])).symm)
      (fun j => by rw [hE2, owner_place]; exact (Fin.append_right _ (fun _ : Fin (x v).len => v) j).symm) s
  have ha : a ∘ E.symm = labels (lists x) := by
    refine funext fun s => ?_
    obtain ⟨s, rfl⟩ := E.surjective s
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact places_cases x v (S := fun s => a s = labels (lists x) (E s))
      (fun u j => by rw [hE1, labels_place]; exact (Fin.append_left _ _ _).trans (labels_place _ _ _))
      (fun j => by rw [hE2, labels_place]; exact Fin.append_right _ _ _) s
  have hu : Fin.append (jets (lists (otherWords x v))) (x v).jet ∘ E.symm = jets (lists x) := by
    refine funext fun s => ?_
    obtain ⟨s, rfl⟩ := E.surjective s
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact places_cases x v (S := fun s => Fin.append _ (x v).jet s = jets (lists x) (E s))
      (fun u j => by rw [hE1, jets_place]; exact (Fin.append_left _ _ _).trans (jets_place _ _ _))
      (fun j => by rw [hE2, jets_place]; exact Fin.append_right _ _ _) s
  have hσ : E.permCongr σ = nextAll x := by
    refine Equiv.ext fun s => ?_
    obtain ⟨s, rfl⟩ := E.surjective s
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact places_cases x v (S := fun s => E (σ s) = nextAll x (E s))
      (fun u j => by rw [sideBySide_left, nextAll_place, hE1, hE1, nextAll_place])
      (fun j => by rw [sideBySide_right, hE2, hE2, nextAll_place]) s
  -- the order of the letters at each vertex is the same
  have hs (s t) (h : W s = W t) (hst : s < t) : E s < E t := by
    revert h hst
    refine places_cases x v (S := fun s => W s = W t → s < t → E s < E t) (fun u j => ?_) (fun j => ?_) s
    · refine places_cases x v (S := fun t => W _ = W t → _ < t → E _ < E t) (fun u' j' h hst => ?_)
        (fun j' h hst => ?_) t
      · rw [← hw, ← hw, hE1, hE1, owner_place, owner_place] at h
        obtain rfl := v.succAbove_right_injective h
        rw [hE1, hE1]
        exact place_strict _ _ ((place_strict _ _).lt_iff_lt.mp (castAdd_lt_castAdd.mp hst))
      · rw [← hw, ← hw, hE1, hE2, owner_place, owner_place] at h
        exact absurd h (Fin.succAbove_ne v u)
    · refine places_cases x v (S := fun t => W _ = W t → _ < t → E _ < E t) (fun u' j' h hst => ?_)
        (fun j' h hst => ?_) t
      · exact absurd hst (castAdd_lt_natAdd _ _).not_gt
      · rw [hE2, hE2]
        exact place_strict _ _ (natAdd_lt_natAdd.mp hst)
  obtain ⟨M, -, h2⟩ := exists_matchings (q := q) R E (w := W) hw ε hd hG hq (a := a) (σ := σ)
    (closed_append (closed_nextAll (otherWords x v)) (x v).closed)
  rw [slotSum, LinearMap.comp_apply, JetWord.append_tensor, gluedSum, gluedSum, LinearMap.sum_apply,
    LinearMap.sum_apply, ← M.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h3 := h2 p (tensorJets (Fin.append (jets (lists (otherWords x v))) (x v).jet))
  rw [ha, hσ, rename_equiv, hu, Finset.prod_eq_one, one_smul] at h3
  · exact h3
  · intro u _
    refine letterSign_eq_one _ _ fun s hs' t ht' => hs s t ?_
    exact ((Finset.mem_filter.mp hs').2).trans (Finset.mem_filter.mp ht').2.symm

end Tuple

end HTProof.Uniform
end
