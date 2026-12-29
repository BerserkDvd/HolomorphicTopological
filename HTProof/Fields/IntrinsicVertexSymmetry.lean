module

public import HTProof.Fields.WordFamilySums
public import HTProof.Fields.IntrinsicVertexFlux
public import HTProof.Fields.IntrinsicReindexWick
public import HTProof.Fields.IntrinsicVertexMatching
public import HTProof.Fields.IntrinsicVertexValue
public import HTProof.Fields.DefectLambdaVertices
public import HTProof.Fields.DefectResidual

/-!
# The mixed part of the vector field does not depend on the order of the vertices

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part of the vector field on the
coupling of the defect is the sum over the tight graphs with bulk and defect vertices. Each of its
terms belongs to a tuple of terms of the bulk coupling and of the coupling on the defect, and is the
sum over the matchings of their letters. `etaTuple_perm`: this sum does not change when the tuple is
permuted. The orientation may be any `Counted` one. This is proved for families of words whose
coefficients need not be nilpotent (`Finite.etaTuple_perm`).

The proof has two steps.

* `wick_letters`, `wick_reads`: if the letters are listed in another order and their vertices stay
  the same, the edges are renumbered and some of them are reversed. The signs of the weights of the
  graphs and of the Wick factor compensate, up to the sign of the change of order within each word.
* `contribution_vertices`: if the vertices are renumbered and the letters stay in their order, the
  polynomial of the graph changes by a sign and by total derivatives (`symbol_vertices`). The signs
  cancel those of the permutation of the coefficients (`wick_permute`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open Graph Graph.Defect Koszul
open scoped Classical

variable {n m k h t r s : ℕ}

section Letters

open Operator JetWord TensorProduct MvPolynomial

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} {χ : Orientation}
  (hχ : Counted h t r s χ) (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (hc : 0 < r+s) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (ℏ b : R)
  (μ : Fin (n+1) → Lambda.Mom (h+r)) (a : Fin l → ι ⊕ κ) {w w' : Fin l → Fin (n+1)}
  {π : Equiv.Perm (Fin l)} (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hp₀ : 0 < h+t)

include hχ hG hA hp₀

/-- The contribution of a matching when the letters are read in another order. It is multiplied by
the signs of the permutations of the odd letters at each vertex. -/
theorem contribution_reindex (u : Reindex w w' π) (p : Matching w) (P : Jets (Fin l) (h+r)) :
    contribution D hd hu hc G A χ ℏ b μ (a ∘ π.symm) (u.move p) (rename (Prod.map π id) P) =
      withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π •
        contribution D hd hu hc G A χ ℏ b μ a p P := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected, u.move_unused]
  rw [contribution_eq, contribution_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [dite_eq_left (hm.mpr hp), dite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner, u.free_apply, u.owner]
    have hcard : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    have ht := edge_test hχ D hd hu hc (u.edges p) (Reindex.turned π p) hp.1 (allowed D w a p)
      (u.move_src p) (u.move_tgt p) (colors_reindex D a u p)
    have hx := exterior_move G.odd A D hc hd hu μ (a ∘ freeLabel p) (freeOwner p) hp.2 (graph p)
      (colors D w a p) hp.1 (allowed D w a p) (graph (u.move p)) _ (hm.mpr hp).1
      (allowed D w' (a ∘ π.symm) (u.move p)) (u.edges p) (Reindex.turned π p) _ _ ht (u.free p) _ _
      (hm.mpr hp).2 hb hr (arrange p P)
    rw [u.arrange_move, scalar, scalar, wick_transport G A D a u p hG hA hp₀,
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hcard],
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    have hs := letterSign_sq (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p)
    generalize letterSign (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p) = c
      at hx hs ⊢
    have hc (x y z v o : ℂ) : z * (x * y * (o * (c * v))) = x * y * c * (o * v * z) := by ring
    rw [hc, mul_smul, hx, smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination (withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p *
        χ D (graph p) (colors D w a p)) * hs
  · rw [dite_eq_right (mt hm.mp hp), dite_eq_right hp, smul_zero]

/-- The sum over the matchings when the letters are read in another order. It is multiplied by the
signs of the permutations of the odd letters at each vertex. -/
theorem wick_letters (u : Reindex w w' π) (P : Jets (Fin l) (h+r)) :
    wick D hd hu hc G A χ ℏ b μ (a ∘ π.symm) w' (rename (Prod.map π id) P) =
      withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π • wick D hd hu hc G A χ ℏ b μ a w P := by
  rw [wick, wick, LinearMap.sum_apply, LinearMap.sum_apply, ← Equiv.sum_comp u.equiv,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ =>
    contribution_reindex hχ D hd hu hc G A ℏ b μ a hG hA hp₀ u p P

/-- The sum over the matchings only depends on the words at the vertices, not on the order in which
all letters are listed. -/
theorem wick_reads (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (w : Fin l → Fin (n+1))
    (v : Fin l → MvPolynomial (Fin (h+r)) ℂ) (hr : ∀ i, Reads w a v i (z i)) :
    wick D hd hu hc G A χ ℏ b μ a w (tensorJets v) =
      wick D hd hu hc G A χ ℏ b μ (JetWord.labels z) (JetWord.owner z) (tensorJets (jets z)) := by
  have e : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  have hm := wick_letters hχ D hd hu hc G A ℏ b μ a hG hA hp₀ e (tensorJets v)
  rw [withinSign_stable _ (sort_stable w), one_smul, Equiv.symm_symm, rename_tensorJets] at hm
  exact hm.symm.trans (reads_unique _ _ _ z (Tuple.monotone_sort w)
    (fun i => reads_sort _ _ _ (hr i))
    (fun {_} w' a' v' _ => wick D hd hu hc G A χ ℏ b μ a' w' (tensorJets v')))

end Letters


section Relabel

open Operator JetWord TensorProduct MvPolynomial Marked

variable (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1))) (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hd' : E.Nonempty) (hu' : Eᶜ.Nonempty) (hc : 0 < r+s)
  (B : Graph (n+1) m) (F : Finset (Fin m)) (hg : B.Connected) (hg' : (B.permVertices π).Connected)
  (hf : F ⊆ B.edgeSet D) (hf' : F ⊆ (B.permVertices π).edgeSet E)

include he

/-- The polynomials of a graph and of the graph with permuted vertices agree modulo total
derivatives along the defect, up to the sign of the permutation of the positions. -/
theorem symbol_vertices (t : ℕ) (q : List (Fin m × Fin (h+r))) :
    substitute π (h+r) (symbol E (B.permVertices π) F hc hg' hd' hu' hf' t q) -
      fieldMove (width D h t r s) π • symbol D B F hc hg hd hu hf t q ∈
        Defect.Momentum.ideal (n+1) r (0 : Lambda.Mom h) := by
  refine Defect.Momentum.action_kernel (t := t) (s := s) 0 _ fun a => ?_
  have h1 := action_substitute a π [] (symbol E (B.permVertices π) F hc hg' hd' hu' hf' t q)
  rw [show variablesOf ([] : List (Fin (n+1) × Fin (h+r))) = 1 by simp [variablesOf], one_mul] at h1
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, ← h1, symbol, symbol,
    ← Graph.Defect.Intrinsic.local_polynomial, ← Graph.Defect.Intrinsic.local_polynomial,
    ← local_vertices D E π he B F q.get a hg hd hu hf hc]
  congr 1
  simp only [permForm_eq_partialJet]

variable (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- The insertion of the polynomial of a graph after a renumbering of the vertices changes by the
sign of the permutation of the positions, modulo total derivatives along the defect. -/
theorem reduce_vertices (t : ℕ) (U : EdgeJets m (Fin k) (h+r)) :
    reduce E (B.permVertices π) F hc hg' hd' hu' hf'
        (Defect.Momentum.source (π ∘ ρ) (μ ∘ π.symm)) t U -
      fieldMove (width D h t r s) π •
        reduce D B F hc hg hd hu hf (Defect.Momentum.source ρ μ) t U ∈
        Defect.Momentum.ideal k r (Defect.Momentum.tangent μ) := by
  induction U using wordJet_induction with
  | add U V h1 h2 =>
    rw [map_add, map_add, smul_add, add_sub_add_comm]
    exact Ideal.add_mem _ h1 h2
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet, ← List.prod_ofFn],
      reduce_word, reduce_word]
    have H := Ideal.mul_mem_left _ P (Defect.Momentum.source_mem ρ μ
      (symbol_vertices D E π he hd hu hd' hu' hc B F hg hg' hf hf' t (List.ofFn q)))
    simpa only [map_sub, map_smul, mul_sub, mul_smul_comm, Defect.Momentum.source_substitute]
      using H

/-- The interaction on the defect which a graph gives, as a function of the derivatives of all
letters, changes by the sign of the permutation of the positions if the vertices are renumbered. -/
theorem exterior_vertices {ι κ : Type} (odd : ι → Bool) (A : PairingData κ h t) (a : Fin k → ι ⊕ κ)
    (hk : 0 < k) (U : Jets (Letter m (Fin k)) (h+r)) :
    exterior odd A E hc hd' hu' 0 a (π ∘ ρ) hk (B.permVertices π) F hg' hf' U =
      fieldMove (width D h t r s) π • exterior odd A D hc hd hu 0 a ρ hk B F hg hf U := by
  have H := reduce_vertices D E π he hd hu hd' hu' hc B F hg hg' hf hf' ρ 0 t
    (differences m (Fin k) (h+r) U)
  rw [show (0 : Fin (n+1) → Lambda.Mom (h+r)) ∘ π.symm = 0 from rfl] at H
  have H' := pack_mem odd A a hk _ H
  rw [map_sub, map_smul] at H'
  apply sub_eq_zero.mp
  simp only [exterior, LinearMap.comp_apply, act, AlgHom.toLinearMap_apply, toClass,
    Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr H'

end Relabel


section Words

open Operator JetWord TensorProduct MvPolynomial

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} {χ : Orientation}
  (hχ : Counted h t r s χ) (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hd' : E.Nonempty)
  (hu' : Eᶜ.Nonempty) (hc : 0 < r+s) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (ℏ b : R)

include hχ he

/-- The contribution of a matching when the vertices are permuted and the letters stay in their
order. It is multiplied by the signs of the permutation of the words, with the numbers of their odd
letters, and of the positions of the vertices. -/
theorem contribution_vertices (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)} (p : Matching w)
    (U : Jets (Fin l) (h+r)) :
    contribution E hd' hu' hc G A χ ℏ b 0 a (relabel π w p) U =
      (fieldMove (count (oddPlaces (Sum.elim G.odd A.odd) a) w) π *
        fieldMove (width D h t r s) π) • contribution D hd hu hc G A χ ℏ b 0 a p U := by
  have hh : (graph (relabel π w p)).Connected ↔ (graph p).Connected := by
    rw [graph_relabel]
    refine ⟨fun h => ?_, fun h => h.permVertices π⟩
    have h' := h.permVertices π⁻¹
    erw [← permVertices_mul (graph p) π⁻¹ π, inv_mul_cancel, permVertices_one] at h'
    exact h'
  rw [contribution_eq, contribution_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hp' : (graph (relabel π w p)).Connected ∧ 0 < (unused (relabel π w p)).card :=
      ⟨hh.mpr hp.1, hp.2⟩
    have hz : colors E (π ∘ w) a (relabel π w p) = colors D w a p := by
      ext i
      erw [colors, colors, Finset.mem_filter, Finset.mem_filter]
      change (_ ∧ intrinsicEdge E (π ∘ w) a (label p i)) ↔ _
      simp only [intrinsicEdge, internal, Function.comp_apply, he]
      rfl
    have hpair : pair G A E (π ∘ w) a = pair G A D w a := by
      funext e
      have hi : internal (π ∘ w) E e ↔ internal w D e := by
        simp only [internal, Function.comp_apply, he]
      by_cases h : internal w D e
      · simp only [pair, h, hi.mpr h, ite_true]
      · simp only [pair, h, mt hi.mp h, ite_false]
    have hs : χ E ((graph p).permVertices π) (colors D w a p) = χ D (graph p) (colors D w a p) := by
      obtain ⟨f, hf⟩ := hχ
      have h1 : χ E ((graph p).permVertices π) (colors D w a p) = _ := hf E _ _ hd'
      have h2 : χ D (graph p) (colors D w a p) = _ := hf D _ _ hd
      rw [h1, h2, faceOrientation, faceOrientation, Volume.vertex_phase D E π he,
        show Eᶜ.card = Dᶜ.card from (Fin.equiv_iff_eq.mp ⟨(changeFree D E π he).symm⟩)]
    have hx (F : Finset (Fin p.val.card)) (hF : F ⊆ ((graph p).permVertices π).edgeSet E)
        (h1 : F = colors D w a p) : exterior G.odd A E hc hd' hu' 0 (a ∘ freeLabel p)
          (π ∘ freeOwner p) hp.2 ((graph p).permVertices π) F hp'.1 hF (arrange p U) =
        fieldMove (width D h t r s) π • exterior G.odd A D hc hd hu 0 (a ∘ freeLabel p)
          (freeOwner p) hp.2 (graph p) (colors D w a p) hp.1 (allowed D w a p) (arrange p U) := by
      subst h1
      exact exterior_vertices D E π he hd hu hd' hu' hc _ _ hp.1 hp'.1 _ hF _ _ _ _ hp.2 _
    rw [dite_eq_left hp', dite_eq_left hp, scalar, scalar, hpair, wickFactor_mixed]
    refine (congrArg₂ (fun (c : ℂ) y => c • (y ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)))
      (congrArg (· * _) ((congrArg (χ E ((graph p).permVertices π)) hz).trans hs))
      (hx _ _ hz)).trans ?_
    rw [← TensorProduct.smul_tmul', smul_smul, smul_smul]
    congr 1
    ring
  · have hp' : ¬ ((graph (relabel π w p)).Connected ∧ 0 < (unused (relabel π w p)).card) :=
      fun h => hp ⟨hh.mp h.1, h.2⟩
    rw [dite_eq_right hp', dite_eq_right hp, smul_zero]

/-- **The sum over the matchings does not change when the vertices are permuted** together with
their words and coefficients. A word and its coefficient have together the parity of the dimension
of the bulk or of the defect, and the coefficients commute up to the signs given by their
parities. -/
theorem wick_permute (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hp₀ : 0 < h+t)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (degree (Sum.elim G.odd A.odd) ∘ x) u (width D h t r s))
    (hr : SuperCommutes u c) :
    wick E hd' hu' hc G A χ ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ (x ∘ π.symm))
        (u ∘ π.symm) (c ∘ π.symm) Finset.univ) 0 (JetWord.labels (x ∘ π.symm))
          (JetWord.owner (x ∘ π.symm)) (tensorJets (jets (x ∘ π.symm))) =
      wick D hd hu hc G A χ ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) 0
        (JetWord.labels x) (JetWord.owner x) (tensorJets (jets x)) := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (JetWord.labels x) (jets x) i ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i), place_strict x _, ?_, labels_place x _, jets_place x _, ?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  rw [← wick_reads hχ E hd' hu' hc G A ℏ _ 0 _ hG hA hp₀ _ _ _ ha,
    Marked.parameters _ _ _ _ π hp hr, wick, wick, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Equiv.sum_comp (relabel π (JetWord.owner x)), Function.comp_assoc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [contribution_vertices hχ D E π he hd hu, count_owner, contribution_eq, contribution_eq]
  split
  · rw [mul_smul_comm, TensorProduct.tmul_smul, smul_comm]
  · rw [smul_zero]

end Words

end HTProof.Pairing.Defect.Intrinsic.Momentum

namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct
open HTProof.Pairing.Defect.Intrinsic.Momentum (Counted)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd A P r} (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ) {χ : Orientation} (hχ : Counted h t r s χ)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

include hχ hG hA hd

/-- **The term of a tuple does not depend on the order of the vertices**, for families of words. A
word of the bulk and its coefficient have together the parity of the dimension of the bulk, and a
word on the defect and its coefficient that of the dimension of the defect. The coefficients need
not be nilpotent. -/
theorem Finite.etaTuple_perm {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R}
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (ℏ : R)
    (e : Fin (n+1) → b.Index ⊕ y.Index) (π : Equiv.Perm (Fin (n+1))) :
    etaTuple (G := G) (A := A) ℏ b y χ hc (e ∘ π.symm) = etaTuple ℏ b y χ hc e := by
  have hm (i) : π i ∈ marked (e ∘ π.symm) ↔ i ∈ marked e := by simp [marked]
  have he : marked (e ∘ π.symm) = (marked e).map π.toEmbedding := by
    ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp [hm]
  have h3 : (marked (e ∘ π.symm)).Nonempty ∧ (marked (e ∘ π.symm))ᶜ.Nonempty ↔
      (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty := by
    simp only [← Finset.card_pos, Finset.card_compl, he, Finset.card_map]
  unfold etaTuple
  by_cases hv : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty
  · have hv' := h3.mpr hv
    have H := Momentum.wick_permute hχ _ _ π hm hv.1 hv.2 hv'.1 hv'.2 hc G A ℏ hG hA hd _ _ _
      (words_profile (fun i => (h1 i).1) (fun i => (h2 i).1) e)
      (P.tuple_super (fun i => (h1 i).2) (fun i => (h2 i).2) e)
    rw [dite_eq_left hv, dite_eq_left hv', ← Momentum.zero, ← Momentum.zero, ← Momentum.wick_word,
      ← Momentum.wick_word]
    exact congrArg _ H
  · rw [dite_eq_right hv, dite_eq_right (mt h3.mp hv)]

/-- **The term of a tuple does not depend on the order of the vertices.** -/
theorem etaTuple_perm (e : Fin (n+1) → B.Index ⊕ Y.Index) (π : Equiv.Perm (Fin (n+1))) :
    etaTuple B Y χ hc (e ∘ π.symm) = etaTuple B Y χ hc e :=
  Finite.etaTuple_perm hχ hG hA hd hc (Family.homogeneous_presentation B)
    (Family.homogeneous_presentation Y) P.hbar e π

end HTProof.Pairing.Defect.Intrinsic
end
