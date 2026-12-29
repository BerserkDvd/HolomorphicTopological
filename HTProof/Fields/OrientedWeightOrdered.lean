module

public import HTProof.Fields.OrientedWeightEta
public import HTProof.Fields.IntrinsicWeightOrdered
public import HTProof.Fields.DefectLambdaExchange
public import HTProof.Fields.DefectLambdaTargets

/-!
# The vector field on a defect without fields of its own in the form of `SPEC.md`

Layer F, for statement D8 of `SPEC.md`, section 7, for a defect without fields of its own, of any
dimension `p = h+t`. It can be a point. The dimension of the bulk is `d = h+r+t+s`.
`defectEta_eq_ordered`: the vector field on the coupling of the defect is `(-1)^p` times

  `∑_(b, a ≥ 1) 1/(a! b!) ∑_q ħ^(b₁(Γ)) χ'(Γ) σ(Γ) ⟨q⟩ I_Γ(∂; z) ▷ (g, …, g, δ, …, δ)_q`

(`orderedEta`), as in `IntrinsicWeightOrdered.lean`. All `x` edges of a graph are bulk edges, so
`σ(Γ) = (-1)^(p (1 + (d-1) x))` (`orderedTerm`). There are no terms with `b = 0`, because a graph
whose vertices are all on the defect is not tight.

`IntrinsicVertexSymmetry.lean`, which shows that the order of the vertices does not matter, assumes
`h+t > 0`. Here the same is shown for all dimensions (`tupleEta_perm`), from the behaviour of the
single matchings, `Momentum.term_move` and `Momentum.term_vertices`. The sign `mixedMaster` depends
only on the numbers of edges and vertices (`signs_empty`), so it can be kept as a weight
(`Momentum.weightedSum`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct Koszul JetWord
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n l h t r s : ℕ} (G : PairingData ι (h+r) (t+s))
  (hc : 0 < r+s) (ℏ b : R)

/-- At momentum zero the contribution of a matching is its term in the vector field. -/
theorem term_zero {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hn : 0 < n)
    (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    (atZero G.odd (n+1) h r).rTensor R (term G D hc 0 ℏ (collect (degree G.odd ∘ x) u c Finset.univ)
      (JetWord.labels x) p (tensorJets (jets x))) = etaTerm D hd hc G ℏ x u c p := by
  have h1 := Marked.output_eta G D hc x u c ℏ hd hn p
  have h0 : faceSign D h t r s ≠ 0 := pow_ne_zero _ (by norm_num)
  refine smul_right_injective _ h0 (Eq.trans ?_ h1)
  dsimp only
  rw [term_eq]
  by_cases hf : 0 < (unused p).card
  swap
  · rw [dite_eq_right hf, dite_eq_right fun hh => hf hh.2, map_zero, smul_zero]
  by_cases hg : (graph p).Connected
  · have hm := Finset.card_pos.mp (hn.trans_le (Nat.le_of_succ_le_succ (edge_bound _ hg)))
    rw [dite_eq_left hf, dite_eq_left ⟨hg, hf⟩, Marked.output,
      ite_eq_left ⟨hm, hg, Finset.card_pos.mp hf⟩, ← act_zero, map_smul, map_smul, map_smul,
      LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← pack_class]
    rfl
  · rw [dite_eq_left hf, dite_eq_right fun hh => hg hh.1, Marked.output,
      ite_eq_right fun hh => hg hh.2.1]
    simp

section Weighted

variable (f : ℕ → ℂ)

/-- The sum over the matchings at momentum zero, with a weight that depends on the number of
edges. -/
def weightedSum (D : Finset (Fin (n+1))) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (P : Jets (Fin l) (h+r)) : Target G.odd h r (0 : Fin (n+1) → Lambda.Mom (h+r)) R :=
  ∑ p : Matching w, f p.val.card • term G D hc 0 ℏ b a p P

variable (hG : G.fields.Compatible) (hn : 0 < n)

include hG hn

/-- The sum only depends on the words at the vertices, not on the order in which all letters are
listed. -/
theorem weightedSum_reads {D : Finset (Fin (n+1))} (hd : D.Nonempty)
    (x : Fin (n+1) → JetWord ι (h+r)) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (v : Fin l → MvPolynomial (Fin (h+r)) ℂ) (hr : ∀ i, Reads w a v i (x i)) :
    weightedSum G hc ℏ b f D w a (tensorJets v) = weightedSum G hc ℏ b f D (JetWord.owner x)
      (JetWord.labels x) (tensorJets (jets x)) := by
  have e : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  have H : weightedSum G hc ℏ b f D (w ∘ Tuple.sort w) (a ∘ (Tuple.sort w).symm.symm)
      (rename (Prod.map (Tuple.sort w).symm id) (tensorJets v)) =
        withinSign (oddPlaces G.odd a) w (Tuple.sort w).symm •
          weightedSum G hc ℏ b f D w a (tensorJets v) := by
    rw [weightedSum, weightedSum, ← Equiv.sum_comp e.equiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcard : (e.equiv p).val.card = p.val.card := by simp [Reindex.equiv, Reindex.move]
    rw [hcard, smul_comm]
    exact congrArg (f p.val.card • ·) (term_move G D hc 0 ℏ b a hG hd hn e p (tensorJets v))
  rw [withinSign_stable _ (sort_stable w), one_smul, Equiv.symm_symm, rename_tensorJets] at H
  exact H.symm.trans (reads_unique _ _ _ x (Tuple.monotone_sort w)
    (fun i => reads_sort _ _ _ (hr i))
    (fun {_} w' a' v' _ => weightedSum G hc ℏ b f D w' a' (tensorJets v')))

/-- **The sum does not change when the vertices are permuted** together with their words and
coefficients. -/
theorem weightedSum_permute (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
    (he : ∀ i, π i ∈ E ↔ i ∈ D) (hd : D.Nonempty) (x : Fin (n+1) → JetWord ι (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (degree G.odd ∘ x) u (width D h t r s)) (hr : SuperCommutes u c) :
    weightedSum G hc ℏ (collect (degree G.odd ∘ (x ∘ π.symm)) (u ∘ π.symm) (c ∘ π.symm) Finset.univ)
        f E (JetWord.owner (x ∘ π.symm)) (JetWord.labels (x ∘ π.symm))
          (tensorJets (jets (x ∘ π.symm))) =
      weightedSum G hc ℏ (collect (degree G.odd ∘ x) u c Finset.univ) f D (JetWord.owner x)
        (JetWord.labels x) (tensorJets (jets x)) := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (JetWord.labels x) (jets x) i ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i), place_strict x _, ?_, labels_place x _, jets_place x _, ?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  have hd' : E.Nonempty := hd.imp' π fun v hv => (he v).mpr hv
  rw [← weightedSum_reads G hc ℏ _ f hG hn hd' _ _ _ _ ha, Marked.parameters _ _ _ _ π hp hr,
    weightedSum, weightedSum, ← Equiv.sum_comp (relabel π (JetWord.owner x)), Function.comp_assoc]
  refine Finset.sum_congr rfl fun p _ => congrArg (f p.val.card • ·) ?_
  have H := term_vertices G D E π he hc 0 ℏ (collect (degree G.odd ∘ (x ∘ π.symm)) (u ∘ π.symm)
    (c ∘ π.symm) Finset.univ) hn hd (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)) p
  rw [count_owner] at H
  refine ((identify_zero G π _).symm.trans H).trans ?_
  rw [term_eq, term_eq]
  split
  · rw [mul_smul_comm, TensorProduct.tmul_smul, smul_comm]
  · rw [smul_zero]

end Weighted

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Oriented

open Operator JetWord Koszul Graph TensorProduct
open Graph.Defect.Intrinsic (mixedMaster oddVertices)
open Intrinsic (masterOrientation contraction wholeSign_graph)
open Momentum (weightedSum weightedSum_permute term_zero)
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

section Term

variable (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (ℏ : R)
  (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The contribution of a matching with all signs written out**, for graphs with the last vertex
on the defect. All edges are bulk edges. -/
def orderedTerm (p : Matching (JetWord.owner x)) : Local G.odd h r ⊗[ℂ] R :=
  let y := JetWord.labels x
  let Γ := graph p
  if hp : Γ.Connected ∧ 0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D Γ ∅ h t r s then
    (mixedMaster D (∅ : Finset (Fin p.val.card)) h t r s *
      (-1) ^ ((h+t) * (1 + (h+r+(t+s) - 1) * p.val.card)) *
        wickFactor (oddPlaces G.odd y) (G.fields.coeff y) p) •
      (Marked.pack G.odd h t r (y ∘ freeLabel p) hp.2.1
        (contraction D (freeOwner p) Γ t s
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree G.odd ∘ x) u c Finset.univ))
  else 0

variable {D}

/-- If the last vertex is on the defect, the contribution of a matching has the signs which are
written out in `orderedTerm`. -/
theorem weightTerm_last (hD : Fin.last n ∈ D) (hu : Dᶜ.Nonempty)
    (p : Matching (JetWord.owner x)) :
    weightTerm D G (masterOrientation h t r s) ℏ x u c p = orderedTerm D G ℏ x u c p := by
  unfold weightTerm orderedTerm
  dsimp only
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧
      Graph.Defect.Intrinsic.Laman D (graph p) ∅ h t r s
  · have hs := wholeSign_graph hD hu hp.1 hp.2.2
    rw [Finset.compl_empty, Finset.card_univ, Fintype.card_fin] at hs
    rw [dite_eq_left hp, dite_eq_left ⟨hp.1, hp.2.1, ⟨_, hD⟩, hu, hp.2.2⟩, hs]
    rfl
  · rw [dite_eq_right hp, dite_eq_right fun hh => hp ⟨hh.1, hh.2.1, hh.2.2.2.2⟩]

end Term

section Sum

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r} (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)

/-- **The vector field as in `SPEC.md`**, for a defect without fields of its own: the sum over the
numbers `b+1` of bulk and `a+1` of defect vertices, with the factor `1/((b+1)! (a+1)!)`. The bulk
terms `x` come first and then the terms `y` on the defect. The coefficients are nilpotent, so the
terms beyond the bound vanish. -/
def orderedEta : Local G.odd h r ⊗[ℂ] R :=
  ∑ b ∈ Finset.range P.bound, ∑ a ∈ Finset.range P.bound,
    ((Nat.factorial (b+1) : ℂ) * Nat.factorial (a+1))⁻¹ •
      ∑ x : Fin (b+1) → B.Index, ∑ y : Fin (a+1) → Y.Index,
        let e : Fin (b+1+(a+1)) → B.Index ⊕ Y.Index := Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y)
        ∑ p, orderedTerm (marked e) G P.hbar (words B Y e) (parities B Y e) (coefficients B Y e) p

variable (hG : G.fields.Compatible) (hc : 0 < r+s)

include hG

/-- **The term of a tuple does not depend on the order of the vertices.** -/
theorem tupleEta_perm (hn : 0 < n) (e : Fin (n+1) → B.Index ⊕ Y.Index)
    (π : Equiv.Perm (Fin (n+1))) : tupleEta B Y (masterOrientation h t r s) hc (e ∘ π.symm) =
      tupleEta B Y (masterOrientation h t r s) hc e := by
  have hm (i) : π i ∈ marked (e ∘ π.symm) ↔ i ∈ marked e := by simp [marked]
  have he : marked (e ∘ π.symm) = (marked e).map π.toEmbedding := by
    ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp [hm]
  have ho : oddVertices (marked (e ∘ π.symm)) h t r s = oddVertices (marked e) h t r s := by
    simp only [oddVertices, Finset.card_compl, he, Finset.card_map]
  let f (m : ℕ) : ℂ := if Even (h+r+(t+s)) then
    -(-1) ^ ((m+1).choose 2 + m * oddVertices (marked e) h t r s) else -1
  have h1 (e' : Fin (n+1) → B.Index ⊕ Y.Index) (hd : (marked e').Nonempty)
      (h2 : oddVertices (marked e') h t r s = oddVertices (marked e) h t r s) :
      tupleEta B Y (masterOrientation h t r s) hc e' = (Momentum.atZero G.odd (n+1) h r).rTensor R
        (weightedSum G hc P.hbar (collect (degree G.odd ∘ words B Y e') (parities B Y e')
          (coefficients B Y e') Finset.univ) f (marked e') (JetWord.owner (words B Y e'))
            (JetWord.labels (words B Y e')) (tensorJets (jets (words B Y e')))) := by
    rw [tupleEta, dite_eq_left hd, weightedSum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, term_zero G hc P.hbar hd hn, (signs_empty h t r s _ _).2, h2]
  by_cases hd : (marked e).Nonempty
  · have hd' : (marked (e ∘ π.symm)).Nonempty := by rw [he]; exact hd.map
    rw [h1 e hd rfl, h1 _ hd' ho]
    exact congrArg _ (weightedSum_permute G hc P.hbar f hG hn _ _ π hm hd (words B Y e)
      (parities B Y e) (coefficients B Y e) (tuple_profile B Y e) (super B Y e))
  · have hd' : ¬ (marked (e ∘ π.symm)).Nonempty := by rwa [he, Finset.map_nonempty]
    rw [tupleEta, tupleEta, dite_eq_right hd, dite_eq_right hd']

include hc

/-- **The order of the vertices.** The sum over all tuples with the factor `1/n!` is the sum over
the sorted ones with the factor `1/(a! b!)`. -/
theorem weightEta_eq_ordered : weightEta B Y (masterOrientation h t r s) = orderedEta B Y := by
  refine (sum_ordered (T := fun n e => ∑ p, weightTerm (marked e) G (masterOrientation h t r s)
    P.hbar (words B Y e) (parities B Y e) (coefficients B Y e) p) (fun n e π => ?_)
      (fun n e he => ?_) fun n e hn => ?_).trans ?_
  · cases n with
    | zero =>
      obtain rfl : π = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
      rfl
    | succ n =>
      simp only [← tupleEta_eq_weight B Y _ hc (Nat.succ_pos n)]
      exact tupleEta_perm B Y hG hc (Nat.succ_pos n) e π.symm
  · exact Finset.sum_eq_zero fun p _ => dite_eq_right fun hh => he ⟨hh.2.2.1, hh.2.2.2.1⟩
  · have hm (i) : coefficients B Y e i ∈ P.ideal := by
      change Sum.elim B.coeff Y.coeff (e i) ∈ P.ideal
      cases e i with
      | inl i => exact B.mem i
      | inr i => exact Y.mem i
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold weightTerm
    dsimp only
    split
    · rw [collect_cutoff _ _ _ P.nil hm hn, mul_zero, tmul_zero, smul_zero]
    · rfl
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => congrArg (_ • ·)
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun p _ => weightTerm_last _ _ _ _ _ ?_ ?_ p)
    · rw [marked_sorted]
      exact Finset.mem_map_of_mem (Fin.natAddEmb (b+1)) (Finset.mem_univ (Fin.last a))
    · exact ⟨Fin.castAdd (a+1) 0, by simp [marked]⟩

/-- **The vector field of statement D8 on the coupling of a defect without fields of its own, as in
`SPEC.md`.** The defect may be a point. -/
theorem defectEta_eq_ordered :
    (defectEta hc g δ).val = (-1 : ℂ) ^ (h+t) • orderedEta B Y := by
  rw [defectEta_eq_weight B Y hc hG, weightEta_eq_ordered B Y hG hc]

end Sum

end HTProof.Pairing.Defect.Oriented
end
