module

public import HTProof.Fields.DefectCharge
public import HTProof.Fields.DefectFeynmanSums
public import HTProof.Fields.FormAndFields
public import HTProof.Universal.SourceEdge

/-!
# The matching with one pair between the bulk and a defect

Layer F, for statement D21 of `SPEC.md`. Take two words, one at a vertex in the bulk and one at a
vertex on the defect, and suppose that only two of their letters are paired with each other. These
letters have no derivatives, and all other letters are at the vertex in the bulk. Then only one
matching contributes (`matchValue_zero`), with one edge between the bulk and the defect. Its Feynman
integral between the scales `ε` and `L` is the integral of the propagator of the normal directions
times the product of the other fields, with the sign `vertexSign` and the Wick factor of the pair
(`matchValue_onePair`). The integral over the position on the defect is computed in
`Universal/SourceEdge.lean` (`integral_edge`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Source

open MvPolynomial Graph Operator JetWord TensorProduct Koszul
open Graph.Defect.Intrinsic (Diagram Series)
open Graph.Defect.Intrinsic.Source (vertexSign)
open scoped Classical

variable {ι κ M σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R]

section Diagrams

variable {k : ℕ} {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) {v v' : Fin 2}
  (hv : v ∉ D) (hv' : v' ∈ D) (hc : 0 < r+s) {B : Graph 2 1} (hg : B.Connected) (h0 : B.src 0 = 0)
  (h1 : B.tgt 0 = 1) {E : Finset (Fin 1)} (he : E ⊆ B.edgeSet D) {ε : ℝ} (hε : 0 < ε) (L : ℝ)

include hv hv' hc h0 h1 hε in
/-- **The Feynman integral of the graph with one edge between the bulk and the defect**, if the test
form does not depend on the position of the defect vertex. -/
theorem feynman_edge (q : Fin 0 → Fin 1 × Fin (h+r)) {a : TestForm 1 (h+r) (t+s)}
    {b : TestForm 2 (h+r) (t+s)} (hb : IsTestData b) (hab : b = partialJet (fun _ => v) [] a) :
    Diagram.feynman ε L ⟨2, 0, 0, D, hd, hu, B, hg, E, he, b, hb, q⟩ =
      vertexSign h t r s v * ∫ x, Wick.trace (normalBackground h t ε L x * a x) := by
  have h2 : (0 : Fin 1) ∉ E := fun h => by
    obtain ⟨h3, h4⟩ := (B.mem_edgeSet D 0).mp (he h)
    rw [h0] at h3
    rw [h1] at h4
    have h5 : v = 0 ∨ v = 1 := by omega
    exact h5.elim (fun h => hv (h ▸ h3)) fun h => hv (h ▸ h4)
  have h3 : b = fun x => partialPull (fun _ => v) (a fun _ => x v) :=
    hab.trans (funext fun x => partialJet_nil _ _ _)
  have h4 := (Graph.Defect.Intrinsic.regulated_slab (u := q) hε hg he hb L).1
  subst h3
  exact Graph.Defect.Intrinsic.Source.integral_edge h0 h1 h2 q hε L hc hv hv' h4

include hv hv' hc h0 h1 hε in
/-- The sum of these integrals for a product of fields at the bulk vertex, with derivatives. -/
theorem eval_polynomial {odd : ι → Bool} (F : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
    (hk : 0 < k) (b : R) (Q : Jets (Fin k) (h+r)) : Series.eval (Diagram.feynman ε L)
      (polynomial F D hd hu a (fun _ => v) b B hg hk E he
        (rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin k), i.2)) Q)) =
      (vertexSign h t r s v • F.integrateWith (normalBackground h t ε L) a Q) ⊗ₜ[ℂ] b := by
  let f : Fin k × Fin (h+r) → (Fin 1 ⊕ Fin k) × Fin (h+r) := fun i => (Sum.inr i.1, i.2)
  have hf : Function.Injective f := Sum.inr_injective.prodMap Function.injective_id
  -- the word of the derivatives on the edge is empty
  have h2 (p : Fin k × Fin (h+r) →₀ ℕ) : shiftWord (p.mapDomain f) = [] := by
    have h3 : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 × Fin (h+r) =>
        p.mapDomain f (.inl i.1, i.2)) = 0 := Finsupp.ext fun i =>
      Finsupp.mapDomain_of_notMem_range p _ fun ⟨_, hj⟩ =>
        absurd (congrArg Prod.fst hj) Sum.inr_ne_inl
    rw [shiftWord, h3, map_zero, Multiset.toList_zero]
  have h3 (p : Fin k × Fin (h+r) →₀ ℕ) :
      freeWord (p.mapDomain f) = (Finsupp.toMultiset p).toList := by
    refine congrArg (fun p => (Finsupp.toMultiset p).toList) (Finsupp.ext fun i => ?_)
    exact Finsupp.mapDomain_apply_of_injective hf p i
  rw [polynomial, support_rename_of_injective hf,
    Finset.sum_image (Finsupp.mapDomain_injective hf).injOn, map_sum, TestField.integrateWith,
    Finset.smul_sum, sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_rename_mapDomain f hf, h2, h3, map_smul, smul_comm, ← smul_tmul', Finset.smul_sum,
    sum_tmul]
  refine congrArg _ ?_
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  have h4 : F.remainderForm a j (fun _ => v) (Finsupp.toMultiset p).toList = partialJet (fun _ => v)
      [] (F.remainderForm a j (fun _ => (0 : Fin 1)) (Finsupp.toMultiset p).toList) :=
    (partialJet_twice (fun _ => (0 : Fin 1)) (fun _ => v) _ _).symm
  have h5 := feynman_edge hd hu hv hv' hc hg h0 h1 he hε L ([] : List (Fin 1 × Fin (h+r))).get
    (F.remainder_test a j hk (fun _ => v) (Finsupp.toMultiset p).toList) h4
  have h6 (d : Diagram h t r s) (z : Response σ R) :
      Series.eval (Diagram.feynman ε L) (Finsupp.single d z) = Diagram.feynman ε L d • z := by
    simp [Series.eval]
  refine (h6 _ _).trans ((congrArg (· • _) h5).trans ?_)
  rw [mul_smul, smul_tmul', smul_tmul']

end Diagrams

/-- If the two paired letters have no derivatives, only those of the free letters remain. -/
theorem differences_free {H k l : ℕ} (e : Fin l ≃ Letter 1 (Fin k))
    {z : Fin l → MvPolynomial (Fin H) ℂ} (h1 : z (e.symm (.inl 0)) = 1)
    (h2 : z (e.symm (.inr (.inl 0))) = 1) :
    differences 1 (Fin k) H (rename (Prod.map e id) (tensorJets z)) =
      rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin k), i.2))
        (tensorJets fun i => z (e.symm (.inr (.inr i)))) := by
  simp only [tensorJets, map_prod]
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one,
    Fin.prod_univ_one, h1, h2]
  simp only [map_one, one_mul, rename_rename]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine DFunLike.congr_fun (f := (differences 1 (Fin k) H).comp (rename _)) ?_ (z _)
  exact MvPolynomial.algHom_ext fun c => by simp [differences]

section Matchings

variable {k l : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (ℏ b : R) (ε L : ℝ)
  {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)

/-- The value of a matching of the letters `y` with the derivatives `z` at two vertices. -/
def matchValue {w : Fin l → Fin 2} (y : Fin l → ι ⊕ κ) (z : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (p : Matching w) : Response σ R :=
  Series.eval (Diagram.feynman ε L) (if hp : (graph p).Connected ∧ 0 < (unused p).card then
    (1 * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) p) •
      polynomial F D hd hu (y ∘ freeLabel p) (freeOwner p) (ℏ ^ loops 2 p.val.card * b) (graph p)
        hp.1 hp.2 (colors D w y p) (allowed D w y p) (differences _ _ _ (arrange p (tensorJets z)))
    else 0)

theorem eval_term (x : Fin 2 → JetWord (ι ⊕ κ) (h+r)) (u : Fin 2 → ℕ) (c : Fin 2 → R)
    (p : Matching (JetWord.owner x)) : Series.eval (Diagram.feynman ε L)
      (term D hd hu G A F (fun _ _ _ => 1) ℏ x u c p) =
    matchValue G A F ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) ε L hd hu
      (JetWord.labels x) (JetWord.jets x) p := rfl

/-- The sum over the matchings for two words with coefficients of parity zero. -/
theorem sum_words {X : Fin 2 → JetWord (ι ⊕ κ) (h+r)} {x y : JetWord (ι ⊕ κ) (h+r)}
    (hX : X = ![x, y]) {u : Fin 2 → ℕ} (hu' : u = fun _ => 0) (c : Fin 2 → R) :
    ∑ p, Series.eval (Diagram.feynman ε L) (term D hd hu G A F (fun _ _ _ => 1) ℏ X u c p) =
      ∑ p : Matching (side x.len y.len), matchValue G A F ℏ (c 0 * c 1) ε L hd hu
        (Fin.append x.label y.label) (Fin.append x.jet y.jet) p := by
  subst hX hu'
  simp only [eval_term, collect_two]
  exact JetWord.two_words (fun {l} w y z => ∑ p : Matching w,
    matchValue G A F ℏ (c 0 * c 1) ε L hd hu y z p) x y

variable {G A F ℏ b ε L hd hu}
variable {w : Fin l → Fin 2} (hw : Monotone w) {i j : Fin l} (hi : w i = 0) (hj : w j = 1)
  {y : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ}

/-- If only the letters `i` and `j` are paired with each other, only the matching with this pair
contributes. -/
theorem matchValue_zero (hp : ∀ a b, a < b → pair G A D w y (toLex (a, b)) ≠ 0 → a = i ∧ b = j)
    (p : Matching w) (hn : p ≠ onePair hw hi hj) : matchValue G A F ℏ b ε L hd hu y z p = 0 := by
  unfold matchValue
  split
  · rename_i hq
    suffices h1 : ∏ e ∈ p.val, pair G A D w y e = 0 by
      rw [wickFactor, h1, mul_zero, mul_zero, zero_smul, map_zero]
    by_contra h1
    have h2 : ∀ e ∈ p.val, e = toLex (i, j) := fun e he => by
      have h3 := hp (ofLex e).1 (ofLex e).2 (p.prop.ordered e he)
        (Finset.prod_ne_zero_iff.mp h1 e he)
      exact ofLex.injective (Prod.ext h3.1 h3.2)
    obtain ⟨e, he, -⟩ := exists_paired p hq.1 (show (0 : Fin 2) ≠ 1 by decide)
    refine hn (Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨h2 e he ▸ he, h2⟩))
  · exact map_zero _

variable {v v' : Fin 2} (hv : v ∉ D) (hv' : v' ∈ D) (hc : 0 < r+s) (hε : 0 < ε)

include hv hv' hc hε in
/-- **The value of the matching with one pair.** -/
theorem matchValue_onePair (hz : z i = 1) (hz' : z j = 1) {g : Fin k → Fin l} (hg : StrictMono g)
    (hg' : ∀ a, (a ≠ i ∧ a ≠ j) ↔ ∃ c, g c = a) (hk : 0 < k) (hgv : ∀ c, w (g c) = v) :
    matchValue G A F ℏ b ε L hd hu y z (onePair hw hi hj) =
      ((wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) (onePair hw hi hj) *
        vertexSign h t r s v) • F.integrateWith (normalBackground h t ε L) (y ∘ g)
          (tensorJets (z ∘ g))) ⊗ₜ b := by
  let p := onePair hw hi hj
  have hf {M : Sort _} (f : ∀ {k : ℕ}, (Fin k → Fin l) → M) : f (freeLabel p) = f g :=
    freeLabel_unique p hg (fun a => (mem_unused_onePair hw hi hj a).trans (hg' a)) f
  have h0 : (graph p : Graph 2 1) = oneEdge := onePair_graph hw hi hj
  have h1 : (graph p : Graph 2 1).Connected := by rw [h0]; exact oneEdge.connected_two
  have h2 : 0 < (unused p).card := by
    rw [show (unused p).card = k from hf fun {k} _ => k]
    exact hk
  have h3 : freeOwner p = fun _ => v := funext (Eq.mpr (hf fun {k} f => ∀ c, w (f c) = v) hgv)
  have he := Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))
  have h4 : (places p).symm (.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = i :=
    congrArg (fun e : Edge l => (ofLex e).1) he
  have h5 : (places p).symm (.inr (.inl (⟨0, Nat.one_pos⟩ : Fin 1))) = j :=
    congrArg (fun e : Edge l => (ofLex e).2) he
  have h6 : differences 1 (Fin (unused p).card) (h+r) (arrange p (tensorJets z)) =
      rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin (unused p).card), i.2))
        (tensorJets (z ∘ freeLabel p)) :=
    differences_free (places p) ((congrArg z h4).trans hz) ((congrArg z h5).trans hz')
  have h7 := eval_polynomial hd hu hv hv' hc (B := (graph p : Graph 2 1)) h1
    (congrArg (fun B : Graph 2 1 => B.src 0) h0) (congrArg (fun B : Graph 2 1 => B.tgt 0) h0)
      (allowed D w y p) hε L F (y ∘ freeLabel p) h2 b (tensorJets (z ∘ freeLabel p))
  rw [← hf fun {k} f => F.integrateWith (normalBackground h t ε L) (y ∘ f) (tensorJets (z ∘ f)),
    mul_smul, ← smul_tmul', ← h7, ← h3, ← h6]
  refine (congrArg _ (dite_eq_left ⟨h1, h2⟩)).trans ((map_smul _ _ _).trans ?_)
  rw [one_mul, show loops 2 p.val.card = 0 from rfl, pow_zero, one_mul]
  rfl

end Matchings

end HTProof.Pairing.Defect.Intrinsic.Source
end
