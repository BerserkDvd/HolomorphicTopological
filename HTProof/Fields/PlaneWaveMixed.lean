module

public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Fields.IntrinsicLambdaMatching

/-!
# The mixed brackets with plane waves as background fields

Layer F, for the proof of D1 for theories with a defect. For the `λ`-brackets see `PlaneWaves.lean`.
Take a bulk theory `G` and a theory `A` on the defect, and add background letters to the bulk
theory. They are even and are not paired. If the background fields are plane waves, the sum over the
graphs with vertices in the bulk and on the defect becomes the mixed `λ`-bracket of the words
without their background letters, at the momenta of these letters (`waveValue_mixed`). If one of the
words has background letters only, the sum is zero (`mixed_background`).

The sums over matchings are compared term by term, as in `PlaneWaveBulk.lean`. A matching with a
nonzero product of pairings uses only letters of the two theories, so it is a matching of the words
without background letters. The graph, the colours of the edges and the sign are the same.

The free letters are the free letters of this matching and all background letters. The substitution
replaces the jets of the background letters by numbers. The operator of the graph acts through the
sum of the jets of the free letters at each vertex. After the substitution this is the sum over the
letters of the theories plus the momentum of the vertex, which is how the momenta enter the
`λ`-bracket (`act_waves`). The free letters then give a word on the defect. Its normal derivatives
belong to the labels, and a letter of the defect with a normal derivative gives zero (`lineJet`).
The value of this word is computed letter by letter (`linePack_waves`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator Lambda MvPolynomial TensorProduct Koszul Graph Wave Graph.Defect
open scoped Classical

section Operator

variable {ι ν S : Type} {n N k k' H h t r s : ℕ} {c : ν → ι ⊕ S} {x : Fin k → ν} {b : Fin k' → ι}

/-- The substitution in the jets of the free letters. The jets of the edges are kept. -/
def dropEdges (Y : Reading c x b) (m : S → Mom H) (N : ℕ) :
    EdgeJets N (Fin k) H →ₐ[ℂ] EdgeJets N (Fin k') H :=
  aeval fun p => Sum.elim (fun e => X (.inl e, p.2))
    (fun i => rename (fun j => (.inr j.1, j.2)) (dropJets Y m (X (i, p.2)))) p.1

theorem dropEdges_word (Y : Reading c x b) (m : S → Mom H) (q : List (Fin N × Fin H))
    (P : Jets (Fin k) H) :
    dropEdges Y m N (wordJet q.get P) = wordJet q.get (dropJets Y m P) := by
  have h1 : (dropEdges Y m N).comp (rename fun i : Fin k × Fin H => (Sum.inr i.1, i.2)) =
      (rename fun i : Fin k' × Fin H => (Sum.inr i.1, i.2)).comp (dropJets Y m) :=
    MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, rename_X, dropEdges, aeval_X, Sum.elim_inr]
  rw [wordJet, wordJet, map_mul, map_prod]
  refine congrArg₂ (· * ·) (DFunLike.congr_fun h1 P) (Finset.prod_congr rfl fun j _ => ?_)
  rw [dropEdges, aeval_X, Sum.elim_inl]

theorem dropEdges_differences (Y : Reading c x b) (m : S → Mom H) (U : Jets (Letter N (Fin k)) H) :
    dropEdges Y m N (differences N _ H U) =
      differences N _ H (aeval (under N fun z => dropJets Y m (X z)) U) := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (dropEdges Y m N).comp (differences N _ H))
    (g := (differences N _ H).comp (aeval (under N fun z => dropJets Y m (X z)))) ?_) U
  rintro ⟨i | i | i, a⟩ <;> simp only [AlgHom.comp_apply, aeval_X, differences, under, dropEdges,
    Sum.elim_inl, Sum.elim_inr, map_neg, aeval_rename]
  exact DFunLike.congr_fun (rename_eq_aeval _) _

/-- **The operator of a mixed graph.** At momentum zero it becomes, after the substitution of plane
waves for the free background letters, the operator at the momenta of these letters. -/
theorem act_waves (Y : Reading c x b) (m : S → Mom (h+r)) {D : Finset (Fin (n+1))}
    (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) {B : Graph (n+1) N} (hg : B.Connected)
    {E : Finset (Fin N)} (he : E ⊆ B.edgeSet D) (ρ : Fin k → Fin (n+1))
    (U : Jets (Letter N (Fin k)) (h+r)) :
    dropJets Y m (Momentum.act D B E hc hg hm hu he ρ 0 t U) =
      Momentum.act D B E hc hg hm hu he (ρ ∘ Y.place) (vertexMomentum c m ρ x) t
        (aeval (under N fun z => dropJets Y m (X z)) U) := by
  rw [Momentum.act, Momentum.act, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← dropEdges_differences]
  generalize differences N _ _ U = Q
  induction Q using wordJet_induction with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet, ← List.prod_ofFn],
      dropEdges_word, Momentum.reduce_word, Momentum.reduce_word, map_mul]
    refine congrArg _ (DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := (dropJets Y m).comp (aeval _)) (g := aeval _) fun i => ?_) _)
    rw [AlgHom.comp_apply, aeval_X, aeval_X, Defect.Momentum.source, Defect.Momentum.source,
      Pi.zero_apply, Pi.zero_apply, map_zero, add_zero, dropJets_jetAt Y m fun _ => rfl]
    rfl

end Operator

section Line

variable {ι κ S : Type} {h t r s k k' : ℕ}

/-- The jet `∂^p` of a letter on the defect. It is zero for a letter of the defect with a normal
derivative. -/
def lineJet (odd : ι → Bool) (A : PairingData κ h t) (i : ι ⊕ κ) (p : Fin (h+r) → ℕ) :
    Alg (theory odd A r).odd h :=
  if asJet (project (i, p ∘ Fin.natAdd h)) = (i, p ∘ Fin.natAdd h) then
    jet (theory odd A r).odd (project (i, p ∘ Fin.natAdd h)) (p ∘ Fin.castAdd r) else 0

theorem lineJet_bulk (odd : ι → Bool) (A : PairingData κ h t) (i : ι) (p : Fin (h+r) → ℕ) :
    lineJet odd A (.inl i) p = jet (theory odd A r).odd (.inl (i, p ∘ Fin.natAdd h))
      (p ∘ Fin.castAdd r) := ite_eq_left rfl

/-- The operator on the defect given by a polynomial in the jets of a word, without its constant
term. For a word with letters this is `Momentum.packOp` (`linePack_eq`). -/
def linePack (odd : ι → Bool) (A : PairingData κ h t) (b : Fin k → ι ⊕ κ) :
    Momenta k h r →ₗ[ℂ] Op (theory odd A r).odd h :=
  (basisMonomials _ ℂ).constr ℂ fun d => (vertexFactor h)⁻¹ •
    remove _ h (orderedProduct fun i => lineJet odd A (b i) fun e => d (i, e))

theorem linePack_monomial (odd : ι → Bool) (A : PairingData κ h t) (b : Fin k → ι ⊕ κ)
    (d : Fin k × Fin (h+r) →₀ ℕ) (z : ℂ) :
    linePack odd A b (monomial d z) = z • (vertexFactor h)⁻¹ •
      remove _ h (orderedProduct fun i => lineJet odd A (b i) fun e => d (i, e)) := by
  rw [show monomial d z = z • monomial d (1 : ℂ) by rw [← map_smul, smul_eq_mul, mul_one], map_smul]
  exact congrArg (z • ·) (Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d)

theorem linePack_eq (odd : ι → Bool) (A : PairingData κ h t) (b : Fin k → ι ⊕ κ) (hk : 0 < k) :
    Momentum.packOp odd A b hk r = linePack odd A b := (basisMonomials _ ℂ).ext fun d => by
  rw [coe_basisMonomials, linePack_monomial, one_smul, Momentum.pack_one, Momentum.normalPart]
  split
  · rename_i hd
    rw [LinearMap.smul_apply, LinearMap.comp_apply, Letters.realize_monomial, one_smul]
    exact congrArg (fun u => _ • remove _ h u) (congrArg orderedProduct (funext fun i =>
      (show lineJet odd A (b i) (fun e => d (i, e)) = _ from ite_eq_left (hd i)).symm))
  · rename_i hd
    obtain ⟨i, hi⟩ := not_forall.mp hd
    rw [LinearMap.zero_apply, show orderedProduct _ = _ from map_ordered_zero (AlgHom.id ℂ _) _ i
      (show lineJet odd A (b i) (fun e => d (i, e)) = 0 from ite_eq_right hi), map_zero, smul_zero]

/-- The empty word gives a constant, which does not contribute. -/
theorem linePack_empty (odd : ι → Bool) (A : PairingData κ h t) (b : Fin k → ι ⊕ κ) (hk : k = 0) :
    linePack (r := r) odd A b = 0 := (basisMonomials _ ℂ).ext fun d => by
  subst hk
  rw [coe_basisMonomials, linePack_monomial, one_smul, orderedProduct,
    ← map_one (algebraMap ℂ _), remove_scalar, smul_zero, LinearMap.zero_apply]

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (a : S → ℂ) (m : S → Mom (h+r))

/-- The value of a jet on the defect: a jet of a letter of the theories, or a number. -/
def lineValue (i : (ι ⊕ S) ⊕ κ) (p : Fin (h+r) → ℕ) : Alg (theory G.odd A r).odd h :=
  Sum.elim (fun j => lineJet G.odd A j p) (fun s => algebraMap ℂ _ (a s * ∏ e, m s e ^ p e))
    (mixLabel i)

theorem evaluate_lineJet (i : (ι ⊕ S) ⊕ κ) (p : Fin (h+r) → ℕ) :
    evaluate (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)
        (lineJet (withBackground G S).odd A i p) = AddMonoidAlgebra.single
      (letterMomentum mixLabel m i ∘ Fin.castAdd r) (lineValue G A a m i p) := by
  rcases i with (i | s) | i
  · rw [lineJet_bulk, evaluate_jet]
    exact congrArg (AddMonoidAlgebra.single 0) (lineJet_bulk _ _ _ _).symm
  · rw [lineJet_bulk, evaluate_jet]
    refine congrArg (AddMonoidAlgebra.single _) (congrArg _ ?_)
    change a s * (∏ j, m s (Fin.natAdd h j) ^ p (Fin.natAdd h j)) *
      ∏ j, m s (Fin.castAdd r j) ^ p (Fin.castAdd r j) = _
    rw [Fin.prod_univ_add, mul_assoc, mul_comm (∏ j, m s (Fin.natAdd h j) ^ _)]
  · change _ = AddMonoidAlgebra.single 0 (lineJet G.odd A (.inr i) p)
    by_cases hp : (0 : Fin r → ℕ) = p ∘ Fin.natAdd h
    · have h1 {ι : Type} (o : ι → Bool) : lineJet o A (.inr i) p =
        jet (theory o A r).odd (.inr i) (p ∘ Fin.castAdd r) := ite_eq_left (congrArg (Prod.mk _) hp)
      rw [h1, h1, evaluate_jet]
      rfl
    · have h1 {ι : Type} (o : ι → Bool) : lineJet o A (.inr i) p = 0 :=
        ite_eq_right fun hq => hp (congrArg Prod.snd hq)
      rw [h1, h1, map_zero, AddMonoidAlgebra.single_zero]

/-- **The substitution of plane waves in a word on the defect.** The jets of the background letters
are replaced by numbers, and the word is multiplied by a plane wave along the defect. -/
theorem linePack_waves {x : Fin k → (ι ⊕ S) ⊕ κ} {b : Fin k' → ι ⊕ κ} (Y : Reading mixLabel x b)
    {ν : Mom h} (hν : ∑ i, letterMomentum mixLabel m (x i) ∘ Fin.castAdd r = ν)
    (P : Momenta k h r) :
    waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)
        ((totalsOp _ h).mkQ (linePack (withBackground G S).odd A x P)) =
      (∏ i, letterAmplitude mixLabel a (x i)) •
        ofClass ν ((opTotals _ ν).mkQ (linePack G.odd A b (dropJets Y m P))) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, smul_add, hP, hQ]
  | monomial d z =>
    have hp : orderedProduct (fun i => lineValue G A a m (x i) fun e => d (i, e)) =
        (∏ i, letterAmplitude mixLabel a (x i) * scalarPart Y m d i) •
          orderedProduct fun j => lineJet G.odd A (b j) fun e => d (Y.place j, e) := by
      refine (orderedProduct_scalars Y.place _ _ (fun i hi => ?_) fun j => ?_).trans
        (congrArg _ (congrArg orderedProduct (funext fun j => ?_)))
      · obtain ⟨s, hs⟩ := Y.new i hi
        simp only [lineValue, hs, letterAmplitude, letterMomentum, scalarPart, ite_false,
          Sum.elim_inr, show ¬ ∃ j, Y.place j = i from fun h => hi _ h.choose_spec]
      · rw [letterAmplitude, Y.old, Sum.elim_inl, one_mul]
        exact ite_eq_left ⟨j, rfl⟩
      · rw [Function.comp_apply, lineValue, Y.old, Sum.elim_inl]
    rw [linePack_monomial, dropJets_monomial, linePack_monomial]
    simp only [map_smul, waveValue_mk, map_orderedProduct, evaluate_lineJet]
    rw [orderedProduct_single, hν, hp, ofClass_mk, ← AddMonoidAlgebra.smul_single, map_smul,
      Finset.prod_mul_distrib]
    simp only [smul_smul]
    exact congrArg₂ (· • ·) (by ring) rfl

end Line

section Pairs

variable {ι κ S : Type} {n l l' h t r s : ℕ} {w : Fin l → Fin (n+1)} {x : Fin l → (ι ⊕ S) ⊕ κ}
  {b : Fin l' → ι ⊕ κ} (Y : Reading mixLabel x b) (G : PairingData ι (h+r) (t+s))
  (A : PairingData κ h t) (D : Finset (Fin (n+1)))

theorem mixLabel_old {i : (ι ⊕ S) ⊕ κ} {j : ι ⊕ κ} (hi : mixLabel i = .inl j) :
    i = Sum.map .inl id j := by
  rcases i with (i | i) | i <;> cases hi <;> rfl

theorem mixLabel_new {i : (ι ⊕ S) ⊕ κ} {s : S} (hi : mixLabel i = .inr s) : i = .inl (.inr s) := by
  rcases i with (i | i) | i <;> cases hi
  rfl

/-- The odd letters are letters of the two theories. -/
theorem mix_oddPlaces : oddPlaces (Sum.elim (withBackground G S).odd A.odd) x =
    (oddPlaces (Sum.elim G.odd A.odd) b).map Y.place.toEmbedding := by
  ext i
  simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    RelEmbedding.coe_toEmbedding]
  by_cases hi : ∃ j, Y.place j = i
  · obtain ⟨j, rfl⟩ := hi
    simp only [Y.place.injective.eq_iff, exists_eq_right, mixLabel_old (Y.old j)]
    rcases b j with i | i <;> rfl
  · obtain ⟨s, hs⟩ := Y.new i fun j hj => hi ⟨j, hj⟩
    rw [mixLabel_new hs]
    exact iff_of_false Bool.false_ne_true fun ⟨j, _, hj⟩ => hi ⟨j, hj⟩

theorem mix_pair (f : Edge l') : pair (withBackground G S) A D w x (embedEdge Y.place f) =
    pair G A D (w ∘ Y.place) b f := by
  have h1 : (ofLex (embedEdge Y.place f)).1 = Y.place (ofLex f).1 := rfl
  have h2 : (ofLex (embedEdge Y.place f)).2 = Y.place (ofLex f).2 := rfl
  have h3 : internal w D (embedEdge Y.place f) ↔ internal (w ∘ Y.place) D f := Iff.rfl
  rw [pair, pair, h1, h2, mixLabel_old (Y.old _), mixLabel_old (Y.old _)]
  simp only [h3, Y.place.injective.eq_iff]
  rcases b (ofLex f).1 with i | i <;> rcases b (ofLex f).2 with j | j <;> rfl

theorem mix_colors (q : Matching (w ∘ Y.place)) (i : Fin q.val.card) :
    Fin.cast (Subword.extend_card Y.place q) i ∈ colors D w x (Subword.extend Y.place q) ↔
      i ∈ colors D (w ∘ Y.place) b q := by
  have h (j : Fin l') : (x (Y.place j)).isRight ↔ (b j).isRight := by
    rw [mixLabel_old (Y.old j)]
    rcases b j with i | i <;> rfl
  simp only [colors, Finset.mem_filter, Finset.mem_univ, true_and, Subword.extend_label]
  exact and_congr Iff.rfl (and_congr (h _) (h _))

/-- Background letters are not paired. -/
theorem mix_unpaired (p : Matching w) {f : Edge l} (hf : f ∈ p.val) {i : Fin l} (hi : i ∈ ends f)
    (hs : ∃ s, mixLabel (x i) = .inr s) (o : Finset (Fin l)) :
    wickFactor o (pair (withBackground G S) A D w x) p = 0 := by
  obtain ⟨s, hs⟩ := hs
  rw [ends, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [wickFactor, Finset.prod_eq_zero hf, mul_zero]
  unfold pair
  split
  · rfl
  rcases hi with rfl | rfl <;> rw [mixLabel_new hs]
  · rcases x (ofLex f).2 with (j | j) | j <;> rfl
  · rcases x (ofLex f).1 with (j | j) | j <;> rfl

end Pairs

section Value

variable {ι κ S R : Type} [Ring R] [Algebra ℂ R] {n h t r s l l' : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (a : S → ℂ) (m : S → Mom (h+r))
  (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (ω : Orientation)
  (ℏ c₀ : R) (μ : Fin (n+1) → Mom (h+r))

/-- The value of a coloured graph at the momenta `μ`, times the plane wave with the total momentum
along the defect. Here `U` is a polynomial in the jets of the letters, sorted into the ends of the
edges and the free letters. -/
def mixedValue {k : ℕ} (ρ : Fin k → Fin (n+1)) (b : Fin k → ι ⊕ κ) (N : ℕ) (B : Graph (n+1) N)
    (E : Finset (Fin N)) (U : Jets (Letter N (Fin k)) (h+r)) :
    WaveIn (theory G.odd A r).odd h ⊗[ℂ] R :=
  if hB : B.Connected ∧ E ⊆ B.edgeSet D then
    ω D B E • (ofClass (Defect.Momentum.tangent μ) ((opTotals _ _).mkQ (linePack G.odd A b
      (Momentum.act D B E hc hB.1 hm hu hB.2 ρ μ t U))) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) N * c₀))
  else 0

/-- The value of a graph does not change if the numbers of edges are equal only up to a proof. -/
theorem mixedValue_cast {N N' k : ℕ} (hN : N = N') (ρ : Fin k → Fin (n+1)) (b : Fin k → ι ⊕ κ)
    {B : Graph (n+1) N} {B' : Graph (n+1) N'} {E : Finset (Fin N)} {E' : Finset (Fin N')}
    (hs : ∀ i, B'.src (Fin.cast hN i) = B.src i) (ht : ∀ i, B'.tgt (Fin.cast hN i) = B.tgt i)
    (hE : ∀ i, Fin.cast hN i ∈ E' ↔ i ∈ E) (U : Jets (Letter N (Fin k)) (h+r)) :
    mixedValue G A D hm hu hc ω ℏ c₀ μ ρ b N' B' E' (rename (Prod.map (along hN
      (Equiv.refl _)) id) U) = mixedValue G A D hm hu hc ω ℏ c₀ μ ρ b N B E U := by
  subst hN
  obtain rfl : B' = B := by
    cases B
    cases B'
    congr
    exacts [funext hs, funext ht]
  obtain rfl : E' = E := Finset.ext hE
  refine congrArg _ ((congrArg (rename · U) (funext fun i => ?_)).trans (rename_id_apply U))
  rcases i with ⟨i | i | i, a⟩ <;> rfl

/-- The summand of a matching in the mixed `λ`-bracket, by the value of its graph. -/
theorem contribution_value {w : Fin l → Fin (n+1)} (b : Fin l → ι ⊕ κ) (q : Matching w)
    (P : Jets (Fin l) (h+r)) : (ofClass (Defect.Momentum.tangent μ)).rTensor R
      (Momentum.contribution D hm hu hc G A ω ℏ c₀ μ b q P) =
        wickFactor (oddPlaces (Sum.elim G.odd A.odd) b) (pair G A D w b) q •
          mixedValue G A D hm hu hc ω ℏ c₀ μ (freeOwner q) (b ∘ freeLabel q) _ (graph q)
            (colors D w b q) (arrange q P) := by
  rw [Momentum.contribution_eq, mixedValue]
  by_cases hg : (graph q).Connected
  · rw [dite_eq_left (show _ ∧ _ from ⟨hg, allowed D w b q⟩)]
    by_cases hk : 0 < (unused q).card
    · rw [dite_eq_left ⟨hg, hk⟩, map_smul, LinearMap.rTensor_tmul, Momentum.scalar, mul_comm,
        mul_smul, ← linePack_eq _ _ _ hk]
      rfl
    · rw [dite_eq_right fun hp => hk hp.2, linePack_empty _ _ _ (by omega), LinearMap.zero_apply]
      simp only [map_zero, zero_tmul, smul_zero]
  · rw [dite_eq_right fun hp => hg hp.1, dite_eq_right fun hp => hg hp.1, map_zero, smul_zero]

variable {w : Fin l → Fin (n+1)} {x : Fin l → (ι ⊕ S) ⊕ κ} {b : Fin l' → ι ⊕ κ}

theorem contribution_unpaired (p : Matching w) {f : Edge l} (hf : f ∈ p.val) {i : Fin l}
    (hi : i ∈ ends f) (hs : ∃ s, mixLabel (x i) = .inr s) (P : Jets (Fin l) (h+r)) :
    Momentum.contribution D hm hu hc (withBackground G S) A ω ℏ c₀ μ x p P = 0 := by
  rw [Momentum.contribution_eq]
  split
  · rw [Momentum.scalar, mix_unpaired G A D p hf hi hs, mul_zero, zero_smul]
  · rfl

/-- **The summand of a matching with plane waves** is the summand of the `λ`-bracket for the words
without background letters. -/
theorem contribution_waves (Y : Reading mixLabel x b) (q : Matching (w ∘ Y.place))
    (P : Jets (Fin l) (h+r)) :
    (waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)).rTensor R
        ((Momentum.atZero _ A (n+1) r).rTensor R (Momentum.contribution D hm hu hc
          (withBackground G S) A ω ℏ c₀ 0 x (Subword.extend Y.place q) P)) =
      (∏ i, letterAmplitude mixLabel a (x i)) •
        (ofClass (Defect.Momentum.tangent (vertexMomentum mixLabel m w x))).rTensor R
          (Momentum.contribution D hm hu hc G A ω ℏ c₀ (vertexMomentum mixLabel m w x) b q
            (dropJets Y m P)) := by
  let p := Subword.extend Y.place q
  have h1 : freeOwner p ∘ (Y.free q).place = freeOwner q :=
    funext fun i => congrArg w (Subword.free_apply Y.place q i)
  have h2 : vertexMomentum mixLabel m (freeOwner p) (x ∘ freeLabel p) =
      vertexMomentum mixLabel m w x := funext fun v => funext fun e =>
    Subword.sum_free Y.place q (fun j => if w j = v then letterMomentum mixLabel m (x j) e else 0)
      fun j => by rw [Y.momentum_old, Pi.zero_apply, ite_self]
  have h3 : ∑ i, letterMomentum mixLabel m ((x ∘ freeLabel p) i) ∘ Fin.castAdd r =
      Defect.Momentum.tangent (vertexMomentum mixLabel m w x) := by
    rw [← h2]
    funext e
    simp only [Defect.Momentum.tangent, vertexMomentum, Finset.sum_apply, Function.comp_apply]
    rw [Finset.sum_comm]
    simp
  have h4 : ∏ i, letterAmplitude mixLabel a ((x ∘ freeLabel p) i) =
    ∏ i, letterAmplitude mixLabel a (x i) := Subword.prod_free Y.place q
      (fun j => letterAmplitude mixLabel a (x j)) (Y.amplitude_old a)
  have h5 := mixedValue_cast G A D hm hu hc ω ℏ c₀ (vertexMomentum mixLabel m w x)
    (Subword.extend_card Y.place q) (freeOwner q) (b ∘ freeLabel q) (B := graph q) (B' := graph p)
    (fun i => congrArg (fun f : Edge l => w (ofLex f).1) (Subword.extend_label Y.place q i))
    (fun i => congrArg (fun f : Edge l => w (ofLex f).2) (Subword.extend_label Y.place q i))
    (mix_colors Y D q) (arrange q (dropJets Y m P))
  have h6 := DFunLike.congr_fun (dropJets_arrange Y m q) P
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply] at h6
  rw [contribution_value, ← h5, ← h6, Momentum.contribution_eq, mixedValue]
  by_cases hg : (graph p).Connected
  · rw [dite_eq_left (show _ ∧ _ from ⟨hg, allowed D w x _⟩)]
    by_cases hk : 0 < (unused p).card
    · have h7 := linePack_waves G A a m (Y.free q) h3 (Momentum.act D (graph p) _ hc hg hm hu
        (allowed D w x p) (freeOwner p) 0 t (arrange p P))
      rw [act_waves, h1, h2, h4] at h7
      rw [dite_eq_left ⟨hg, hk⟩, map_smul, map_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        Momentum.scalar, Subword.extend_factor Y.place q (mix_oddPlaces Y G A) (mix_pair Y G A D)]
      refine (congrArg (fun u => _ • (u ⊗ₜ[ℂ] _)) ((congrArg _ (congrArg (totalsOp _ h).mkQ
        (LinearMap.congr_fun (linePack_eq _ A _ hk) _))).trans h7)).trans ?_
      rw [← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
      exact congrArg₂ (· • ·) (by ring) rfl
    · have hq : (unused q).card ≤ (unused p).card := by
        simpa using Fintype.card_le_of_embedding (Subword.free Y.place q).toEmbedding
      rw [dite_eq_right fun hp => hk hp.2, linePack_empty _ _ _ (by omega), LinearMap.zero_apply]
      simp only [map_zero, zero_tmul, smul_zero]
  · rw [dite_eq_right fun hp => hg hp.1, dite_eq_right fun hp => hg hp.1, map_zero, map_zero,
      smul_zero, smul_zero]

end Value

section Main

variable {ι κ S R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (a : S → ℂ) (m : S → Mom (h+r))
  (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (ω : Orientation)
  (ℏ : R) (x : Fin (n+1) → JetWord ((ι ⊕ S) ⊕ κ) (h+r)) (y : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The sum over the mixed graphs with plane waves is the mixed `λ`-bracket of the words.** -/
theorem waveValue_mixed (hr : ∀ i, Nonempty (WordReading mixLabel (x i) (y i))) :
    (waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)).rTensor R
        (∑ p, etaTerm D hm hu hc (withBackground G S) A ω ℏ x u c p) =
      (∏ i, wordWeight mixLabel a m (x i)) • mixedWave G A D hm hu hc ω ℏ y u c
        (fun i => wordMomentum mixLabel m (x i)) := by
  obtain ⟨Y, hw, hj⟩ := reading_join fun i => (hr i).some
  have hd : JetWord.degree (Sum.elim (withBackground G S).odd A.odd) ∘ x =
      JetWord.degree (Sum.elim G.odd A.odd) ∘ y := funext fun i =>
    (congrArg Finset.card (mix_oddPlaces (hr i).some.reading G A)).trans (Finset.card_map _)
  have ht := dropJets_tensor Y m a (JetWord.jets x)
  rw [hj, prod_places x fun i p => Sum.elim (fun _ => 1)
    (fun s => a s * MvPolynomial.eval (m s) p) (mixLabel i)] at ht
  rw [← vertexMomentum_owner, mixedWave, ← Momentum.zero, ← Momentum.wick_word,
    ← Momentum.wick_word, ← hw, hd, Momentum.wick, Momentum.wick, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine (Fintype.sum_of_injective (Subword.extend Y.place) (Subword.extend_injective Y.place) _ _
    (fun p hp => ?_) fun q => ?_).symm
  · obtain ⟨f, hf, i, hi, hn⟩ : ∃ f ∈ p.val, ∃ i ∈ ends f, ∀ j, Y.place j ≠ i := by
      by_contra hn
      push Not at hn
      exact hp (Subword.extend_surjective Y.place p hn)
    rw [contribution_unpaired G A D hm hu hc ω ℏ _ 0 p hf hi (Y.new i hn), map_zero, map_zero]
  · rw [contribution_waves, ← map_smul _ (∏ i, letterAmplitude _ _ _),
      ← map_smul _ (∏ i, letterAmplitude _ _ _), ht, map_smul, map_smul]
    rfl

/-- A mixed sum with a word of background letters only is zero. -/
theorem mixed_background (i : Fin (n+1)) (hi : ∀ j, ∃ s, mixLabel ((x i).label j) = .inr s) :
    ∑ p, etaTerm D hm hu hc (withBackground G S) A ω ℏ x u c p = 0 := by
  rw [← Momentum.zero, ← Momentum.wick_word, Momentum.wick, LinearMap.sum_apply,
    Finset.sum_eq_zero fun p _ => ?_, map_zero]
  by_cases hg : (graph p).Connected
  · obtain ⟨v, hv⟩ : ∃ v, i ≠ v := by
      by_contra! hn
      obtain ⟨v, hv⟩ := hm
      obtain ⟨v', hv'⟩ := hu
      exact Finset.mem_compl.mp hv' (hn v' ▸ hn v ▸ hv)
    obtain ⟨f, hf, j, hj, rfl⟩ := exists_paired p hg hv
    exact contribution_unpaired G A D hm hu hc ω ℏ _ 0 p hf hj (hi _) _
  · rw [Momentum.contribution_eq, dite_eq_right fun h => hg h.1]

end Main

end HTProof.Pairing.Defect.Intrinsic
end
