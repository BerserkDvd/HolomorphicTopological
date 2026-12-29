module

public import HTProof.Fields.IntrinsicWickExistence
public import HTProof.Fields.PlaneWaveBodies
public import HTProof.Fields.PlaneWaveMixed

/-!
# Couplings of a defect with background letters as couplings with plane waves

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Take a bulk theory with a linear
defect and add background letters to the bulk. Their restrictions to the defect, with the normal
derivatives, are background letters of the theory on the defect. If the background fields are plane
waves, a restricted letter with normal derivatives is a number times the plane wave with the
momentum along the defect (`lineAmplitude`, `lineMomentum`).

Couplings of the bulk and of the defect with background letters become couplings with plane waves
(`Bodies`), and the vector field on the coupling of the defect becomes the vector field with plane
waves, `WaveSum.lineEta` (`line_bodies`). In the graphs with vertices in the bulk and on the defect
a word on the defect is a word with normal derivatives (`defectWord`). Its body, weight and momentum
along the defect are those of the word on the defect (`lineReading`, `weight_line`,
`momentum_line`). The normal components of the momentum of such a vertex do not matter
(`mixedWave_congr`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

namespace Defect.Intrinsic
open Wave

variable {ι κ S R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

section Readings

variable {a : S → ℂ} {m : S → Mom (h+r)}

/-- The body of a bulk word in a mixed graph. -/
def bulkReading {x : JetWord (ι ⊕ S) (h+r)} {y : JetWord ι (h+r)}
    (q : WordReading (id : ι ⊕ S → ι ⊕ S) x y) :
    WordReading (mixLabel (κ := κ)) (bulkWord κ x) (bulkWord κ y) where
  reading :=
    { place := q.reading.place
      old := fun j => congrArg (fun z => mixLabel (.inl z)) (q.reading.old j)
      new := fun i hi => by
        obtain ⟨s, hs⟩ := q.reading.new i hi
        exact ⟨s, congrArg (fun z => mixLabel (.inl z)) hs⟩ }
  jet_eq := q.jet_eq

theorem momentum_bulk (x : JetWord (ι ⊕ S) (h+r)) :
    wordMomentum (mixLabel (κ := κ)) m (bulkWord κ x) = wordMomentum id m x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change Sum.elim _ m (mixLabel (.inl (x.label i))) = Sum.elim _ m (x.label i)
  cases x.label i <;> rfl

theorem weight_bulk (x : JetWord (ι ⊕ S) (h+r)) :
    wordWeight (mixLabel (κ := κ)) a m (bulkWord κ x) = wordWeight id a m x := by
  refine Finset.prod_congr rfl fun i _ => ?_
  change Sum.elim _ _ (mixLabel (.inl (x.label i))) = Sum.elim _ _ (x.label i)
  cases x.label i <;> rfl

theorem background_bulkWord {x : JetWord (ι ⊕ S) (h+r)} (hx : ∀ j, ∃ s, id (x.label j) = .inr s)
    (j : Fin (bulkWord κ x).len) : ∃ s, mixLabel ((bulkWord κ x).label j) = .inr s := by
  obtain ⟨s, hs⟩ := hx j
  exact ⟨s, congrArg (fun z => mixLabel (.inl z)) hs⟩

theorem mix_old {l : Label (ι ⊕ S) κ r} {b : Label ι κ r} (hl : lineLabel l = .inl b) :
    mixLabel (asJet l).1 = .inl (asJet b).1 ∧ (asJet l).2 = (asJet b).2 := by
  rcases l with ⟨i | i, p⟩ | i
  · cases hl
    exact ⟨rfl, rfl⟩
  · cases hl
  · cases hl
    exact ⟨rfl, rfl⟩

theorem mix_new {l : Label (ι ⊕ S) κ r} {q : S × (Fin r → ℕ)} (hl : lineLabel l = .inr q) :
    mixLabel (asJet l).1 = .inr q.1 ∧ (asJet l).2 = q.2 := by
  rcases l with ⟨i | i, p⟩ | i
  · cases hl
  · cases hl
    exact ⟨rfl, rfl⟩
  · cases hl

/-- The body of a word on the defect in a mixed graph. -/
def lineReading {x : JetWord (Label (ι ⊕ S) κ r) h} {y : JetWord (Label ι κ r) h}
    (q : WordReading lineLabel x y) : WordReading mixLabel (defectWord x) (defectWord y) where
  reading :=
    { place := q.reading.place
      old := fun j => (mix_old (q.reading.old j)).1
      new := fun i hi => by
        obtain ⟨s, hs⟩ := q.reading.new i hi
        exact ⟨s.1, (mix_new hs).1⟩ }
  jet_eq := show ∀ j : Fin y.len, MvPolynomial.rename (Fin.castAdd r) (y.jet j) *
        ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ (asJet (y.label j)).2 a =
      MvPolynomial.rename (Fin.castAdd r) (x.jet (q.reading.place j)) *
        ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ (asJet (x.label (q.reading.place j))).2 a from
    fun j => by rw [q.jet_eq, (mix_old (q.reading.old j)).2]

theorem background_defectWord {x : JetWord (Label (ι ⊕ S) κ r) h}
    (hx : ∀ j, ∃ s, lineLabel (x.label j) = .inr s) (j : Fin (defectWord x).len) :
    ∃ s, mixLabel ((defectWord x).label j) = .inr s := by
  obtain ⟨s, hs⟩ := hx j
  exact ⟨s.1, (mix_new hs).1⟩

theorem momentum_line (x : JetWord (Label (ι ⊕ S) κ r) h) (j : Fin h) :
    wordMomentum mixLabel m (defectWord x) (Fin.castAdd r j) =
      wordMomentum lineLabel (lineMomentum m) x j := by
  rw [wordMomentum, wordMomentum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun (i : Fin x.len) _ => ?_
  change (Sum.elim (fun _ => 0) m (mixLabel (asJet (x.label i)).1) : Mom (h+r)) (Fin.castAdd r j) =
    (Sum.elim (fun _ => 0) (lineMomentum m) (lineLabel (x.label i)) : Mom h) j
  rcases hl : lineLabel (x.label i) with b | q
  · rw [(mix_old hl).1]; rfl
  · rw [(mix_new hl).1]; rfl

theorem weight_line (x : JetWord (Label (ι ⊕ S) κ r) h) :
    wordWeight mixLabel a m (defectWord x) =
      wordWeight lineLabel (lineAmplitude a m) (lineMomentum m) x := by
  refine Finset.prod_congr rfl fun i _ => ?_
  change Sum.elim _ (fun s => a s * MvPolynomial.eval (m s) (MvPolynomial.rename (Fin.castAdd r)
    (x.jet i) * ∏ b, MvPolynomial.X (Fin.natAdd h b) ^ (asJet (x.label i)).2 b))
      (mixLabel (asJet (x.label i)).1) = Sum.elim _ _ (lineLabel (x.label i))
  rcases hl : lineLabel (x.label i) with b | q
  · rw [(mix_old hl).1]; rfl
  · rw [(mix_new hl).1, (mix_new hl).2]
    simp only [Sum.elim_inr, map_mul, map_prod, map_pow, MvPolynomial.eval_X, lineAmplitude]
    rw [MvPolynomial.eval_rename, mul_assoc, mul_comm (∏ _, _)]
    rfl

end Readings

section Brackets

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (ω : Orientation)
  (ℏ : R) (y : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  (μ ν : Fin (n+1) → Mom (h+r))

theorem mixedWave_eq : mixedWave G A D hm hu hc ω ℏ y u c μ =
    ((waveClass (theory G.odd A r).odd h).comp
      ((AddMonoidAlgebra.lsingle (Defect.Momentum.tangent μ)).comp
        (positive (theory G.odd A r).odd h).subtype)).rTensor R
      (Momentum.representative D hm hu hc G A ω ℏ y u c μ) := by
  rw [mixedWave, Momentum.bracket, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

/-- The normal momenta of the vertices on the defect do not matter. -/
theorem mixedWave_congr (hν : ∀ i, Graph.Defect.Allowed D h r i → μ i.1 i.2 = ν i.1 i.2)
    : mixedWave G A D hm hu hc ω ℏ y u c μ = mixedWave G A D hm hu hc ω ℏ y u c ν := by
  have ht : Defect.Momentum.tangent (r := r) μ = Defect.Momentum.tangent ν := by
    funext j
    exact Finset.sum_congr rfl fun i _ => hν (i, Fin.castAdd r j) fun _ => j.isLt
  rw [mixedWave_eq, mixedWave_eq, ht,
    Momentum.depends_on_allowed D hm hu hc G A ω ℏ y u c μ ν hν]

theorem mixedWave_weights (z : Fin (n+1) → ℂ) :
    mixedWave G A D hm hu hc ω ℏ y u (fun i => z i • c i) μ =
      (∏ i, z i) • mixedWave G A D hm hu hc ω ℏ y u c μ := by
  rw [mixedWave_eq, mixedWave_eq, ← map_smul]
  refine congrArg _ ?_
  rw [Momentum.representative, Momentum.representative, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Momentum.piece
  split_ifs
  · dsimp only
    rw [collect_smul, mul_smul_comm, tmul_smul, smul_comm]
  · rw [smul_zero]

end Brackets
section Eta

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {a : S → ℂ} {m : S → Mom (h+r)}
  {g : (withBackground G S).SpaceAt P (h+r+(t+s))} {δ : Coupling (withBackground G S).odd A P r}
  {B : Presentation (withBackground G S) P (h+r+(t+s)) g}
  {Y : Presentation (theory (withBackground G S).odd A r) P (h+t) δ}
  {X : WaveSum G P (h+r+(t+s))} {Z : WaveSum (theory G.odd A r) P (h+t)}

/-- The graphs for one tuple of terms of the couplings, for plane waves. The maps `e` and `f` give
the corresponding terms with background letters. -/
theorem tuple_bodies {e : X.Index → B.Index} {f : Z.Index → Y.Index}
    (h1 : ∀ i, Nonempty (WordReading id (B.word (e i)) (X.word i)) ∧
      X.momentum i = wordMomentum id m (B.word (e i)) ∧ X.parity i = B.parity (e i) ∧
      X.coeff i = wordWeight id a m (B.word (e i)) • B.coeff (e i))
    (h3 : ∀ i, Nonempty (WordReading lineLabel (Y.word (f i)) (Z.word i)) ∧
      Z.momentum i = wordMomentum lineLabel (lineMomentum m) (Y.word (f i)) ∧
      Z.parity i = Y.parity (f i) ∧ Z.coeff i =
        wordWeight lineLabel (lineAmplitude a m) (lineMomentum m) (Y.word (f i)) • Y.coeff (f i))
    (χ : Orientation) (hc : 0 < r+s) (i : Fin (n+1) → X.Index ⊕ Z.Index) :
    WaveSum.mixedTuple X Z χ hc i =
      (waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)).rTensor R
        (etaTuple B Y χ hc (Sum.map e f ∘ i)) := by
  unfold WaveSum.mixedTuple etaTuple
  have hd : Defect.marked (Sum.map e f ∘ i) = Defect.marked i := Defect.Oriented.marked_map _ _ _
  simp only [hd]
  split_ifs with hm
  · refine Eq.trans ?_ (waveValue_mixed G A a m _ hm.1 hm.2 hc χ P.hbar _
      (Sum.elim (bulkWord κ ∘ X.word) (defectWord ∘ Z.word) ∘ i) _ _ fun l => ?_).symm
    · rw [← mixedWave_weights]
      have hp : Sum.elim B.parity Y.parity ∘ Sum.map e f ∘ i =
          Sum.elim X.parity Z.parity ∘ i := by
        funext l
        simp only [Function.comp_apply]
        rcases i l with b | b
        · exact (h1 b).2.2.1.symm
        · exact (h3 b).2.2.1.symm
      have hw : (fun l => wordWeight mixLabel a m
          ((Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ Sum.map e f ∘ i) l) •
            (Sum.elim B.coeff Y.coeff ∘ Sum.map e f ∘ i) l) = Sum.elim X.coeff Z.coeff ∘ i := by
        funext l
        simp only [Function.comp_apply]
        rcases i l with b | b
        · exact (congrArg (· • B.coeff (e b)) (weight_bulk (κ := κ) (B.word (e b)))).trans
            (h1 b).2.2.2.symm
        · exact (congrArg (· • Y.coeff (f b)) (weight_line (Y.word (f b)))).trans
            (h3 b).2.2.2.symm
      rw [hw, hp]
      refine mixedWave_congr G A _ _ _ hc χ _ _ _ _ _ _ fun q hq => ?_
      obtain ⟨l, j⟩ := q
      simp only [Function.comp_apply]
      rcases hil : i l with b | b
      · refine congrFun ((h1 b).2.1.trans ?_) j
        exact (momentum_bulk (κ := κ) (B.word (e b))).symm
      · have hj : j.val < h := hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hil]; rfl⟩)
        obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castAdd r j' := ⟨⟨j.val, hj⟩, rfl⟩
        refine (Fin.append_left _ _ _).trans ((congrFun (h3 b).2.1 j').trans ?_)
        exact (momentum_line (Y.word (f b)) j').symm
    · simp only [Function.comp_apply]
      rcases i l with b | b
      · exact ⟨bulkReading (h1 b).1.some⟩
      · exact ⟨lineReading (h3 b).1.some⟩
  · exact (map_zero _).symm

/-- The sum over the graphs with vertices in the bulk and on the defect, for plane waves. -/
theorem mixed_bodies (hX : Bodies id a m B X)
    (hZ : Bodies lineLabel (lineAmplitude a m) (lineMomentum m) Y Z) (χ : Orientation)
    (hc : 0 < r+s) : WaveSum.mixedEta X Z χ hc =
      (waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)).rTensor R
        (mixedEta B Y χ hc) := by
  obtain ⟨e, he, h1, h2⟩ := hX
  obtain ⟨f, hf, h3, h4⟩ := hZ
  rw [mixedEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [etaOrder, map_smul, map_sum]
  refine congrArg _ (Fintype.sum_of_injective (Sum.map e f ∘ ·) (he.sumMap hf).comp_left _ _
    (fun j hj => ?_) fun i => tuple_bodies h1 h3 χ hc i)
  have hn : ∃ l, j l ∉ Set.range (Sum.map e f) := by
    by_contra hn
    push Not at hn
    choose i hi using hn
    exact hj ⟨i, funext hi⟩
  obtain ⟨l, hl⟩ := hn
  unfold etaTuple
  split_ifs with hd
  · refine (congrArg _ (mixed_background G A _ hd.1 hd.2 hc χ P.hbar _ _ _ l fun q => ?_)).trans
      (map_zero _)
    revert q
    simp only [Function.comp_apply]
    rcases hjl : j l with b | b
    · exact background_bulkWord (h2 b fun ⟨i, hi⟩ => hl ⟨.inl i, by rw [hjl, ← hi]; rfl⟩)
    · exact background_defectWord (h4 b fun ⟨i, hi⟩ => hl ⟨.inr i, by rw [hjl, ← hi]; rfl⟩)
  · exact map_zero _

/-- **The vector field on the coupling of the defect with background letters**, for plane waves. -/
theorem line_bodies (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) (hX : Bodies id a m B X)
    (hZ : Bodies lineLabel (lineAmplitude a m) (lineMomentum m) Y Z) : WaveSum.lineEta X hc Z =
      (waveValue (background_line G A).odd_eq (lineAmplitude a m) (lineMomentum m)).rTensor R
        (defectEta hA hd hc g δ).val := by
  rw [defectEta_eq hA hd hc B Y, WaveSum.lineEta, mixed_bodies hX hZ,
    hZ.eta_eq (background_line G A) (compatible _ _ hA r) hd, ← map_smul, ← map_add]
  rfl

end Eta
end Defect.Intrinsic
end HTProof.Pairing
end
