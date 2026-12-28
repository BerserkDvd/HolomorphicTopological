module

public import HTProof.Universal.GraphContractTrace

/-!
# Integrating the quotient terms in U8(d)

Layer U. A polynomial insertion gives a finite sum of shift derivatives of
the quotient amplitude, each with its own differentiated test form. Transfer
the time density to the original exterior edge labels. The integral and
integrability statements then follow from U8(a) and the interior estimates.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ}

/-- One coefficient, including its multiplicity and sign, of a polynomial
insertion. The length of the exterior shift word may vary between terms. -/
structure InsertionTerm (n m H T : ℕ) where
  coeff : ℂ
  test : Form (Fin n → Space H T) (PosDir n H T)
  regular : IsTestData test
  order : ℕ
  word : Fin order → Fin m × Fin H

variable (G : Graph n m)

noncomputable def insertionDensity (p : List (InsertionTerm n m H T)) (t : Fin m → ℝ) : ℂ :=
  (p.map fun u => u.coeff * Grassmann.coeff Finset.univ (G.wD u.test u.word t)).sum

noncomputable def insertionAmplitude (p : List (InsertionTerm n m H T)) (L : ℝ) : ℂ :=
  (p.map fun u => u.coeff * G.WL u.test u.word L).sum

theorem insertionAmplitude_zero (hd : 0 < H + T) (hs : ¬G.Sparse H T)
    (p : List (InsertionTerm n m H T)) (L : ℝ) : G.insertionAmplitude p L = 0 := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    unfold insertionAmplitude at *
    rw [List.map_cons, List.sum_cons, G.WL_zero_of_not_sparse hd hs, mul_zero, zero_add, ih]

theorem insertion_integral (hg : G.Connected) (hd : 0 < H + T) (hm : 0 < m)
    (p : List (InsertionTerm n m H T)) (hL : 0 < L) :
    IntegrableOn (G.insertionDensity p) (cube _ L) ∧
      (∫ t in cube _ L, G.insertionDensity p t) = G.insertionAmplitude p L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction p with
  | nil =>
    simp only [insertionDensity, insertionAmplitude, List.map_nil, List.sum_nil, integral_zero,
      and_true]
    exact integrableOn_zero
  | cons u p ih =>
    let f := fun t => u.coeff * Grassmann.coeff Finset.univ (G.wD u.test u.word t)
    have hf : IntegrableOn f (cube _ L) :=
      (G.integrableOn_wD hg hd u.regular u.word hL).const_mul _
    have he : G.insertionDensity (u :: p) = fun t => f t + G.insertionDensity p t := rfl
    rw [he]
    refine ⟨hf.add ih.1, ?_⟩
    rw [integral_add hf ih.1, ih.2]
    unfold f
    rw [integral_const_mul]
    rfl

/-- The quotient times in the order inherited from the original graph. -/
noncomputable def quotientDensity (C : Finset (Fin n))
    (p : List (InsertionTerm (Cᶜ.card + 1) (G.edgeSet C)ᶜ.card H T)) :
    Density (G.edgeSet C) :=
  fun t => (G.contract C).insertionDensity p (fun j => t (G.outerEdge C j))

theorem quotient_integral (hg : G.Connected) (hd : 0 < H + T)
    {C : Finset (Fin n)} (hc : C.Nonempty) (he : G.edgeSet C ≠ Finset.univ)
    (p : List (InsertionTerm (Cᶜ.card + 1) (G.edgeSet C)ᶜ.card H T)) (hL : 0 < L) :
    IntegrableOn (G.quotientDensity C p) (cube _ L) ∧
      (∫ t in cube _ L, G.quotientDensity C p t) = (G.contract C).insertionAmplitude p L := by
  let E := (G.edgeSet C)ᶜ
  let σ := (G.outerEdge C).toEquiv.symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin E.card => ℝ) σ
  have happ (t : ↥E → ℝ) (i : ↥E) : φ t (σ i) = t i := by
    unfold φ
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin E.card => ℝ) σ t i
  have hφ (t : ↥E → ℝ) (j : Fin E.card) : φ t j = t (G.outerEdge C j) := by
    have h := happ t (σ.symm j)
    rwa [σ.apply_symm_apply] at h
  have hpre : φ ⁻¹' cube _ L = cube (↥E) L := by
    ext t
    simp only [Set.mem_preimage, cube, region, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      simpa only [Pi.zero_apply, happ] using h (σ i)
    · intro h j
      rw [hφ]
      exact h _
  have hmp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin E.card => ℝ) σ
  have hpos : 0 < E.card := by
    by_contra! h
    have hE := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact he (Finset.eq_univ_of_forall fun i => by
      by_contra hi
      have hm : i ∈ E := Finset.mem_compl.mpr hi
      simp [hE] at hm)
  obtain ⟨hi, hint⟩ := (G.contract C).insertion_integral (G.connected_contract C hg hc) hd hpos p hL
  have hi' := (hmp.integrableOn_comp_preimage φ.measurableEmbedding).mpr hi
  have hint' := hmp.setIntegral_preimage_emb φ.measurableEmbedding
    ((G.contract C).insertionDensity p) (cube _ L)
  have heq : G.quotientDensity C p = (G.contract C).insertionDensity p ∘ φ := by
    funext t
    rw [Function.comp_apply, show φ t = _ from funext (hφ t)]
    rfl
  rw [hpre] at hi' hint'
  rw [heq]
  exact ⟨hi', hint'.trans hint⟩

variable (F : Graph (n + 1) (m + 1))
  {b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- Local-to-global reduction of U8(d). To prove an insertion formula, it
suffices to match the local trace for each sparse quotient. The conclusion
sums actual quotient amplitudes over all proper induced Laman graphs. -/
theorem lowerFaces_of_quotient_traces (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (p : ∀ C : Finset (Fin (n + 1)), List (InsertionTerm (Cᶜ.card + 1) (F.edgeSet C)ᶜ.card H T))
    (ht : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T →
      ∀ x y, Valid L x y → zeros x = F.edgeSet C →
        Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0)
          (𝓝 (mass (F.edgeSet C) (F.quotientDensity C (p C)) x y))) :
    Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD b q ε L e ε) (𝓝[>] 0)
      (𝓝 (F.wholeTerm b q +
        ∑ C ∈ F.properLamanSets H T, (F.contract C).insertionAmplitude (p C) L)) := by
  have hi (C) (hc : C ∈ F.properLamanSets H T) :=
    F.quotient_integral hg hd
      (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
        (F.card_ge_two (F.mem_properLamanSets.mp hc).2.1)))
      (F.edgeSet_proper hg (F.mem_properLamanSets.mp hc).1) (p C) hL
  have h := F.lowerFlux_of_vertex_traces hg hd ha q hL (fun C => F.quotientDensity C (p C))
    (fun C => (F.contract C).insertionAmplitude (p C) L)
    (fun C _ hq => (F.contract C).insertionAmplitude_zero hd hq (p C) L) (fun C hc _ => hi C hc) ht
  rw [← h, F.lowerFlux_eq hg hd ha q hL]
  exact F.tendsto_lowerFaces hg hd ha q hL

end HTProof.Graph
