module

public import HTProof.Universal.GraphCollisionRestriction

/-!
# Summing the quotient moments of a jet

Layer U, statement U8(d). At positive exterior times the quotient
moments are integrable for the restricted derivatives as well as for
the original test. This permits the sum over odd coordinates to move
through the integral.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory

variable {n m s r a b H T k : ℕ}

theorem testMoment_sum_mul (F : Graph (r + 1) b) {t : Fin b → ℝ}
    (hg : F.Connected) (ht : ∀ j, 0 < t j) {ι : Type} [Fintype ι]
    (g : ι → (Fin (r + 1) → Space H T) → ℂ) (c : ι → ℂ) {v : Fin (r + 1)}
    (hv : ∀ i, Enveloped (fun x => Real.exp (-(pin v).quad x fun _ => 1)) (g i))
    (q : Fin k → Fin b × Fin H) (R : Finset (Fin b × Fin T)) :
    ∑ i, c i * F.testMoment (g i) q R t =
      F.testMoment (fun x => ∑ i, g i x * c i) q R t := by
  let Y := fun x : Fin (r + 1) → Space H T =>
    F.lift.ysProd Finset.univ q R (x,t) * F.lift.anchoredWeight 0 0 (x,t)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x => c i * (g i x * Y x)) :=
    ((F.lift_tame hg ht (hv i)).integrable_mul_ysProd ht Finset.univ q R).const_mul _
  have he (x) : (∑ i, g i x * c i) * Y x = ∑ i, c i * (g i x * Y x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ = ∫ x, (∑ i, g i x * c i) * Y x
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

theorem testMoment_slots (F : Graph (r + 1) b) {t : Fin b → ℝ}
    (hg : F.Connected) (ht : ∀ j, 0 < t j)
    {g : Form (Fin (r + 1) → Space H T) (PosDir (r + 1) H T)}
    (hf : IsTestData g) (q : Fin k → Fin b × Fin H) :
    Grassmann.coeff Finset.univ (F.wD g q t) =
      (-1 : ℂ) ^ k * ∑ E : Finset (Slot b H T), slotWeight E t *
        ∑ J, F.topSlot E J * F.testMoment (Form.coeff J g) (slotWord E q) (realPart E) t := by
  rw [F.coeff_wD_eq_testMoments hg hf q ht, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold topSlot
  ring

theorem envelope_word {g : (Fin (n + 1) → Space H T) → ℂ}
    {p : (Fin (n + 1) → Space H T) → ℝ} (hg : Enveloped p g)
    (l : List (Fin n × Fin H)) : Enveloped p (wirtWord l g) := by
  induction l generalizing g with
  | nil => exact hg
  | cons i l ih => exact ih (hg.wirt _ _)

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem markedSlot_moment (hg : G.Connected) (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hf : IsTestData f) (hr : rootTest C (C.max' hC) f = f)
    (e : Fin (a + 1)) (D : Finset (Slot (m + 1) H T)) (l : List (Fin n × Fin H))
    (q : Fin k → Fin (G.edgeSet C)ᶜ.card × Fin H)
    {t : Fin (G.edgeSet C)ᶜ.card → ℝ} (ht : ∀ i, 0 < t i) :
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc he
    (∑ I, G.markedSlot C hc he e D I * S.outer.testMoment
      (S.restrictTest (wirtWord l (Form.coeff I (permForm π f)))) q (realPart (S.outR D)) t) =
      G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val * S.inner.planeSlot e (S.inR D) *
        ∑ J, (G.contract C).topSlot (S.outR D) J * (G.contract C).testMoment
          (Form.coeff J (partialJet (collapse C) (restorePositions π l) f))
          q (realPart (S.outR D)) t := by
  intro π S
  have ho : S.outer = G.contract C := G.collisionSplit_outer C hc he
  have hout := G.connected_contract C hg hC
  obtain ⟨v,hv⟩ := (hf.permForm π).exists_enveloped
  obtain ⟨w,hw⟩ := (hf.partialJet (collapse C) (restorePositions π l)).exists_enveloped
  rw [ho, testMoment_sum_mul _ hout ht _ _ (fun I =>
    S.enveloped_restrictTest (envelope_word (hv I) l))]
  have h := funext (G.markedSlot_jet C hc he hl hd hC hf hr e D l)
  rw [h, ← testMoment_sum_mul _ hout ht _ _ hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only [factoredSlot, S]
  ring

end HTProof.Graph
