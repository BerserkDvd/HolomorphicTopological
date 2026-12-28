module

public import HTProof.Universal.DefectOrbit

/-!
# A genuine test form for the induced graph

Section 7, U8(d). Normalize the integral of a scalar test over the
translation orbit. Its representative is supported in a compact set
at one vertex. It works simultaneously for all integrable invariant
kernels.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical

variable {n m k h t r s : ℕ} (D : Finset (Fin n))

local instance configBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

local instance configHaar {p : ℕ} : (volume : Measure (JointSpace n p h t r s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Positions n h t))
    (volume : Measure (Positions p r s))

def Representative (f : Config D h t r s → ℂ) (b : Grassmann (PosDir n (h+r) (t+s)))
    (a : Probe n h t r s) :=
  ∃ g : Config D h t r s → ℂ, (∀ x, a.a (merge D h t r s x) = g x • b) ∧
    ∀ K : Config D h t r s → ℂ, (∀ x (w : translations D h t r s), K (x + w.val) = K x) →
      Integrable (fun x => K x * f x) → (∫ x, K x * f x) = ∫ x, K x * g x

theorem scalar_test {H T : ℕ} (f : Positions n H T → ℂ) (hf : Enveloped 1 f)
    (v : Fin n) {S : Set (Space H T)} (hs : IsCompact S) (hz : ∀ x, x v ∉ S → f x = 0)
    (b : Grassmann (PosDir n H T)) : IsTestData (fun x => f x • b) := by
  have hc (I) : Enveloped 1 (Form.coeff I (fun x => f x • b)) := by
    have he : Form.coeff I (fun x => f x • b) = fun x => Grassmann.coeff I b * f x := by
      funext x
      simp [Form.coeff,mul_comm]
    rw [he]
    exact hf.const_mul _
  refine ⟨fun I => (hc I).1,fun I k => ?_,v,S,hs,fun x hx => by simp only [hz x hx,zero_smul]⟩
  simpa using (hc I).2 k

theorem compactify (v : Fin n) (hv : D.Nonempty → v ∈ D)
    (μ : Measure (translations D h t r s)) [μ.IsAddHaarMeasure]
    (f : Config D h t r s → ℂ)
    (hf : Enveloped 1 (fun x => ∫ w : translations D h t r s, f (x + w.val) ∂μ))
    (b : Grassmann (PosDir n (h+r) (t+s))) :
    ∃ a, Representative D f b a := by
  obtain ⟨P,hp,hv'⟩ := translation_projection (h := h) (t := t) (r := r) (s := s) D v hv
  obtain ⟨B,hB,hc,hi,hm⟩ := TranslationTest.cutoff μ _ (displacement_inj D v)
  obtain ⟨R,hR⟩ := projection (h := h) (t := t) (r := r) (s := s) D
  let q : Positions n (h+r) (t+s) →L[ℝ] Space (h+r) (t+s) := ContinuousLinearMap.proj v
  let F := fun x => ∫ w : translations D h t r s, f (x + w.val) ∂μ
  let g := fun z => B (q z) * F (R z)
  have hg : Enveloped 1 g := by
    have he := (hB.comp_linear q).mul (hf.comp_linear R)
    simpa only [Function.comp_def,Pi.one_apply,one_mul,show (fun _ : Positions n (h+r) (t+s) => (1 : ℝ)) = 1 from rfl] using he
  have hz (z : Positions n (h+r) (t+s)) (h : z v ∉ tsupport B) : g z = 0 := by
    change B (z v) * _ = _
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
  refine ⟨⟨_,scalar_test g hg v hc hz b⟩,fun x => B (displacement D v h t r s (P x)) * F x,
    fun x => ?_,fun K hK hI => ?_⟩
  · dsimp only [g]
    rw [hv',hR]
    rfl
  exact TranslationTest.invariant μ (translations D h t r s).subtypeL P hp hi hm
    (K := K) (F := f) hK hI

theorem smear_compact (G : Graph n m) (C : Finset (Fin n))
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ)
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e) (hn : C.Nonempty)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ a', Representative (innerMarks D C) (smear D G C u a y τ) b a' := by
  let M := innerMarks D C
  let W := translations M h t r s
  obtain ⟨v,hv⟩ : ∃ v : Fin C.card, M.Nonempty → v ∈ M := by
    by_cases h : M.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨⟨0,Finset.card_pos.mpr hn⟩,fun h' => (h h').elim⟩
  let μ : Measure W := Measure.addHaar
  apply compactify M v hv μ
  exact average_test D G C u a y τ μ W.subtypeL hg ha ht W.subtype_injective (fun w => w.prop)

end HTProof.Graph.Defect
end
