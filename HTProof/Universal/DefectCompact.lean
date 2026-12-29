module

public import HTProof.Analysis.TranslationTest
public import HTProof.Universal.DefectObserved
public import HTProof.Universal.DefectOrbit

/-!
# A test form in place of the other vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The kernel of a graph with the
vertices `D` on the defect is invariant under the common translations of all vertices along the
defect, and under all common translations if `D` is empty (`translations`). So only the integral of
a function `f` of the positions over these translations matters when the kernel is integrated
against `f`. A test form is a `Representative` of `f` if it is a function times a given constant
form, and this function has the same integrals as `f` against all invariant functions.

* If the integral of `f` over the translations is smooth with bounded derivatives, then `f` has a
  representative which is a test form with compact support in the position of one vertex
  (`compactify`).
* This applies to the following situation. Let `C` be a nonempty set of vertices of a connected
  graph. A function of all positions which decays outside `C` is integrated over the positions of
  the vertices outside `C`. The result has such a representative (`DecaysOutside.representative`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical

variable {n m k h t r s : ℕ} (D : Finset (Fin n))

/-- On the configurations with the vertices `D` on the defect the test form `a` is a function `g`
times the constant form `b`. Every function which is invariant under the translations has the same
integral against `f` and against `g`, if the first one converges absolutely. -/
def Representative (f : Config D h t r s → ℂ) (b : Grassmann (PosDir n (h+r) (t+s)))
    (a : Probe n h t r s) :=
  ∃ g : Config D h t r s → ℂ, (∀ x, a.a (merge D h t r s x) = g x • b) ∧
    ∀ K : Config D h t r s → ℂ, (∀ x (w : translations D h t r s), K (x + w.val) = K x) →
      Integrable (fun x => K x * f x) → (∫ x, K x * f x) = ∫ x, K x * g x

/-- A smooth function with bounded derivatives, which vanishes unless the position of the vertex `v`
lies in a compact set, gives a test form when it is multiplied by a constant form. -/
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

/-- **A representative with compact support in the position of one vertex** exists, if the integral
of `f` over the translations is smooth with bounded derivatives. If there are vertices on the
defect, the vertex `v` must be one of them. -/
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

/-- **A test form in place of the vertices outside `C`.** The integral of a function which decays
outside `C` over the positions of the vertices outside `C` has a representative with compact support
in one position. -/
theorem DecaysOutside.representative {G : Graph n m} {C : Finset (Fin n)}
    {F : Positions n (h+r) (t+s) → ℂ} (hF : DecaysOutside G C F) (hg : G.Connected)
    (hn : C.Nonempty) (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ a, Representative (innerMarks D C) (overSpectators D C F) b a := by
  let M := innerMarks D C
  let W := translations M h t r s
  obtain ⟨v,hv⟩ : ∃ v : Fin C.card, M.Nonempty → v ∈ M := by
    by_cases h : M.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨⟨0,Finset.card_pos.mpr hn⟩,fun h' => (h h').elim⟩
  let μ : Measure W := Measure.addHaar
  apply compactify M v hv μ
  exact hF.average D hg μ (ρ := W.subtypeL) W.subtype_injective (fun w => w.prop)

end HTProof.Graph.Defect
end
