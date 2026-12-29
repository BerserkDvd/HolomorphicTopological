module

public import HTProof.Fields.IntrinsicConfinement
public import HTProof.Fields.IntrinsicCutSection
public import HTProof.Fields.IntrinsicPermutationWick

/-!
# The signs and scalars of the inner matchings for a shorter list of letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let `q` be a matching of the letters at the
vertices in a set `B`, and `includeMatching q` the inner matching of the whole list, as in
`IntrinsicCutSection.lean`.

* `inside_eq`: the Koszul sign and the scalars of the inner matching are the Wick factor of `q` for
  the shorter list of letters.
* `faceScalar` is the sign `faceOrientation` of a graph with `τ = 0`, and zero for all other graphs.
  `faceScalar_include`: it is the same for the graph of the inner matching and for the graph of `q`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
variable {n m k h t r s : ℕ}
variable {l : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))

variable (D : Finset (Fin (n+1))) (hc : 0 < r+s) {ι κ : Type} (a : Fin l → ι ⊕ κ)

variable (odd : ι ⊕ κ → Bool)
/-- The odd letters at the vertices in `B` are the odd letters of the shorter list, in the original
numbering. -/
theorem section_odd (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1))) :
    (oddPlaces odd a).filter (fun j => w j ∈ B) =
      (oddPlaces odd (a ∘ sectionLabel w B)).map (sectionLabel w B).toEmbedding := by
  ext i
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hi,hw⟩
    obtain ⟨j,rfl⟩ := section_surj w B hw
    exact ⟨j,by simpa [oddPlaces] using hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by simpa [oddPlaces] using hj,section_mem w B _⟩

theorem firstSign_eq (hm : Monotone w) :
    firstSign (oddPlaces odd a) B (includeMatching q) =
      signs (oddPlaces odd (a ∘ sectionLabel w B))
        (grouped (sectionOwner w hB)) (grouped (rankOf q)) := by
  rw [firstSign, section_odd, signs, signs]
  simp only [Finset.prod_map,show ∀ i, (sectionLabel w B).toEmbedding i = sectionLabel w B i
    from fun _ => rfl, grouped_mono hm, grouped_mono (section_mono w hB hm),
    (sectionLabel w B).lt_iff_lt,include_grouped]


variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- **The Wick factor of the inner matching** is that of the matching `q` of the shorter list. -/
theorem inside_eq (hm : Monotone w) :
    insideFactor B (includeMatching q) (oddPlaces (Sum.elim G.odd A.odd) a)
        (pair G A D w a) =
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) (a ∘ sectionLabel w B))
        (pair G A (resize hB (innerMarks D B)) (sectionOwner w hB) (a ∘ sectionLabel w B)) q := by
  rw [insideFactor, firstSign_eq q a _ hm, wickFactor,
    show (includeMatching q).val.val = q.val.map (embedEdge (sectionLabel w B)).toEmbedding
      from rfl, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have he : (ofLex (embedEdge (sectionLabel w B) e)).1 =
      (ofLex (embedEdge (sectionLabel w B) e)).2 ↔ (ofLex e).1 = (ofLex e).2 :=
    (sectionLabel w B).injective.eq_iff
  change pair G A D w a (embedEdge (sectionLabel w B) e) = _
  simp only [pair,he,selected_internal]
  rfl

/-- The sign `faceOrientation` of a graph with `τ = 0` for the set of all vertices, and zero for the
other graphs. `D` is the set of the vertices on the defect and `E` the set of the defect edges. -/
def faceScalar {N M : ℕ} (D : Finset (Fin N)) (F : Graph N M)
    (E : Finset (Fin M)) (h t r s : ℕ) : ℂ :=
  if Graph.Defect.Intrinsic.tau D F E Finset.univ h t r s = 0 then
    sign D E 1 h t r s else 0

/-- The factor `faceScalar` is the same for the graph of the inner matching and for the graph of
`q`. -/
theorem faceScalar_include :
    faceScalar (innerMarks D B) (insideGraph B (includeMatching q))
        (colors D w a (includeMatching q).val) h t r s =
      faceScalar (resize hB (innerMarks D B)) (graph q) (innerColors q D a) h t r s := by
  have move {N M : ℕ} (T : Finset (Fin N)) (F : Graph N M) (K : Finset (Fin M))
      (c : k+1 = N) (e : q.val.card = M)
      (he : ∀ i, Fin.cast e i ∈ K ↔ i ∈ innerColors q D a)
      (hs : ∀ i, F.src (Fin.cast e i) = Fin.cast c ((graph q).src i))
      (ht : ∀ i, F.tgt (Fin.cast e i) = Fin.cast c ((graph q).tgt i)) :
      faceScalar T F K h t r s =
        faceScalar (resize c.symm T) (graph q) (innerColors q D a) h t r s := by
    subst N M
    have hk : K = innerColors q D a := Finset.ext he
    have h₁ : F.src = (graph q).src := funext hs
    have h₂ : F.tgt = (graph q).tgt := funext ht
    have hF : F = graph q := by cases F; simp only at h₁ h₂; subst_vars; rfl
    rw [hF,hk]
    rfl
  exact move _ _ _ hB.symm (include_card q).symm (color_eq q D a)
    (include_src q) (include_tgt q)

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
