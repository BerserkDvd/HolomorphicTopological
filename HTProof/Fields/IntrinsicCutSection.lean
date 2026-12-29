module

public import HTProof.Fields.DefectSelected
public import HTProof.Fields.IntrinsicJetMerge

/-!
# The inner matchings as matchings of a shorter list of letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let `B` be a set of `k+1` vertices. The letters
at these vertices form a shorter list, numbered again from zero (`sectionLabel`, `sectionOwner`). A
matching `q` of this list is the same as an inner matching `includeMatching q` for `B`, that is, a
matching of the whole list which joins only letters at the vertices in `B`.

* `innerColors` is the set of the defect edges of `q`. They are the defect edges of
  `includeMatching q` (`color_eq`).
* `first_together`: for a product of a polynomial `P` in the derivatives of the letters at `B` and a
  polynomial `Q` in the derivatives of the other letters, the contraction of the inner matching acts
  only on `P`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
variable {n m k h t r s : ℕ}
/-- A contraction for letters in a longer list and a larger set of vertices. The letters outside the
image of `f` are at other vertices and do not take part. -/
theorem insert_extend {ι κ : Type} [Fintype ι] [Fintype κ] {N m' : ℕ}
    (D : Finset (Fin N)) (A : Graph k m) (F : Graph N m') (E : Finset (Fin m))
    (K : Finset (Fin m')) (u : Fin N ↪ Fin n)
    (v : ι → Fin k) (z : κ → Fin n) (d : k = N) (e : m = m') (f : ι ↪ κ)
    (he : ∀ i, Fin.cast e i ∈ K ↔ i ∈ E)
    (hs : ∀ i, F.src (Fin.cast e i) = Fin.cast d (A.src i))
    (ht : ∀ i, F.tgt (Fin.cast e i) = Fin.cast d (A.tgt i))
    (hf : ∀ i, z (f i) = u (Fin.cast d (v i)))
    (hoff : ∀ i, i ∉ Set.range f → z i ∉ Set.range u)
    (hc : 0 < r+s) (P : Jets (Letter m ι) (h+r)) :
    insert D F K u z t hc (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id)
        (insert (resize d.symm D) A E (Function.Embedding.refl _) v t hc P) := by
  subst N
  refine insert_transport D A E hc f F K _ u v z e he hs ht ?_ hoff P
  intro i j
  rw [hf,u.injective.eq_iff]
  rfl

variable {l : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))

variable (D : Finset (Fin (n+1))) (hc : 0 < r+s) {ι κ : Type} (a : Fin l → ι ⊕ κ)

theorem mem_resize {N : ℕ} (e : n = N) (S : Finset (Fin n)) (i : Fin N) :
    i ∈ resize e S ↔ Fin.cast e.symm i ∈ S := by subst N; rfl

/-- Both vertices of a pair of letters at `B` are on the defect in the new numbering if and only if
this is true in the original numbering. -/
theorem selected_internal (e : Edge (sectionSet w B).card) :
    internal (sectionOwner w hB) (resize hB (innerMarks D B)) e ↔
      internal w D (embedEdge (sectionLabel w B) e) := by
  simp only [internal,mem_resize,innerMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  change (B.orderEmbOfFin rfl (Fin.cast hB.symm (sectionOwner w hB (ofLex e).1)) ∈ D ∧
    B.orderEmbOfFin rfl (Fin.cast hB.symm (sectionOwner w hB (ofLex e).2)) ∈ D) ↔ _
  rw [section_owner,section_owner]
  rfl

/-- The defect edges of a matching `q` of the letters at the vertices in `B`. -/
def innerColors :=
  colors (resize hB (innerMarks D B)) (sectionOwner w hB) (a ∘ sectionLabel w B) q

/-- An edge of `q` is a defect edge if and only if the same edge of the inner matching
`includeMatching q` is one. -/
theorem color_eq (i) :
    Fin.cast (include_card q).symm i ∈ colors D w a (includeMatching q).val ↔
      i ∈ innerColors q D a := by
  unfold innerColors colors
  rw [Finset.mem_filter,Finset.mem_filter,include_label]
  simp only [Finset.mem_univ,true_and,intrinsicEdge,selected_internal]
  rfl

/-- **The contraction of the inner matching `q` acts only on the letters at the vertices in `B`.**
The polynomial `Q` in the derivatives of the other letters is a factor of the result. -/
theorem first_together (P : Jets (Fin (sectionSet w B).card) (h+r))
    (Q : Jets (Fin (sectionSet w Bᶜ).card) (h+r)) :
    first D B (includeMatching q) a t hc (together w B P Q) =
      injectJet q Q (insert (resize hB (innerMarks D B)) (graph q) (innerColors q D a)
        (Function.Embedding.refl _) (freeOwner q) t hc (arrange q P)) := by
  let x := includeMatching q
  have hin : arrange x.val (rename (Prod.map (sectionLabel w B) id) P) =
      rename (Prod.map (along (include_card q).symm (selectedFree q)) id) (arrange q P) := by
    rw [arrange, arrange, rename_rename, rename_rename]
    congr 2
    funext ⟨j,a⟩
    exact congrArg (fun z => (z,a)) (selected_slots q j)
  have hout : arrange x.val (rename (Prod.map (sectionLabel w Bᶜ) id) Q) =
      rename (fun i => (Sum.inr (Sum.inr i.1), i.2))
        (rename (Prod.map (exteriorFree q) id) Q) := by
    rw [arrange,rename_rename,rename_rename]
    congr 2
    funext ⟨j,a⟩
    exact congrArg (fun z => (z,a)) (exterior_slots q j)
  have hoff (i) (hi : i ∉ Set.range (selectedFree q).toEmbedding) :
      freeOwner x.val i ∉ Set.range (B.orderEmbOfFin rfl).toEmbedding := by
    rintro ⟨j,hj⟩
    apply hi
    apply (selected_range q i).mpr
    exact hj ▸ B.orderEmbOfFin_mem rfl j
  rw [first,together,map_mul,hin,hout,insert_free]
  exact congrArg (_ * ·) (insert_extend (innerMarks D B) (graph q) (insideGraph B x)
    (innerColors q D a) (colors D w a x.val)
    (B.orderEmbOfFin rfl).toEmbedding (freeOwner q) (freeOwner x.val)
    hB.symm (include_card q).symm (selectedFree q).toEmbedding
    (color_eq q D a) (include_src q) (include_tgt q) (selected_owner q) hoff hc (t := t) (arrange q P))
end HTProof.Pairing.Defect.Intrinsic.Transfer
end
