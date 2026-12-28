module

public import HTProof.Fields.DefectOutput

/-!
# Restrict the first operation to the selected word

Section 7, F1. Spectators leave the mixed root momentum unchanged.
The mark set restricts in the same order as the inner interactions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect

def resize {N : ℕ} (e : n = N) (S : Finset (Fin n)) : Finset (Fin N) := e ▸ S

theorem resize_sign {N : ℕ} (e : n = N) (S : Finset (Fin n)) :
    faceSign (resize e S) h t r s = faceSign S h t r s := by subst N; rfl

theorem insert_extend {ι κ : Type} [Fintype ι] [Fintype κ] {N m' : ℕ}
    (D : Finset (Fin N)) (A : Graph k m) (F : Graph N m') (u : Fin N ↪ Fin n)
    (v : ι → Fin k) (z : κ → Fin n) (d : k = N) (e : m = m') (f : ι ↪ κ)
    (hs : ∀ i, F.src (Fin.cast e i) = Fin.cast d (A.src i))
    (ht : ∀ i, F.tgt (Fin.cast e i) = Fin.cast d (A.tgt i))
    (hf : ∀ i, z (f i) = u (Fin.cast d (v i)))
    (hoff : ∀ i, i ∉ Set.range f → z i ∉ Set.range u)
    (hc : 0 < r+s) (P : Jets (Letter m ι) (h+r)) :
    insert D F u z t hc (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id)
        (insert (resize d.symm D) A (Function.Embedding.refl _) v t hc P) := by
  subst N
  refine insert_transport D A hc f F _ u v z e hs ht ?_ hoff P
  intro i j
  rw [hf,u.injective.eq_iff]
  rfl

variable {l : ℕ} {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))

theorem active_include :
    firstActive B (includeMatching q) ↔ q.val.Nonempty ∧ (graph q).Connected := by
  have he {N M : ℕ} (F : Graph N M) (c : k+1 = N) (e : q.val.card = M)
      (hs : ∀ i, F.src (Fin.cast e i) = Fin.cast c ((graph q).src i))
      (ht : ∀ i, F.tgt (Fin.cast e i) = Fin.cast c ((graph q).tgt i)) :
      F.Connected ↔ (graph q).Connected := by
    subst N M
    have h₁ : F.src = (graph q).src := funext hs
    have h₂ : F.tgt = (graph q).tgt := funext ht
    have h : F = graph q := by cases F; simp only at h₁ h₂; subst_vars; rfl
    rw [h]
  rw [firstActive, he _ hB.symm (include_card q).symm (include_src q) (include_tgt q)]
  exact and_congr (by rw [← Finset.card_pos,include_card,Finset.card_pos]) Iff.rfl

variable (D : Finset (Fin (n+1))) (hc : 0 < r+s)

theorem first_together (P : Jets (Fin (sectionSet w B).card) (h+r))
    (Q : Jets (Fin (sectionSet w Bᶜ).card) (h+r)) :
    first D B (includeMatching q) t hc (together w B P Q) =
      injectJet q Q (insert (resize hB (innerMarks D B)) (graph q)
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
    (B.orderEmbOfFin rfl).toEmbedding (freeOwner q) (freeOwner x.val)
    hB.symm (include_card q).symm (selectedFree q).toEmbedding
    (include_src q) (include_tgt q) (selected_owner q) hoff hc (t := t) (arrange q P))

variable {ι : Type} (G : PairingData ι (h+r) (t+s)) (a : Fin l → ι)

theorem inside_eq (hm : Monotone w) :
    insideFactor B (includeMatching q) (oddPlaces G.odd a) (G.fields.coeff a) =
      wickFactor (oddPlaces G.odd (a ∘ sectionLabel w B))
        (G.fields.coeff (a ∘ sectionLabel w B)) q := by
  have he := firstFactor_eq q G a hm
  rw [firstFactor,mul_assoc,hB] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) he

theorem selected_output (hm : Monotone w) (ha : firstActive B (includeMatching q))
    (hf : (unused q).Nonempty) (P : Jets (Fin (sectionSet w B).card) (h+r))
    (Q : Jets (Fin (sectionSet w Bᶜ).card) (h+r)) :
    survivingInput G D a hc (includeMatching q) (together w B P Q) =
      injectJet q Q (output G (resize hB (innerMarks D B)) hc (a ∘ sectionLabel w B) q P) := by
  rw [survivingInput,inside_eq q G a hm,first_together,output,
    ite_eq_left ⟨((active_include q).mp ha).1,((active_include q).mp ha).2,hf⟩,
    resize_sign,map_smul,map_smul]

end HTProof.Pairing.Marked
end
