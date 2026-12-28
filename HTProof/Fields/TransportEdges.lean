module

public import HTProof.Universal.AmplitudeSymmetry
public import HTProof.Fields.InsertionAction
public import HTProof.Fields.OrientJets

/-!
# Transport of the edge variables in a test amplitude

Layer F, for F1 and D3. Matchings may enumerate edges in a new
order and turn some of them around. The signs from reversing
their shift derivatives occur twice and cancel.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {k m n H T l : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m))

def transportEdges (k H : ℕ) : EdgeJets m (Fin k) H →ₐ[ℂ] EdgeJets m (Fin k) H :=
  aeval fun j => Sum.elim (fun e => reflect S e • shiftVar k (σ e,j.2))
    (fun i => freeVar m (i,j.2)) j.1

theorem transport_differences (P : Jets (Letter m (Fin k)) H) :
    differences m (Fin k) H
      (rename (Prod.map (moveSlots σ (Equiv.refl _)) id)
        (rename (Prod.map (swapEnds S) id) P)) =
    transportEdges σ S k H (differences m (Fin k) H P) := by
  have h : (differences m (Fin k) H).comp
      ((rename (Prod.map (moveSlots σ (Equiv.refl _)) id)).comp
        (rename (Prod.map (swapEnds S) id))) =
      (transportEdges σ S k H).comp (differences m (Fin k) H) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|e|i,a⟩
    · by_cases he : e ∈ S <;>
        simp [swapEnds,moveSlots,differences,transportEdges,reflect,shiftVar,he]
    · by_cases he : e ∈ S <;>
        simp [swapEnds,moveSlots,differences,transportEdges,reflect,shiftVar,he]
    · simp [swapEnds,moveSlots,differences,transportEdges,freeVar]
  exact DFunLike.congr_fun h P

theorem transport_word (q : Fin l → Fin m × Fin H) (P : Jets (Fin k) H) :
    transportEdges σ S k H (wordJet q P) =
      reflectWord S q • wordJet (Prod.map σ id ∘ q) P := by
  let f : Fin k × Fin H → (Fin m ⊕ Fin k) × Fin H := fun i => (.inr i.1,i.2)
  have h : (transportEdges σ S k H).comp (rename f) = rename f := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [transportEdges,freeVar,f]
  have he : transportEdges σ S k H (rename f P) = rename f P := DFunLike.congr_fun h P
  rw [wordJet,wordJet,map_mul,he,map_prod]
  simp only [transportEdges,aeval_X,Sum.elim_inl,shiftVar,Function.comp_apply,Prod.map_fst,
    Prod.map_snd,id_eq,reflectWord,Finset.prod_smul, mul_smul_comm]
  rfl

variable (G : Graph n m) (ρ : Fin k → Fin n) (a : TestForm k H T) (L : ℝ)

theorem edgeValue_wordJet (ha : IsTestData a) (q : Fin l → Fin m × Fin H)
    (u : List (Fin k × Fin H)) :
    edgeValue G ρ a L (wordJet q (variablesOf u)) = G.WL (partialJet ρ u a) q L := by
  obtain ⟨w,hw⟩ : ∃ w, List.ofFn q = w := ⟨_,rfl⟩
  have hl := congrArg List.length hw
  rw [List.length_ofFn] at hl
  subst l
  have he : q = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  rw [he,← edgeSymbol_eq,edgeValue_symbol G ρ a L ha]

theorem reflectWord_sq (q : Fin l → Fin m × Fin H) :
    reflectWord S q * reflectWord S q = 1 := by
  rw [reflectWord,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by simp [reflect]; split <;> simp

theorem edgeValue_transport (ha : IsTestData a) (hd : 0 < H+T) (U : EdgeJets m (Fin k) H) :
    edgeValue ((G.orient S).permEdges σ.symm) ρ a L (transportEdges σ S k H U) =
      (edgeOrder σ (H+T) * orientation S (H+T)) * edgeValue G ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p c =>
    have hu : monomial p (1 : ℂ) = wordJet (shiftWord p).get (variablesOf (freeWord p)) := by
      rw [← edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    have hq : Prod.map σ.symm id ∘ (Prod.map σ id ∘ (shiftWord p).get) = (shiftWord p).get := by
      funext i
      apply Prod.ext <;> simp
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,transport_word,map_smul,edgeValue_wordJet _ _ _ _ ha,
      edgeValue_wordJet _ _ _ _ ha,WL_permEdges,hq,WL_orient,edgeOrder_self σ hd,permSign,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
    linear_combination c * (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : ℂ)^(H+T+1) *
      orientation S (H+T) * G.WL (partialJet ρ (freeWord p) a) (shiftWord p).get L *
        reflectWord_sq S (shiftWord p).get

end HTProof.Pairing
end
