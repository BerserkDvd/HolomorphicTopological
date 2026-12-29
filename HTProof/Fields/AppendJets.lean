module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.IteratedBracket
public import HTProof.Fields.WordFibres

/-!
# Concatenating the last input

Layer F, statement F2. Use two consecutive intervals of letters.
The second is the entire last vertex, so its total momentum is the
total momentum at that vertex.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.JetWord

open MvPolynomial Koszul
open scoped Classical

variable {n l k H : ℕ} {ι : Type}

def appendOwner (w : Fin k → Fin n) (l : ℕ) : Fin (k+l) → Fin (n+1) :=
  Fin.append (Fin.castSucc ∘ w) (fun _ => Fin.last n)

theorem append_mono (w : Fin k → Fin n) (hw : Monotone w) (l : ℕ) :
    Monotone (appendOwner w l) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [appendOwner,Fin.append_left,Fin.append_right,Function.comp_apply]
  · intro h
    exact Fin.castSucc_le_castSucc_iff.mpr (hw h)
  · exact fun _ => Fin.le_last _
  · intro h
    simp [Fin.le_def] at h
    omega
  · exact fun _ => le_rfl

theorem append_reads (x : Fin n → JetWord ι H) (y : JetWord ι H) (i : Fin (n+1)) :
    Reads (appendOwner (owner x) y.len) (Fin.append (labels x) y.label)
      (Fin.append (jets x) y.jet) i (finalWord x y i) := by
  unfold finalWord appendOwner
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    refine ⟨Fin.natAdd (size x),fun _ _ h => Nat.add_lt_add_left h _,by simp,by simp,by simp,?_⟩
    intro j
    induction j using Fin.addCases with
    | left j => simp
    | right j => exact fun _ => ⟨j,rfl⟩
  | cast i =>
    rw [Fin.snoc_castSucc]
    refine ⟨Fin.castAdd y.len ∘ place x i,fun _ _ h => ?_,by simp [owner_place],
      by simp [labels_place],by simp [jets_place],?_⟩
    · exact (show StrictMono (Fin.castAdd y.len : Fin (size x) → _) from
        fun _ _ h => h) (place_strict x i h)
    intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left,Function.comp_apply,Fin.castSucc_inj]
      intro hj
      obtain ⟨t,rfl⟩ := place_surj x hj
      exact ⟨t,rfl⟩
    | right j => simp [Ne.symm (Fin.castSucc_ne_last i)]

def appendPolynomial (Q : Jets (Fin k) H) (l : ℕ) :
    Jets (Fin l) H →ₗ[ℂ] Jets (Fin (k+l)) H :=
  (LinearMap.mulLeft ℂ (rename (Prod.map (Fin.castAdd l) id) Q)).comp
    (rename (Prod.map (Fin.natAdd k) id)).toLinearMap

theorem append_tensor (u : Fin k → MvPolynomial (Fin H) ℂ) (v : Fin l → MvPolynomial (Fin H) ℂ) :
    appendPolynomial (tensorJets u) l (tensorJets v) = tensorJets (Fin.append u v) := by
  simp only [appendPolynomial,LinearMap.comp_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,
    tensorJets,Fin.prod_univ_add,Fin.append_left,Fin.append_right,map_prod,rename_rename]
  rfl

theorem append_total (w : Fin k → Fin n) (Q : Jets (Fin k) H) (p : Fin H) (P : Jets (Fin l) H) :
    appendPolynomial Q l (total p * P) =
      atInput (appendOwner w l) (Fin.last n) p * appendPolynomial Q l P := by
  have he : rename (Prod.map (Fin.natAdd k) id) (total p : Jets (Fin l) H) =
      atInput (appendOwner w l) (Fin.last n) p := by
    simp [atInput,appendOwner,Fin.sum_univ_add,total]
  simp only [appendPolynomial,LinearMap.comp_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,
    map_mul,he,mul_left_comm]

end HTProof.Pairing.Operator.JetWord
end
