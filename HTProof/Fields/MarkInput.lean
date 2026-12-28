module

public import HTProof.Fields.ResidualWords
public import HTProof.Fields.OrderedMark

/-!
# Inserting a single survivor into the ordinary word bracket

Layers F and D, statements F1 and D1. Move the odd parameter
past the actual field letters. An input carrying the resulting
coefficient has the same effect as the linear map on the marked
jet class tensored with that coefficient.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {j l n k H T : ℕ}

theorem Koszul.final_comp {A D : Type} (f : A → D) (v : Fin j → A) (p : A) :
    f ∘ finalWord v p = finalWord (f ∘ v) (f p) := by
  funext i
  refine Fin.lastCases ?_ (fun m => ?_) i <;> simp [finalWord]

namespace Operator

open JetWord

theorem JetWord.reads_count (odd : ι → Bool) {w : Fin l → Fin (n+1)}
    {a : Fin l → ι} {u : Fin l → MvPolynomial (Fin H) ℂ} {x : Fin (n+1) → JetWord ι H}
    (hr : ∀ i, Reads w a u i (x i)) :
    degree odd ∘ x = count (oddPlaces odd a) w := by
  funext i
  obtain ⟨f,hf,hw,ha,_,hs⟩ := hr i
  rw [Function.comp_apply,degree,count]
  refine Finset.card_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hf.injective h) ?_
  · intro j hj
    simpa [oddPlaces,hw,ha] using hj
  · intro j hj
    obtain ⟨k,rfl⟩ := hs j (Finset.mem_filter.mp hj).2
    exact ⟨k,by simpa [oddPlaces,hw,ha] using hj,rfl⟩

namespace PairingData

variable (G : PairingData ι H T) (hd : 0 < H+T) (h z : R)

def markInput (y : Fin j → JetWord ι H) (d : Fin j → ℕ) (c : Fin j → R)
    (x : JetWord ι H) (b : ℕ) (r : R) :=
  G.wordBracket hd (finalWord y x) (finalWord d (b+1))
    (finalWord c ((-1 : ℂ)^(degree G.odd x) • (z*r))) h

theorem markInput_smul (y : Fin j → JetWord ι H) (d : Fin j → ℕ) (c : Fin j → R)
    (x : JetWord ι H) (b : ℕ) (r : R) (s : ℂ) :
    G.markInput hd h z y d c x b (s • r) = s • G.markInput hd h z y d c x b r := by
  rw [markInput,markInput,wordBracket,wordBracket,gradedBracket,gradedBracket,
    LinearMap.comp_apply,LinearMap.comp_apply,final_comp,collect_final_any,
    collect_final_any,mul_smul_comm s,smul_comm _ s,mul_smul_comm s,smul_comm _ s,times_smul]

variable {w : Fin l → Fin (n+1)} (a : Fin l → ι) (t : Fin (n+1) → ℕ)
  (r : Fin (n+1) → R) {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner w hB)) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

def insertClass : JetClass (unused q).card H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  let f := count (oddPlaces G.odd a) w
  let e := Bᶜ.orderEmbOfFin rfl
  (LoopPolynomial.carry
    (G.gradedBracket (finalWord (f ∘ e) (H+T+1 + ∑ i ∈ B, t i))
      (finalWord (t ∘ e) 0) (finalWord (r ∘ e) 1)
      h (Tuple.monotone_sort (nextOwner q)) hd)).comp ((slot q G.odd a Q).rTensor R)

theorem markInput_class (x : Fin (n+1) → JetWord ι H) (u : Fin l → MvPolynomial (Fin H) ℂ)
    (hr : ∀ i, Reads w a u i (x i))
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (P : Jets (Fin (sectionSet w B).card) H)
    (hn : G.output (a ∘ sectionLabel w B) 1 q P ≠ 0)
    (p : 0 < (unused q).card) (v : Fin (unused q).card → MvPolynomial (Fin H) ℂ) (s : R) :
    let e := Bᶜ.orderEmbOfFin rfl
    let y := survivingWord (a ∘ sectionLabel w B ∘ freeLabel q) p v
    G.markInput hd h z (x ∘ e) (t ∘ e) (r ∘ e) y (∑ i ∈ B, t i) s =
      G.insertClass hd h a t r q (tensorJets (u ∘ sectionLabel w Bᶜ))
        (jetClass _ _ (tensorJets v) ⊗ₜ[ℂ] ((-1 : ℂ)^degree G.odd y • (z*s))) := by
  dsimp only
  have hs := reads_residual a u q v x hr p
  rw [markInput,← G.wordBracket_group hd h _ _ _ _ _ _ hs,reads_count G.odd hs,
    ← residual_tensor,insertClass,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LoopPolynomial.carry_tmul,slot_apply,gradedBracket,LinearMap.comp_apply,
    ← outerDegrees,G.outer_collect a t r hd q P _ hp hn,
    gradedBracket,LinearMap.comp_apply,times_product]
  rfl

end PairingData
end Operator
end HTProof.Pairing
end
