module

public import HTProof.Fields.ExteriorSigns
public import HTProof.Fields.SurvivorAmplitude

/-!
# Cutting a connected amplitude at a fixed proper block

Layer F, for F1 and D3. Sum first over the Laman matchings
inside the block. With this input fixed, sum ordinary connected
amplitudes of the surviving letters, dropping the vacuum. The
dimension of the exterior graph and the number of loops are free.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Graph TensorProduct
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {H T n l : ℕ} {w : Fin l → Fin (n+1)}
  (B : Finset (Fin (n+1)))

theorem sum_joined {A : Type} [AddCommMonoid A] (f : Matching w → A) :
    ∑ p, f p = ∑ x : Inside w B, ∑ y : Next B x.val, f (joined B x y) := by
  rw [sum_cut B]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Equiv.sum_comp (survivorEquiv B x.val) (fun b => f (glue B ⟨x,b⟩))).symm

namespace TestField

variable (φ : TestField odd H T σ J) (a : Fin l → ι) (s : Finset (Fin l)) (η : Edge l → ℂ)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) (P : Jets (Fin l) H) (L : ℝ)

def cutTerm (p : Matching w) : Response σ R :=
  if accepts (graph p) B H T (fun _ _ => True) ∧ 0 < (unused p).card then
    ((graph p).insertionSign B (H+T) * wickFactor s η p) •
      (φ.afterCollision (a ∘ freeLabel p) (freeOwner p) (graph p) B L (arrange p P) ⊗ₜ[ℂ]
        (h ^ loops (n+1) p.val.card * collect (count s w) t r Finset.univ))
  else 0

def survivingTerm (x : Inside w B) (y : Next B x.val) : Response σ R :=
  if (graph y).Connected ∧ 0 < (unused y).card then
    (firstFactor s η B x (H+T) * wickFactor (freeOdd x.val s) (freePair η x.val) y *
      exteriorCrossing B t (H+T)) •
      (φ.exteriorValue (a ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (graph y) L
        (arrange y (firstJet B x T P)) ⊗ₜ[ℂ]
          (h ^ loops (Bᶜ.card+1) y.val.card *
            (collect (count s w) t r Bᶜ *
              (h ^ loops B.card x.val.val.card * collect (count s w) t r B))))
  else 0

variable (hd : 0 < H+T) (hm : Monotone w) (hw : TotalParity (count s w) t (H+T))
  (hp : PairParity s η (H+T)) (hr : SuperCommutes t r) (hh : ∀ z, Commute h z)
include hd hm hw hp hr hh

theorem cutTerm_joined (x : Inside w B) (y : Next B x.val) :
    φ.cutTerm B a s η t r h P L (joined B x y) =
      if allowedFirst B x H T then φ.survivingTerm B a s η t r h P L x y else 0 := by
  have he : (accepts (graph (joined B x y)) B H T (fun _ _ => True) ∧
      0 < (unused (joined B x y)).card) ↔
      allowedFirst B x H T ∧ ((graph y).Connected ∧ 0 < (unused y).card) := by
    rw [joined_accepts B x y hd,final_count B x y,and_assoc]
  by_cases hx : allowedFirst B x H T
  · rw [ite_eq_left hx,survivingTerm,cutTerm]
    by_cases hy : (graph y).Connected ∧ 0 < (unused y).card
    · rw [ite_eq_left (he.mpr ⟨hx,hy⟩),ite_eq_left hy,
      φ.afterCollision_joined L B x y hx.1,joined_loops B x y hd hx hy.1,
        ← TensorProduct.tmul_smul,← TensorProduct.tmul_smul,
        ← mul_smul_comm,exterior_factor B x y s η t r hd hx hm hw hp hr]
      rw [← mul_smul_comm,← mul_smul_comm,← mul_smul_comm,pow_add]
      have hc := (hh (h ^ loops (Bᶜ.card+1) y.val.card)).pow_left
        (loops B.card x.val.val.card)
      have he := (hh (collect (count s w) t r Bᶜ)).pow_left (loops B.card x.val.val.card)
      rw [hc.eq,mul_assoc,← mul_assoc (h ^ loops B.card x.val.val.card),he.eq,mul_assoc,← mul_smul_comm]
    · rw [ite_eq_right (fun hh => hy (he.mp hh).2),ite_eq_right hy]
  · rw [ite_eq_right hx,cutTerm,ite_eq_right (fun hh => hx (he.mp hh).1)]

theorem cutTerm_sum :
    (∑ p : Matching w, φ.cutTerm B a s η t r h P L p) =
      ∑ x : Inside w B, if allowedFirst B x H T then
        ∑ y : Next B x.val, φ.survivingTerm B a s η t r h P L x y else 0 := by
  rw [sum_joined B]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [φ.cutTerm_joined B a s η t r h P L hd hm hw hp hr hh]
  by_cases hx : allowedFirst B x H T <;> simp [hx]

end TestField
end HTProof.Pairing
end
