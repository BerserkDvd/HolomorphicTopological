module

public import HTProof.Fields.SurvivorComposition
public import HTProof.Fields.MarkedCoefficient

/-!
# The sign at a marked vertex with exterior amplitude

Layer F, for F1 and D3. For an exterior W rather than an exterior
bracket, the exterior diagonal sign cancels. What remains is the
crossing of the exterior coefficients past the inner output.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {l n H T : ℕ} {w : Fin l → Fin (n+1)}
  (B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)

theorem joined_accepts (hd : 0 < H+T) :
    accepts (graph (joined B x y)) B H T (fun _ _ => True) ↔
      allowedFirst B x H T ∧ (graph y).Connected := by
  rw [accepts_cut B hd,joined_cut,acceptsPair,allowedFirst]
  dsimp only
  rw [expand_graph B x.val y (fun _ F => F.Connected),and_true,and_assoc]

theorem joined_loops (hd : 0 < H+T) (hx : allowedFirst B x H T) (hy : (graph y).Connected) :
    loops (n+1) (joined B x y).val.card =
      loops B.card x.val.val.card + loops (Bᶜ.card+1) y.val.card := by
  have h := (joined_accepts B x y hd).mpr ⟨hx,hy⟩
  have hc : B.Nonempty := by
    obtain ⟨e,he⟩ := hx.1
    exact ⟨_,(x.prop e he).1⟩
  rw [inner_count B x y,outer_count B x y]
  exact loops_cut _ _ (h.2.2.1.connected hd (Finset.card_pos.mpr h.2.1))
    ((graph (joined B x y)).connected_contract B h.1 hc)

def exteriorCrossing (t : Fin (n+1) → ℕ) (d : ℕ) :=
  interchange (∑ i ∈ Bᶜ, t i) (d+1 + ∑ i ∈ B, t i)

variable (s : Finset (Fin l)) (η : Edge l → ℂ) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)

theorem exterior_factor (hd : 0 < H+T) (hx : allowedFirst B x H T) (hm : Monotone w)
    (hw : TotalParity (count s w) t (H+T)) (hp : PairParity s η (H+T))
    (hr : SuperCommutes t r) :
    ((graph (joined B x y)).insertionSign B (H+T) * wickFactor s η (joined B x y)) •
      collect (count s w) t r Finset.univ =
    (firstFactor s η B x (H+T) * wickFactor (freeOdd x.val s) (freePair η x.val) y *
      exteriorCrossing B t (H+T)) •
        (collect (count s w) t r Bᶜ * collect (count s w) t r B) := by
  have hc : B.Nonempty := by
    obtain ⟨e,he⟩ := hx.1
    exact ⟨_,(x.prop e he).1⟩
  have he := mixedFactor s t B η x (expand B x.val y) hd hw hp hx.2
  rw [survivor_factor s η B x y hm,← show joined B x y = glue B ⟨x,expand B x.val y⟩ from rfl] at he
  rw [show (graph (joined B x y)).insertionSign B (H+T) =
      blockSign (graph (joined B x y)) B (H+T) from field_sign _ _ hc hd,← he,
    mul_comm (coefficientSign _ _ _ _ _),mul_smul,collect_marked s w t r B hw hr,smul_smul]
  congr 1
  have hθ : thetaSign s w B * thetaSign s w B = 1 := negOne_sq _
  have hδ : diagonal (H+T) (Bᶜ.card+1) * diagonal (H+T) (Bᶜ.card+1) = 1 := negOne_sq _
  have he' : markedCoefficientSign t B (H+T) =
      diagonal (H+T) (Bᶜ.card+1) * exteriorCrossing B t (H+T) := by
    rw [markedCoefficientSign,diagonal,Nat.add_sub_cancel,← mul_assoc (H+T) (H+T),square_sign]
    rfl
  rw [he']
  generalize thetaSign s w B = z, diagonal (H+T) (Bᶜ.card+1) = d at *
  linear_combination
    (firstFactor s η B x (H+T) * wickFactor (freeOdd x.val s) (freePair η x.val) y *
      exteriorCrossing B t (H+T)) * (d^2 * hθ + hδ)

end HTProof.Pairing
end
