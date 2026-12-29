module

public import HTProof.Fields.DefectDegree
public import HTProof.Fields.ExteriorSigns

/-!
# The coefficient of a matching as a product of two coefficients

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). Let `C` be a set of
vertices. A matching for which `C` is contracted in a first step consists of a matching `x` of the
letters at the vertices in `C`, and of a matching `y` of the letters which are left over. Together
they are `joined C x y`. The coefficient of this matching is the product of the coefficients of `x`
and `y`, up to signs (`factor`).

One of these signs is `geometricSign`, which depends only on the graph and on the planes of the
vertices. The other one is `exteriorCrossing`: the coefficients of the vertices outside `C` move
past the output of the first step. The parity of the output depends on whether one of the vertices
in `C` is on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul
open scoped Classical

variable {n m l d h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (D C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ)

/-- The coefficient of the matching `x` of the letters in `C`: the product of the pairings `η`, with
the Koszul sign for moving the pairs to the front. -/
def insideFactor := firstSign σ C x * ∏ e ∈ x.val.val, η e

/-- The product of the pairings of the joined matching is the product for `x` times the product for
`y`. -/
theorem pairs_split :
    (∏ e ∈ x.val.val, η e) * (∏ e ∈ y.val, freePair η x.val e) =
      ∏ e ∈ (joined C x y).val, η e := by
  let b := expand C x.val y
  have hd : Disjoint x.val.val b.val.val :=
    Finset.disjoint_left.mpr fun e hi ho => not_internal C b.val ho (x.prop e hi)
  have he : ∏ e ∈ b.val.val, η e = ∏ e ∈ y.val, freePair η x.val e := Finset.prod_map _ _ _
  rw [← he]
  exact (Finset.prod_union hd).symm

/-- The product of the pairings with its Koszul sign for the joined matching is the product of those
for `x` and `y`, up to the signs of `wick_cross`. The propagator has the parity `d-1`. -/
theorem wick_split (hw : Monotone w) (he : PairParity σ η d) :
    let E := (graph (joined C x y)).edgeSet C
    vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) * Pairing.shuffleSign (d-1) E Eᶜ =
      insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        interchange (∑ i ∈ Cᶜ, count σ w i) ((d-1)*E.card) := by
  dsimp only
  rw [insideFactor,wickFactor,wickFactor,
    mul_mul_mul_comm (firstSign σ C x),pairs_split C x y η,← survivor_signs σ C x y hw]
  by_cases hz : (∏ e ∈ (joined C x y).val, η e) = 0
  · simp [hz]
  have hh := wick_cross C _ (rank_parity σ η _ he hz) (rank_inside _ C)
  rw [mul_right_comm (nestedSigns _ _ _ _ _),hh]
  ring

variable (f u : Fin (n+1) → ℕ)

/-- The product of three signs: for moving the vertices in `C` behind the others, for moving the
edges in `C` in front of the other edges, and for moving the edges in `C` past the volume forms of
the vertices outside `C`. It depends on the graph and on the set `D` of the vertices on the defect.
The vertices have the parities of the dimensions of their planes, and the edges the parity `d-1` of
the propagator in the bulk. -/
def geometricSign (G : Graph (n+1) m) (h t r s : ℕ) :=
  vertexShuffle (width D h t r s) Cᶜ *
    Pairing.shuffleSign (h+r+(t+s)-1) (G.edgeSet C) (G.edgeSet C)ᶜ *
    interchange (∑ i ∈ Cᶜ, width D h t r s i) ((h+r+(t+s)-1)*(G.edgeSet C).card)

/-- Let `τ(Γ[C]) = 0`. The signs for moving the edges in `C` past the letters and the volume forms
of the vertices outside `C`, and for moving the coefficients of these vertices past the letters in
`C`, give together `exteriorCrossing`. -/
theorem crossing (G : Graph (n+1) m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0)
    (hp : Profile f u (width D h t r s)) :
    let M := (h+r+(t+s)-1)*(G.edgeSet C).card
    interchange (∑ i ∈ Cᶜ, f i) M * interchange (∑ i ∈ Cᶜ, width D h t r s i) M *
      interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, f i) = exteriorCrossing C u (rootDegree D C h t r s) := by
  intro M
  have hp' : interchange (∑ i ∈ Cᶜ, width D h t r s i) M =
      interchange (∑ i ∈ Cᶜ, f i) M * interchange (∑ i ∈ Cᶜ, u i) M := by
    unfold interchange
    rw [parity_mul (profile_sum f u _ Cᶜ hp).symm rfl,add_mul,pow_add]
  have hm : interchange (∑ i ∈ Cᶜ, u i) M =
      interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, f i) * exteriorCrossing C u (rootDegree D C h t r s) := by
    rw [exteriorCrossing,← interchange_add]
    exact parity_mul rfl (output_sign D C G hd ht hp).symm
  rw [hp',← mul_assoc,interchange_sq,one_mul,hm,mul_right_comm,interchange_sq,one_mul]

variable {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

/-- **The coefficient of the joined matching is the product of the two coefficients**, with the
signs `geometricSign` and `exteriorCrossing`. The induced graph on `C` has `τ = 0`. The product of
the coefficients of the vertices is the product for those outside `C` times the product for those in
`C`. -/
theorem factor (hw : Monotone w) (hp : Profile (count σ w) u (width D h t r s))
    (hr : SuperCommutes u c) (he : PairParity σ η (h+r+(t+s))) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D (graph (joined C x y)) C h t r s = 0) :
    (geometricSign D C (graph (joined C x y)) h t r s * wickFactor σ η (joined C x y)) •
      collect (count σ w) u c Finset.univ =
    (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
      exteriorCrossing C u (rootDegree D C h t r s)) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  rw [collect_profile _ _ _ _ C hp hr,smul_smul,geometricSign]
  congr 1
  let E := (graph (joined C x y)).edgeSet C
  let M := (h+r+(t+s)-1)*E.card
  let V := vertexShuffle (width D h t r s) Cᶜ
  calc
    _ = (V * V) * (vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) *
          Pairing.shuffleSign (h+r+(t+s)-1) E Eᶜ) *
        (interchange (∑ i ∈ Cᶜ, width D h t r s i) M *
          interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, count σ w i)) := by unfold V M E; ring
    _ = _ := by
      rw [vertexShuffle_sq,one_mul,wick_split C x y σ η hw he,
        mul_assoc (_ * wickFactor _ _ y),← mul_assoc (interchange _ M),crossing D C _ u _ hd ht hp]

end HTProof.Pairing.Defect
end
