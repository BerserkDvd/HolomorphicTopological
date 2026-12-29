module

public import HTProof.Fields.IntrinsicCutParity
public import HTProof.Fields.IntrinsicWickSplit

/-!
# The Wick factor of a matching which is cut into two

Layer F, for statement D8 of `SPEC.md`, section 7. A set `C` of vertices cuts a matching into the
inner matching `x` of the pairs with both letters at vertices in `C`, and the outer matching `y` of
the other pairs. The whole matching is `joined C x y`. The Wick factor of a matching is the product
of the scalars of its pairs and of the Koszul sign for moving the pairs to the front.

* `geometricSign` is the sign for the change of the order of the vertices and edges of the graph
  when `C` is contracted.
* `factor`: if `τ = 0` for `C`, then `geometricSign`, the Wick factor of the whole matching and the
  product of the coefficients of all words are together the product of the Wick factors of `x` and
  `y`, of the sign `exteriorCrossing`, and of the products of the coefficients at the vertices
  outside `C` and in `C`.

The edges can have two different dimensions here, since the graph has bulk edges and defect edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator
open Graph.Defect.Intrinsic
open scoped Classical
variable {n m l d h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (D C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ)

variable (f u : Fin (n+1) → ℕ)

/-- The sign for the order of the vertices and edges of a graph when `C` is contracted: the vertices
outside `C` are moved in front of those in `C`, the edges in `C` in front of the other edges, and
then these vertices and these edges are interchanged. -/
def geometricSign (G : Graph (n+1) m) (F : Finset (Fin m)) (h t r s : ℕ) :=
  vertexShuffle (width D h t r s) Cᶜ *
    wickShuffle G F C h t r s *
    interchange (∑ i ∈ Cᶜ, width D h t r s i) (∑ i ∈ G.edgeSet C, suspended F h t r s i)

/-- For `τ = 0` the interchange signs of the letters, the dimensions and the coefficients combine to
`exteriorCrossing`. This is the sign for moving the coefficients of the words outside `C` past the
letters which remain from `C`. -/
theorem crossing (G : Graph (n+1) m) (F : Finset (Fin m))
    (ht : Graph.Defect.Intrinsic.tau D G F C h t r s = 0)
    (hp : Profile f u (width D h t r s)) :
    let M := ∑ i ∈ G.edgeSet C, suspended F h t r s i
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
    exact parity_mul rfl (output_sign D C G F ht hp).symm
  rw [hp',← mul_assoc,interchange_sq,one_mul,hm,mul_right_comm,interchange_sq,one_mul]

variable {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

/-- **The Wick factor and the coefficients of a matching which is cut at a set `C` with `τ = 0`.**
Up to `geometricSign` and `exteriorCrossing` they are the products of those of the inner matching
`x` and of the outer matching `y`. -/
theorem factor (F : Finset (Fin (joined C x y).val.card)) (hw : Monotone w)
    (hp : Profile (count σ w) u (width D h t r s))
    (hr : SuperCommutes u c)
    (he : (∏ e ∈ (joined C x y).val, η e) ≠ 0 → ∀ i : Fin (joined C x y).val.card,
      (-1 : ℂ)^(count σ (rankOf (joined C x y)) i.castSucc) = (-1 : ℂ)^(suspended F h t r s i))
    (ht : Graph.Defect.Intrinsic.tau D (graph (joined C x y)) F C h t r s = 0) :
    (geometricSign D C (graph (joined C x y)) F h t r s * wickFactor σ η (joined C x y)) •
      collect (count σ w) u c Finset.univ =
    (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
      exteriorCrossing C u (rootDegree D C h t r s)) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  rw [collect_profile _ _ _ _ C hp hr,smul_smul,geometricSign]
  congr 1
  let E := (graph (joined C x y)).edgeSet C
  let M := ∑ i ∈ E, suspended F h t r s i
  let V := vertexShuffle (width D h t r s) Cᶜ
  calc
    _ = (V * V) * (vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) *
          (-1 : ℂ)^Graph.Defect.Intrinsic.crossings E (suspended F h t r s) (List.finRange _)) *
        (interchange (∑ i ∈ Cᶜ, width D h t r s i) M *
          interchange (∑ i ∈ Cᶜ, u i) (∑ i ∈ C, count σ w i)) := by unfold V M E wickShuffle suspended; ring
    _ = _ := by
      rw [vertexShuffle_sq,one_mul,wick_split C x y σ η hw he,
        mul_assoc (_ * wickFactor _ _ y),← mul_assoc (interchange _ M),crossing D C _ u _ F ht hp]

end HTProof.Pairing.Defect.Intrinsic
end
