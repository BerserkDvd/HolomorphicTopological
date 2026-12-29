module

public import HTProof.Universal.DefectSurfaceEdges

/-!
# One notation for the integral of a graph and for its upper faces

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral of a graph over
the cube `(0,L]` of its times (`graphValue`) and the integral over the upper faces `t_e = L` of this
cube (`surface`) satisfy the same rules. Both are values of one function `graphIntegral`. The type
of the scale says which one is meant (`Weights`): for a real number `L` it is `graphValue`, and for
an element of the type `Upper` it is `surface`.

The rules are those of statement U4: for permutations of the derivatives in the shifts, of the edges
and of the vertices, for the reversal of edges, and for a derivative in the position of a vertex
(`graphIntegral_vertex`). In addition the function is linear in the test form.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

/-- A type of scales for `graphIntegral`. -/
class Weights (Λ : Type) [LT Λ] [OfNat Λ 0] where
  /-- The scale as a real number. -/
  radius : Λ → ℝ
  /-- Whether the integral over the upper faces is meant. -/
  face : Λ → Bool
  /-- Positive scales are positive numbers. -/
  pos : ∀ {L}, 0 < L → 0 < radius L

instance : Weights ℝ := ⟨id,fun _ => false,fun a => a⟩

/-- The scales for the integral over the upper faces of the cube of the times. -/
structure Upper where
  /-- The scale as a real number. -/
  radius : ℝ

instance : OfNat Upper 0 := ⟨⟨0⟩⟩
instance : LT Upper := ⟨fun x y => x.radius < y.radius⟩
instance : Weights Upper := ⟨Upper.radius,fun _ => true,fun a => a⟩

variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Weights Λ]
variable (D : Finset (Fin n)) (G : Graph n m) (a : TestForm n (h+r) (t+s))
  (q : Fin k → Fin m × Fin (h+r)) (L : Λ)

/-- The integral of a graph over the cube `(0,L]` of its times or over the upper faces of this cube,
depending on the type of the scale `L`. -/
def graphIntegral (D : Finset (Fin n)) (G : Graph n m) (q : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (L : Λ) : ℂ :=
  if Weights.face L then surface D G q a (Weights.radius L)
  else graphValue D G q a (Weights.radius L)

/-- The integral does not depend on the order of the derivatives in the shifts. -/
theorem graphIntegral_perm {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v) (L : Λ) :
    graphIntegral D G u.get a L = graphIntegral D G v.get a L := by
  simp only [graphIntegral,surface_perm D G a hu,graphValue_perm D G a hu]

/-- A permutation `σ` of the edges multiplies the integral by `sgn(σ)^(d+1)`, with `d = h+r+t+s`. -/
theorem graphIntegral_permEdges (σ : Equiv.Perm (Fin m)) :
    graphIntegral D (G.permEdges σ) q a L =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        graphIntegral D G (Prod.map σ id ∘ q) a L := by
  unfold graphIntegral
  split
  · exact surface_permEdges _ _ _ _ _ _
  · exact graphValue_permEdges _ _ _ _ _ _

/-- Reversing the edges in `S` multiplies the integral by `(-1)^(d |S|)`, with `d = h+r+t+s`, and by
`-1` for each derivative in the shift of an edge in `S`. -/
theorem graphIntegral_orient (S : Finset (Fin m)) :
    graphIntegral D (G.orient S) q a L =
      (Graph.orientation S (h+r+(t+s)) * reflectWord S q) * graphIntegral D G q a L := by
  unfold graphIntegral
  split
  · exact surface_orient _ _ _ _ _ _
  · exact graphValue_orient _ _ _ _ _ _

/-- The integral is homogeneous in the test form. -/
theorem graphIntegral_scale (c : ℂ) : graphIntegral D G q (c • a) L = c * graphIntegral D G q a L := by
  unfold graphIntegral
  split
  · exact surface_scale _ _ _ _ _ _
  · exact graphValue_scale _ _ _ _ _ _

/-- A permutation `π` of the vertices of the graph and of the test form, which maps the vertices `D`
on the defect to `E`, multiplies the integral by `(-1)^N`, with `N = vertexInv D π`. -/
theorem graphIntegral_vertices (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (he : ∀ i, π i ∈ E ↔ i ∈ D) (A : Graph n m) (a : TestForm n (h+r) (t+s))
    (q : Fin k → Fin m × Fin (h+r)) (L : Λ) :
    graphIntegral E (A.permVertices π) q (permForm π a) L =
      (-1 : ℂ)^vertexInv D π h t r s * graphIntegral D A q a L := by
  unfold graphIntegral
  split
  · exact surface_vertices D E π he _ _ _ _
  · exact graphValue_vertices D E π he _ _ _ _

/-- The integral is additive in the test form, for a connected graph with an edge and a vertex on
the defect. -/
theorem graphIntegral_sum {ι : Type} (S : Finset ι) (a : ι → TestForm n (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty)
    (hc : 0 < r+s) (u : Fin k → Fin m × Fin (h+r)) {L : Λ} (hL : 0 < L) :
    graphIntegral D G u (∑ i ∈ S, a i) L = ∑ i ∈ S, graphIntegral D G u (a i) L := by
  unfold graphIntegral
  split
  · simp only [surface_sum D G S a ha hg hm hd hc u (Weights.pos hL)]
  · simp only [graphValue_sum D G S a ha hg hm hd hc u (Weights.pos hL)]

/-- **U4(b) for the integral** of a connected graph with an edge and a vertex on the defect: the
integral with the derivative of the test form in an allowed direction `j` of the position of `v` is
minus the signed sum of the integrals with one more derivative in the shift of an edge at `v`. -/
theorem graphIntegral_vertex (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))
    (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (hc : 0 < r+s)
    (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
    {L : Λ} (hL : 0 < L) :
    graphIntegral D G q.get (partialJet id [(v,j)] a) L =
      ∑ e, -(G.lift.incidence e v : ℂ) * graphIntegral D G ((e,j)::q).get a L := by
  unfold graphIntegral
  split
  · simp only [surface_vertex D G q a hg hm hd hc ha v j hv (Weights.pos hL)]
  · simp only [graphValue_vertex D G q a hg hm hd hc ha v j hv (Weights.pos hL)]

end HTProof.Graph.Defect
end
