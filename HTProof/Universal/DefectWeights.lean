module

public import HTProof.Universal.DefectSurfaceEdges

/-!
# Common identities for the volume and its upper faces

Section 7, U8(d). Both graph measures satisfy the same relations
under exchange of edges and vertices and total differentiation.
Expose the choice through the type of the radius, so that the
slot descent argument applies unchanged to both.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

class Weights (Λ : Type) [LT Λ] [OfNat Λ 0] where
  radius : Λ → ℝ
  face : Λ → Bool
  pos : ∀ {L}, 0 < L → 0 < radius L

instance : Weights ℝ := ⟨id,fun _ => false,fun a => a⟩

structure Upper where
  radius : ℝ

instance : OfNat Upper 0 := ⟨⟨0⟩⟩
instance : LT Upper := ⟨fun x y => x.radius < y.radius⟩
instance : Weights Upper := ⟨Upper.radius,fun _ => true,fun a => a⟩

variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Weights Λ]
variable (D : Finset (Fin n)) (G : Graph n m) (a : TestForm n (h+r) (t+s))
  (q : Fin k → Fin m × Fin (h+r)) (L : Λ)

def graphIntegral (D : Finset (Fin n)) (G : Graph n m) (q : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (L : Λ) : ℂ :=
  if Weights.face L then surface D G q a (Weights.radius L)
  else graphValue D G q a (Weights.radius L)

theorem graphIntegral_perm {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v) (L : Λ) :
    graphIntegral D G u.get a L = graphIntegral D G v.get a L := by
  simp only [graphIntegral,surface_perm D G a hu,graphValue_perm D G a hu]

theorem graphIntegral_permEdges (σ : Equiv.Perm (Fin m)) :
    graphIntegral D (G.permEdges σ) q a L =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (h+r+(t+s)+1) *
        graphIntegral D G (Prod.map σ id ∘ q) a L := by
  unfold graphIntegral
  split
  · exact surface_permEdges _ _ _ _ _ _
  · exact graphValue_permEdges _ _ _ _ _ _

theorem graphIntegral_orient (S : Finset (Fin m)) :
    graphIntegral D (G.orient S) q a L =
      (Graph.orientation S (h+r+(t+s)) * reflectWord S q) * graphIntegral D G q a L := by
  unfold graphIntegral
  split
  · exact surface_orient _ _ _ _ _ _
  · exact graphValue_orient _ _ _ _ _ _

theorem graphIntegral_scale (c : ℂ) : graphIntegral D G q (c • a) L = c * graphIntegral D G q a L := by
  unfold graphIntegral
  split
  · exact surface_scale _ _ _ _ _ _
  · exact graphValue_scale _ _ _ _ _ _

theorem graphIntegral_vertices (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (he : ∀ i, π i ∈ E ↔ i ∈ D) (A : Graph n m) (a : TestForm n (h+r) (t+s))
    (q : Fin k → Fin m × Fin (h+r)) (L : Λ) :
    graphIntegral E (A.permVertices π) q (permForm π a) L =
      (-1 : ℂ)^vertexInv D π h t r s * graphIntegral D A q a L := by
  unfold graphIntegral
  split
  · exact surface_vertices D E π he _ _ _ _
  · exact graphValue_vertices D E π he _ _ _ _

theorem graphIntegral_sum {ι : Type} (S : Finset ι) (a : ι → TestForm n (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty)
    (hc : 0 < r+s) (u : Fin k → Fin m × Fin (h+r)) {L : Λ} (hL : 0 < L) :
    graphIntegral D G u (∑ i ∈ S, a i) L = ∑ i ∈ S, graphIntegral D G u (a i) L := by
  unfold graphIntegral
  split
  · simp only [surface_sum D G S a ha hg hm hd hc u (Weights.pos hL)]
  · simp only [graphValue_sum D G S a ha hg hm hd hc u (Weights.pos hL)]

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
