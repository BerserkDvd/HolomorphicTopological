module

public import HTProof.Universal.Graph
public import HTProof.Analysis.GrassmannIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Integration over the positions of a graph, and statement U1

Layer U of `SPEC.md`, sections 3.2 and 3.3. No field appears here.

The integral over the positions of a form on `GraphSpace` is a form on the space of Schwinger
times. It is Berezin integration over the differentials of the positions, in their order,
followed by the integral of the coefficients for the Lebesgue measure, with the factor `π^(-H)`
for every vertex which is the normalization of `dvol`.

The two halves of statement U1 are stated as the propositions `Graph.U1a` and `Graph.U1b`. They
are definitions of statements, not theorems: nothing in this file proves them. `Graph.U1a` is
proved in `HTProof.Universal.GraphClosed` and `Graph.U1b` in `HTProof.Universal.GraphTest`.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T : ℕ}

namespace GraphDir

/-- The differential of a coordinate of the position of the vertex `v`. -/
def pos (v : Fin n) (i : Fin H ⊕ₗ Fin T) : GraphDir n m H T := Sum.inlₗ (toLex (v, i))

/-- The differential `dt_e` of the Schwinger time of the edge `e`. -/
def time (e : Fin m) : GraphDir n m H T := Sum.inrₗ e

/-- The differentials of the positions, in their order: vertex by vertex, and for each vertex
the `dx̄^a` and then the `dx^ℝ_b`. -/
def posList : List (GraphDir n m H T) :=
  (List.finRange n).flatMap fun v =>
    (List.ofFn fun a : Fin H => pos v (Sum.inlₗ a))
      ++ List.ofFn fun b : Fin T => pos v (Sum.inrₗ b)

end GraphDir

open GraphDir in
/-- The differentials of the positions are listed in increasing order. -/
theorem posList_pairwise : (posList : List (GraphDir n m H T)).Pairwise (· < ·) := by
  unfold posList
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => ?_, (List.sortedLT_finRange n).pairwise.imp ?_⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_ofFn]
      exact fun i j h => Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inl h))
    · rw [List.pairwise_ofFn]
      exact fun i j h => Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inr h))
    · intro x hx y hy
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
      exact Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.sep _ _))
  · intro v w hvw x hx y hy
    simp only [List.mem_append, List.mem_ofFn] at hx hy
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      exact Sum.Lex.inl (Prod.Lex.left _ _ hvw)

/-- The part of an element in the differentials of the Schwinger times: the algebra map which
sends `dt_e` to the generator `e` and the differentials of the positions to zero. -/
noncomputable def timePart : Grassmann (GraphDir n m H T) →ₐ[ℂ] Grassmann (Fin m) :=
  ExteriorAlgebra.map
    (LinearMap.funLeft ℂ ℂ fun e : Fin m => (GraphDir.time e : GraphDir n m H T))

/-- The integral over the positions of a form on `GraphSpace`: a form on the space of Schwinger
times. -/
noncomputable def fibreIntegral (ω : Form (GraphSpace n m H T) (GraphDir n m H T)) :
    Form (Fin m → ℝ) (Fin m) := fun t =>
  ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ)
    • Grassmann.integral MeasureTheory.volume fun x : Fin n → Space H T =>
        timePart (Grassmann.berezin GraphDir.posList (ω (x, t)))

/-- The frame of the space of Schwinger times: `dt_e` goes with `∂/∂t_e`. -/
def timeFrame (m : ℕ) : Frame (Fin m → ℝ) (Fin m) where
  re e := Pi.single e 1
  im _ := 0

/-- Two vertices are joined by an edge, in either direction. -/
def Graph.Adj (G : Graph n m) (v w : Fin n) : Prop :=
  ∃ e, (G.src e = v ∧ G.tgt e = w) ∨ (G.src e = w ∧ G.tgt e = v)

/-- The graph is connected. -/
def Graph.Connected (G : Graph n m) : Prop :=
  ∀ v w, Relation.ReflTransGen G.Adj v w

/-- The form `ω_Γ(λ, z)` of `SPEC.md`, section 3.2, for a graph on `n + 1` vertices: the graph
integrand with the last vertex at the origin, integrated over the positions of the other
vertices. -/
noncomputable def Graph.omega (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) : Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (G.anchoredForm (T := T) lam z)

/-- Statement U1 of `SPEC.md` for plane-wave data: for a connected graph, the form
`ω_Γ(λ, z)` is closed where all Schwinger times are positive. -/
def Graph.U1a (G : Graph (n + 1) m) (H T : ℕ) : Prop :=
  G.Connected → ∀ (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (t : Fin m → ℝ),
    (∀ e, 0 < t e) → Form.d (timeFrame m) (G.omega T lam z) t = 0

/-- The odd generators of forms on the positions of `n` vertices. -/
abbrev PosDir (n H T : ℕ) : Type := Fin n ×ₗ (Fin H ⊕ₗ Fin T)

/-- The frame of the positions of `n` vertices. -/
noncomputable def posFrame (n H T : ℕ) : Frame (Fin n → Space H T) (PosDir n H T) where
  re j := Pi.single (ofLex j).1 ((frame H T).re (Sum.inlₗ (ofLex j).2)).1
  im j := Pi.single (ofLex j).1 ((frame H T).im (Sum.inlₗ (ofLex j).2)).1

/-- The differentials of the positions as generators of forms on `GraphSpace`. -/
noncomputable def posEmbed : Grassmann (PosDir n H T) →ₐ[ℂ] Grassmann (GraphDir n m H T) :=
  ExteriorAlgebra.map
    (LinearMap.pi fun j : GraphDir n m H T =>
      match ofLex j with
      | Sum.inl p => LinearMap.proj p
      | Sum.inr _ => 0)

/-- Test data of `SPEC.md`, section 3.2: a smooth form on the positions with all derivatives
bounded and with support where the position of some vertex lies in a compact set. The order of
differentiability is `(⊤ : ℕ∞)`, which is smooth; the top of `WithTop ℕ∞` would mean
analytic. -/
def IsTestData (a : Form (Fin n → Space H T) (PosDir n H T)) : Prop :=
  (∀ I, ContDiff ℝ (⊤ : ℕ∞) (Form.coeff I a))
    ∧ (∀ I (k : ℕ), ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (Form.coeff I a) x‖ ≤ C)
    ∧ ∃ (v₀ : Fin n) (K : Set (Space H T)), IsCompact K ∧ ∀ x, x v₀ ∉ K → a x = 0

/-- The form `Ω_Γ[a](z)` of `SPEC.md`, section 3.2: the test form on the positions times the
ordered product over the edges of the mixed propagators. -/
noncomputable def Graph.testForm (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) : Form (GraphSpace n m H T) (GraphDir n m H T) :=
  (fun p => posEmbed (a p.1))
    * (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod

/-- The form `w_Γ[a](z)` of `SPEC.md`, section 3.2: `Ω_Γ[a](z)` integrated over all the
positions. -/
noncomputable def Graph.w (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) : Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (G.testForm a z)

/-- Statement U1 of `SPEC.md` for test data: for a connected graph,
`d_t w_Γ[a] = (-1)^((H+T) n) w_Γ[𝐝a]` where all Schwinger times are positive. The sign written
`±` in `SPEC.md` is fixed here: each `dt_e` is moved past the `(H+T) n` differentials of the
positions. -/
def Graph.U1b (G : Graph n m) (H T : ℕ) : Prop :=
  G.Connected → ∀ (a : Form (Fin n → Space H T) (PosDir n H T)), IsTestData a →
    ∀ (z : Fin m → Fin H → ℂ) (t : Fin m → ℝ), (∀ e, 0 < t e) →
      Form.d (timeFrame m) (G.w a z) t
        = (-1 : ℂ) ^ ((H + T) * n) • G.w (Form.d (posFrame n H T) a) z t

/-- The list of the differentials of the positions has no repetition. -/
theorem posList_nodup : (GraphDir.posList : List (GraphDir n m H T)).Nodup := by
  unfold GraphDir.posList
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr ?_, List.nodup_ofFn.mpr ?_, ?_⟩
    · intro a a' h
      simpa [GraphDir.pos] using h
    · intro b b' h
      simpa [GraphDir.pos] using h
    · intro u hu w hw
      rw [List.mem_ofFn] at hu hw
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hw
      simp [GraphDir.pos]
  · refine List.Pairwise.imp ?_ (List.nodup_finRange n)
    intro v w hvw u hu hw
    simp only [List.mem_append, List.mem_ofFn] at hu hw
    rcases hu with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hw with ⟨a', h⟩ | ⟨b', h⟩ <;>
      simp [GraphDir.pos] at h <;> exact hvw (by tauto)

/-- A check of the definition of `fibreIntegral`: the integral over the positions of a function
of the positions times the ordered product of the differentials of the positions is the integral
of the function, with the normalization of `dvol`. -/
theorem fibreIntegral_smul_prod (g : (Fin n → Space H T) → ℂ) (t : Fin m → ℝ) :
    fibreIntegral (fun p : GraphSpace n m H T =>
        g p.1 • ((GraphDir.posList : List (GraphDir n m H T)).map Grassmann.θ).prod) t
      = (((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) * ∫ x, g x) • (1 : Grassmann (Fin m)) := by
  have h : (fun x : Fin n → Space H T => timePart (Grassmann.berezin GraphDir.posList
        (g x • ((GraphDir.posList : List (GraphDir n m H T)).map Grassmann.θ).prod)))
      = fun x => g x • (1 : Grassmann (Fin m)) := by
    funext x
    rw [map_smul, map_smul, Grassmann.berezin_prod_θ _ posList_nodup, map_one]
  simp only [fibreIntegral]
  rw [h, Grassmann.integral_smul_const, smul_smul]

end HTProof
