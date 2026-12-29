module

public import HTProof.Universal.DefectLimits
public import HTProof.Universal.DefectVanish
public import HTProof.Universal.GraphContract
public import HTProof.Universal.GraphTestLift

/-!
# Products of integrals along the defect and normal to it

Layer U, for statements U6 and U8(a,b) of `SPEC.md` with a defect (section 7). The defect is
`ℂ^h × ℝ^t` in the bulk `ℂ^(h+r) × ℝ^(t+s)`, the vertices in `D` lie on the defect, and no edge
joins two of them (`Off`). In the directions along the defect all vertices move. In the normal
directions the vertices in `D` are at zero, and one has the graph `pinned D G ho`, in which they are
identified to one vertex. Both graphs have the same edges with the same Schwinger times. The
integrands of this file are products of a form of `G` for the directions along the defect and a form
of `pinned D G ho` for the normal directions. The integrals converge if the two graphs satisfy the
condition `Rank`.

* `u6`: for plane waves the form `omega` on the space of times is integrable modulo scaling. Its
  integral is `weight`.
* `u8a`: for a test form `a` along the defect and a form `b` in the normal directions, the integral
  over the times between `ε` and `L` converges for `ε → 0` to the absolutely convergent integral
  `amplitude`.
* `u8b`, `small_bound`: for `L ≤ 1` the absolute value of this integral is at most a constant times
  `√L`, so the integral tends to zero for `L → 0`.

Test forms which are not products are treated in `DefectMixed.lean` and `DefectTest.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open Grassmann MeasureTheory Topology Filter

variable {n m h t r s k l : ℕ} (D : Finset (Fin n)) (G : Graph n m)

/-- No edge joins two vertices on the defect. -/
def Off : Prop := ∀ e, ¬ (G.src e ∈ D ∧ G.tgt e ∈ D)

/-- The graph in which all vertices on the defect are identified to one vertex, the last one. The
edges and their order are those of `G`. -/
def pinned (ho : Off D G) : Graph (Dᶜ.card+1) m where
  src e := collapse D (G.src e)
  tgt e := collapse D (G.tgt e)
  src_ne_tgt e he := ((collapse_eq D).mp he).elim (G.src_ne_tgt e) (ho e)

/-- If `G` is connected and has a vertex on the defect, the graph with these vertices identified is
connected. -/
theorem connected (ho : Off D G) (hg : G.Connected) (hd : D.Nonempty) :
    (pinned D G ho).Connected := by
  intro i j
  obtain ⟨v,rfl⟩ := collapse_surjective D hd i
  obtain ⟨w,rfl⟩ := collapse_surjective D hd j
  have h := hg v w
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,he⟩ := h
    refine ih.tail ⟨e,?_⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pinned]

/-- In the graph with the vertices on the defect identified, the difference of the positions along
an edge is the difference of the normal positions of its two ends in `G`. -/
theorem pinned_position (ho : Off D G) (x : Fin Dᶜ.card → Space r s) (e : Fin m) :
    (pinned D G ho).anchoredDiff x e =
      anchorPos _ r s x (collapse D (G.src e)) - anchorPos _ r s x (collapse D (G.tgt e)) := by
  rw [anchoredDiff_apply]
  rfl

/-- The normal position of a vertex on the defect is zero. -/
theorem pinned_zero (x : Fin Dᶜ.card → Space r s) {v : Fin n} (hv : v ∈ D) :
    anchorPos _ r s x (collapse D v) = 0 := by
  rw [(collapse_last D _).mpr hv,anchorPos_last]

/-- For a connected graph `B` whose last vertex is at zero the integrals over the other positions,
at the times `L t`, satisfy the bounds for small times of `Controlled`. The coefficients of the test
form `b` need only have bounded derivatives. -/
theorem normal_control {p : ℕ} {B : Graph (p+1) (m+1)} (hb : B.Connected)
    {b : Form (Fin p → Space r s) (PosDir p r s)}
    (hB : ∀ I, Enveloped 1 (Form.coeff I b)) (u : Fin l → Fin (m+1) × Fin r)
    {L : ℝ} (hL : 0 < L) : Controlled B (r+s) (fun x => B.wA b u (L • x)) := by
  let A : Graph (p+1) 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  have hba : (B.append A).Connected := by
    intro v w
    refine Relation.ReflTransGen.mono ?_ v w (hb v w)
    rintro v w ⟨e,he⟩
    exact ⟨Fin.castAdd 0 e,by rw [append_src_left,append_tgt_left]; exact he⟩
  refine scaled_test A hba (τ := fun _ => 1) (fun _ => one_pos) ?_ u hL
  intro I
  simp only [quad,Finset.univ_eq_empty,Finset.sum_empty,neg_zero,Real.exp_zero]
  exact hB I

section Projective

variable {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)} (ho : Off D G)
  (hg : G.Connected) (hd : D.Nonempty) (hr : Rank G (pinned D G ho) (h+t) (r+s))
  (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
  (z : Fin (m+1) → Fin h → ℂ) (w : Fin (m+1) → Fin r → ℂ)
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin (m+1) × Fin r)

/-- The form on the space of times for plane waves: the form of `G` in the directions along the
defect times the form of `pinned D G ho` in the normal directions. The momenta are `lam` and `mu`,
the shifts are `z` and `w`, and the words `q` and `u` are the derivatives in the shifts. -/
def omega (t s : ℕ) : TimeForm (m+1) :=
  fun x => G.omegaD t lam z q x * (pinned D G ho).omegaD s mu w u x

/-- The density of `omega` on the face of the unit cube where the edge `e` has the time one. -/
def density (t s : ℕ) (e : Fin (m+1)) (x : Times m) : ℂ :=
  coeff Finset.univ (θ e * omega ho lam mu z w q u t s (faceTimes e x))

include hg hd hr in
/-- **U6 for a product.** The density is integrable over every face of the unit cube. -/
theorem u6 (e : Fin (m+1)) :
    IntegrableOn (density ho lam mu z w q u t s e) (timeCube m) volume := by
  have ha := wedge (plane (T := t) hg lam z q)
    (plane (T := s) (connected D G ho hg hd) mu w u) hr (Finset.univ.erase e)
  unfold density
  conv =>
    arg 1
    ext x
    rw [coeff_univ_θ_mul]
  exact (ha.face e).const_mul _

/-- The integral of `omega` over the times modulo scaling, as a sum over the faces of the unit
cube. -/
def weight (t s : ℕ) : ℂ :=
  ∑ e, ∫ x in timeCube m, density ho lam mu z w q u t s e x

end Projective

section Positive

variable {D : Finset (Fin n)} {G : Graph n (m+1)} (ho : Off D G)
  (hg : G.Connected) (hd : D.Nonempty) (hr : Rank G.lift (pinned D G ho) (h+t) (r+s))
  {a : Form (Fin n → Space h t) (PosDir n h t)}
  {b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s)}
  (ha : IsTestData a) (hb : ∀ I, Enveloped 1 (Form.coeff I b))
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin (m+1) × Fin r)

/-- The coefficient of `dt_K` in the integral over the positions, as a function of the times, for a
form `a` along the defect and a form `b` in the normal directions. -/
def component (a : Form (Fin n → Space h t) (PosDir n h t))
    (b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s))
    (K : Finset (Fin (m+1))) (x : Times (m+1)) : ℂ :=
  coeff K (G.wD a q x * (pinned D G ho).wA b u x)

/-- The integral of the component with the differentials of all times over the times in `(0, L]`. -/
def amplitude (a : Form (Fin n → Space h t) (PosDir n h t))
    (b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s)) (L : ℝ) : ℂ :=
  ∫ x in cube (m+1) L, component ho q u a b Finset.univ x

include hg hd hr ha hb

/-- The integral over the positions at the times `L t` has the bound `Majorized`, which makes it
integrable over the times. -/
theorem bound (K : Finset (Fin (m+1))) {L : ℝ} (hL : 0 < L) :
    Majorized (fun x => component ho q u a b K (L • x)) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  simp only [component,G.wD_eq_wA]
  exact wedge (scaled_test (pin v) (hg.lift_append_pin v) (fun _ => one_pos) hv q hL)
    (normal_control (connected D G ho hg hd) hb u hL) hr K

/-- The integral of a component over the times in `(0, L]` converges absolutely. -/
theorem absolute (K : Finset (Fin (m+1))) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (component ho q u a b K) (cube (m+1) L) volume :=
  integrable hL (bound ho hg hd hr ha hb q u K hL)

/-- **U8(a) for a product.** The integral over the times between `ε` and `L` converges for
`ε → 0`. -/
theorem u8a {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∫ x in Set.Icc (fun _ => ε) (fun _ => L),
        component ho q u a b Finset.univ x) (𝓝[>] 0)
      (𝓝 (amplitude ho q u a b L)) :=
  cutoff (f := component ho q u a b Finset.univ) hL (bound ho hg hd hr ha hb q u _ hL)

/-- For `L ≤ 1` the absolute value of the integral `amplitude` is at most a constant times `√L`. -/
theorem small_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖amplitude ho q u a b L‖ ≤ C * Real.sqrt L := by
  have hx := bound ho hg hd hr ha hb q u Finset.univ (L := 1) one_pos
  simp only [one_smul] at hx
  exact hx.small

/-- **U8(b) for a product.** The integral `amplitude` tends to zero for `L → 0`. -/
theorem u8b : Tendsto (amplitude ho q u a b) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := small_bound ho hg hd hr ha hb q u
  have hc : Tendsto (fun L => C * Real.sqrt L) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using! ((continuous_const.mul Real.continuous_sqrt :
      Continuous (fun L => C * Real.sqrt L)).continuousWithinAt
        (x := 0) (s := Set.Ioi (0 : ℝ))).tendsto
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with L hL
  exact h L hL.1 hL.2

end Positive
end HTProof.Graph.Defect
end
