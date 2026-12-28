module

public import HTProof.Universal.DefectLimits
public import HTProof.Universal.DefectVanish

/-!
# Split graph integrals

Section 7, U6 and U8(a,b). Identify the confined vertices to one root
in the normal coordinates. Tangential positions are unchanged. Evaluate
both blocks at the same Schwinger times and multiply in the exterior
algebra, tangent first. This fixes the block order for these integrals.
The comparison to a single mixed Berezin integral, including its overall
orientation sign, is separate. Test data here are exterior products.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open Grassmann MeasureTheory Topology Filter

variable {n m h t r s k l : ℕ} (D : Finset (Fin n)) (G : Graph n m)

def Off : Prop := ∀ e, ¬ (G.src e ∈ D ∧ G.tgt e ∈ D)

/-- Every edge retains its index and its Schwinger parameter. -/
def pinned (ho : Off D G) : Graph (Dᶜ.card+1) m where
  src e := collapse D (G.src e)
  tgt e := collapse D (G.tgt e)
  src_ne_tgt e he := ((collapse_eq D).mp he).elim (G.src_ne_tgt e) (ho e)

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

theorem pinned_position (ho : Off D G) (x : Fin Dᶜ.card → Space r s) (e : Fin m) :
    (pinned D G ho).anchoredDiff x e =
      anchorPos _ r s x (collapse D (G.src e)) - anchorPos _ r s x (collapse D (G.tgt e)) := by
  rw [anchoredDiff_apply]
  rfl

theorem pinned_zero (x : Fin Dᶜ.card → Space r s) {v : Fin n} (hv : v ∈ D) :
    anchorPos _ r s x (collapse D v) = 0 := by
  rw [(collapse_last D _).mpr hv,anchorPos_last]

/-- The normal block is already anchored and needs only bounded
derivatives of its test data. -/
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

def omega (t s : ℕ) : TimeForm (m+1) :=
  fun x => G.omegaD t lam z q x * (pinned D G ho).omegaD s mu w u x

def density (t s : ℕ) (e : Fin (m+1)) (x : Times m) : ℂ :=
  coeff Finset.univ (θ e * omega ho lam mu z w q u t s (faceTimes e x))

include hg hd hr in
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

def component (a : Form (Fin n → Space h t) (PosDir n h t))
    (b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s))
    (K : Finset (Fin (m+1))) (x : Times (m+1)) : ℂ :=
  coeff K (G.wD a q x * (pinned D G ho).wA b u x)

def amplitude (a : Form (Fin n → Space h t) (PosDir n h t))
    (b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s)) (L : ℝ) : ℂ :=
  ∫ x in cube (m+1) L, component ho q u a b Finset.univ x

include hg hd hr ha hb

theorem bound (K : Finset (Fin (m+1))) {L : ℝ} (hL : 0 < L) :
    Majorized (fun x => component ho q u a b K (L • x)) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  simp only [component,G.wD_eq_wA]
  exact wedge (scaled_test (pin v) (hg.lift_append_pin v) (fun _ => one_pos) hv q hL)
    (normal_control (connected D G ho hg hd) hb u hL) hr K

theorem absolute (K : Finset (Fin (m+1))) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (component ho q u a b K) (cube (m+1) L) volume :=
  integrable hL (bound ho hg hd hr ha hb q u K hL)

theorem u8a {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∫ x in Set.Icc (fun _ => ε) (fun _ => L),
        component ho q u a b Finset.univ x) (𝓝[>] 0)
      (𝓝 (amplitude ho q u a b L)) :=
  cutoff (f := component ho q u a b Finset.univ) hL (bound ho hg hd hr ha hb q u _ hL)

theorem small_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖amplitude ho q u a b L‖ ≤ C * Real.sqrt L := by
  have hx := bound ho hg hd hr ha hb q u Finset.univ (L := 1) one_pos
  simp only [one_smul] at hx
  exact hx.small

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
