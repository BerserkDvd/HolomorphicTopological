module

public import HTProof.Universal.DefectKernel
public import HTProof.Universal.DefectSmooth

/-!
# Gaussian decay in the positions outside a set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `G` and `v` a vertex. The list `view` consists of the position of `v` and of the relative
positions of the ends of all edges which are not in the induced graph `G[C]`. The function `energy`
is the square of its norm.

* `view_bound`: at fixed positive times, a Gaussian in the position of `v` times the Gaussian
  factors of the propagators outside `G[C]` is at most `exp (-c * energy)`, with a constant `c > 0`.
  This holds for every vertex `v`.
* `weights_test`: all derivatives of the product of these factors are bounded by multiples of its
  modulus times `exp (c * energy)`, for every `c > 0`.

In `DefectExteriorTest.lean` these bounds are applied to a test form with compact support in the
position of `v`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (C : Finset (Fin n)) (v : Fin n)

/-- The relative position of the ends of the edge `e`, as a linear function of the positions. -/
def delta (H T : ℕ) (e : Fin m) : Positions n H T →L[ℝ] Space H T :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.src e) - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.tgt e)

/-- The position of the vertex `v` together with the relative positions of the ends of all edges
outside the induced graph `G[C]`. -/
def view (H T : ℕ) : Positions n H T →L[ℝ] (Option ↥(G.edgeSet C)ᶜ → Space H T) :=
  ContinuousLinearMap.pi fun i => i.elim (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v) (fun e => delta G H T e)

/-- The square of the norm of `view`. -/
def energy (x : Positions n H T) := ‖view G C v H T x‖^2

/-- The edges which are not in the induced graph `G[C]`, in their order. -/
def spectatorsList := (List.finRange m).filter fun i => i ∉ G.edgeSet C

/-- The list `spectatorsList` contains exactly the edges outside `G[C]`. -/
theorem mem_spectators (e : Fin m) : e ∈ spectatorsList G C ↔ e ∉ G.edgeSet C := by
  simp [spectatorsList]

/-- The square of the norm of the relative position of the ends of an edge outside `G[C]` is at most
`energy`. This is the condition of the structure `Energy`. -/
theorem edge_energy {e : Fin m} (he : e ∉ G.edgeSet C) {a : ℝ} (ha : 0 < a) :
    Energy (energy G C v) (delta G H T e) a := by
  refine ⟨ha,fun _ => sq_nonneg _,fun x => ?_⟩
  rw [one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (view G C v H T x)
    (some ⟨e,Finset.mem_compl.mpr he⟩)) _

variable (τ : Times m)

/-- The product of the Gaussian factors of the propagators of the edges in the list `l`, at the
times `τ` and at shift zero. -/
def weights (l : List (Fin m)) (x : Positions n H T) :=
  (l.map fun e => weightAt 0 (delta G H T e x,τ e)).prod

/-- All derivatives of the product of the Gaussian factors of edges outside `G[C]` are bounded by
multiples of its modulus times `exp (c * energy)`, for every `c > 0`. -/
theorem weights_test {c : ℝ} (hc : 0 < c) (ht : ∀ i, 0 < τ i) (l : List (Fin m))
    (hl : ∀ i ∈ l, i ∉ G.edgeSet C) :
    Enveloped (fun x : Positions n H T => ‖weights G τ l x‖ * Real.exp (c * energy G C v x))
      (weights G τ l) := by
  induction l generalizing c with
  | nil =>
    simpa [show weights G τ [] (H := H) (T := T) = fun _ => 1 from rfl] using (Slow.constant (fun x : Positions n H T =>
      show 0 ≤ energy G C v x from sq_nonneg _) 1) c hc
  | cons i l ih =>
    have hw := (edge_energy (H := H) (T := T) G C v (hl i (by simp)) (ht i)).weight (half_pos hc)
    have hs := hw.mul (ih (half_pos hc) (fun j hj => hl j (by simp [hj])))
    refine hs.weaken (fun x => mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) fun x => ?_
    rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves]
    simp only [weights,List.map_cons,List.prod_cons,norm_mul,le_refl]

variable {τ}

/-- The product of the Gaussian factors is at most one, and at most a Gaussian in the relative
position of each of the edges. -/
theorem weights_bound (ht : ∀ i, 0 < τ i) (x : Positions n H T) (l : List (Fin m)) :
    ‖weights G τ l x‖ ≤ 1 ∧ ∀ i ∈ l,
      ‖weights G τ l x‖ ≤ Real.exp (-(‖delta G H T i x‖^2 / τ i)) := by
  induction l with
  | nil => simp [weights]
  | cons i l ih =>
    let w := weightAt 0 (delta G H T i x, τ i)
    have hw : ‖w‖ ≤ Real.exp (-(‖delta G H T i x‖^2 / τ i)) := by
      simpa using norm_weightAt_le (0 : Fin H → ℂ) (q := (delta G H T i x,τ i)) (ht i)
    have hh : ‖w‖ ≤ 1 := hw.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (sq_nonneg _) (ht i).le)))
    rw [show weights G τ (i::l) x = w * weights G τ l x from rfl,norm_mul]
    refine ⟨(mul_le_of_le_one_right (norm_nonneg _) ih.1).trans hh,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (mul_le_of_le_one_right (norm_nonneg _) ih.1).trans hw
    · exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (ih.2 j hj)

/-- **Decay outside `G[C]`.** At fixed positive times, a Gaussian in the position of `v` times the
Gaussian factors of all edges outside `G[C]` is at most `exp (-c * energy)`, for some `c > 0`. -/
theorem view_bound (ht : ∀ i, 0 < τ i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Positions n H T,
      Real.exp (-Space.esq (x v)) * ‖weights G τ (spectatorsList G C) x‖ ≤
        Real.exp (-c * energy G C v x) := by
  let R := 1 + ∑ i, τ i
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (ht i).le)
  have hR' : 0 < R := by linarith
  refine ⟨R⁻¹,inv_pos.mpr hR',fun x => ?_⟩
  have hw := weights_bound G ht x (spectatorsList G C)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖view G C v H T x i‖) (Finset.univ_nonempty)
  have he : energy G C v x ≤ ‖view G C v H T x i‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => hi j (Finset.mem_univ _))) _
  rw [neg_mul,inv_mul_eq_div]
  cases i with
  | none =>
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hw.1).trans (Real.exp_le_exp.mpr ?_)
    exact neg_le_neg ((div_le_self (sq_nonneg _) hR).trans (he.trans (Space.norm_sq_le_esq _)))
  | some i =>
    have hle : τ i ≤ R := (Finset.single_le_sum (f := τ) (fun j _ => (ht j).le)
      (Finset.mem_univ i.val)).trans (le_add_of_nonneg_left zero_le_one)
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Space.esq_nonneg _)))).trans
      ((hw.2 i ((mem_spectators G C i).mpr (Finset.mem_compl.mp i.prop))).trans
        (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    exact div_le_div₀ (sq_nonneg _) he (ht i) hle

end HTProof.Graph.Defect
end
