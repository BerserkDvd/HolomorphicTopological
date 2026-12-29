module

public import HTProof.Universal.GraphLaman
public import HTProof.Universal.GraphTestTerms

/-!
# A graph with test data as a graph with one more vertex at the origin

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

A graph of `SPEC.md` with test data on all its vertices is the graph with one more vertex,
isolated and at the origin (`Graph.lift`). The compact support of the test data in the position
of a vertex `v₀` gives the envelope of the graph which pins `v₀` (`Graph.pin`).

* `Graph.wD`: the coefficient of `w_Γ[a](z)` along a word `q` in the shifts: the integrand at
  zero shift times the product of the functions `-y_e^a` over the word, integrated over the
  positions. For the empty word it is `w_Γ[a](0)` (`Graph.wD_nil`). It is the integral
  `Graph.wA` of the lifted graph (`Graph.wD_eq_wA`).
* `Graph.Connected.lift_append_pin`: the lifted graph with the edge which pins a vertex is
  connected if the graph is.
* `Graph.tau_lift_nonneg`: the numbers `τ` of the lifted graph are nonnegative if those of
  the graph are.
* `IsTestData.exists_enveloped`: the coefficients of test data have the envelope of a pin.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T : ℕ}

/-- The graph with one more vertex, isolated, which is the last. -/
def Graph.lift (G : Graph n m) : Graph (n + 1) m where
  src e := Fin.castSucc (G.src e)
  tgt e := Fin.castSucc (G.tgt e)
  src_ne_tgt e h := G.src_ne_tgt e (Fin.castSucc_injective n h)

theorem Graph.lift_anchoredEdgeMap (G : Graph n m) (e : Fin m) :
    G.lift.anchoredEdgeMap (H := H) (T := T) e = G.edgeMap e := by
  refine ContinuousLinearMap.ext fun p => ?_
  refine Prod.ext ?_ rfl
  rw [G.lift.anchoredEdgeMap_fst, Graph.anchoredDiff_apply]
  simp [Graph.lift, anchorPos_castSucc]

/-- The integrand of test data is the test form times the integrand of the lifted graph
without momenta. -/
theorem Graph.testForm_eq_lift (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    G.testForm a z p = posEmbed (a p.1) * G.lift.anchoredForm 0 z p := by
  have hpw : Form.ofFun (planeWave (0 : Fin n → Fin H → ℂ))
      = (1 : Form (GraphSpace n m H T) (GraphDir n m H T)) := by
    funext p
    simp [Form.ofFun, planeWave]
  have hmaps : (fun e => propagatorAlong (graphFrame n m H T) (G.lift.anchoredEdgeMap e) (z e))
      = fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e) := by
    funext e
    rw [G.lift_anchoredEdgeMap]
  rw [Graph.anchoredForm, hpw, one_mul, hmaps]
  rfl

/-- The coefficient of `w_Γ[a](z)` of `SPEC.md`, section 3.2, along the word `q` in the shifts:
the integrand at zero shift times the product of the functions `-y_e^a` over the word,
integrated over the positions. -/
noncomputable def Graph.wD {k : ℕ} (G : Graph n m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H) :
    Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (fun p : GraphSpace n m H T =>
    (∏ i, -yCoord (q i).2 (G.edgeMap (q i).1 p)) • G.testForm a 0 p)

/-- For the empty word the coefficient is `w_Γ[a]` at zero shift. -/
theorem Graph.wD_nil (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin 0 → Fin m × Fin H) : G.wD a q = G.w a 0 := by
  rw [Graph.wD, Graph.w]
  congr 1
  funext p
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]

/-- The coefficient along a word is the integral of the lifted graph with the word. -/
theorem Graph.wD_eq_wA {k : ℕ} (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) : G.wD a q = G.lift.wA a q := by
  rw [Graph.wD, Graph.wA]
  congr 1
  funext p
  rw [G.testForm_eq_lift, Graph.zFactor]
  simp only [G.lift_anchoredEdgeMap]

/-- The lifted graph with the edge which pins a vertex is connected if the graph is. -/
theorem Graph.Connected.lift_append_pin {G : Graph n m} (hG : G.Connected) (v₀ : Fin n) :
    (G.lift.append (Graph.pin v₀)).Connected := by
  have hsymm : ∀ a b, (G.lift.append (Graph.pin v₀)).Adj a b →
      (G.lift.append (Graph.pin v₀)).Adj b a := fun a b ⟨e, he⟩ => ⟨e, he.symm⟩
  have hrev : ∀ a b, Relation.ReflTransGen (G.lift.append (Graph.pin v₀)).Adj a b →
      Relation.ReflTransGen (G.lift.append (Graph.pin v₀)).Adj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  have hcast : ∀ v w : Fin n, Relation.ReflTransGen (G.lift.append (Graph.pin v₀)).Adj
      (Fin.castSucc v) (Fin.castSucc w) := fun v w => by
    have hle : ∀ a' b' : Fin n, G.Adj a' b' →
        (G.lift.append (Graph.pin v₀)).Adj (Fin.castSucc a') (Fin.castSucc b') := by
      rintro a' b' ⟨e, he⟩
      refine ⟨Fin.castAdd 1 e, ?_⟩
      rw [Graph.append_src_left, Graph.append_tgt_left]
      simpa [Graph.lift, Fin.castSucc_inj] using he
    exact Relation.ReflTransGen.lift Fin.castSucc hle v w (hG v w)
  have hlast : Relation.ReflTransGen (G.lift.append (Graph.pin v₀)).Adj
      (Fin.castSucc v₀) (Fin.last n) :=
    Relation.ReflTransGen.single ⟨Fin.natAdd m 0, Or.inl
      ⟨by rw [Graph.append_src_right]; rfl, by rw [Graph.append_tgt_right]; rfl⟩⟩
  have hto : ∀ v : Fin (n + 1), Relation.ReflTransGen (G.lift.append (Graph.pin v₀)).Adj
      v (Fin.castSucc v₀) := by
    intro v
    refine Fin.lastCases ?_ (fun v' => hcast v' v₀) v
    exact hrev _ _ hlast
  intro v w
  exact (hto v).trans (hrev _ _ (hto w))

/-- The numbers `τ` of the lifted graph are nonnegative if those of the graph are, for
`d ≥ 1`. -/
theorem Graph.tau_lift_nonneg (G : Graph n m) (hd : 0 < H + T)
    (hLG : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (S : Finset (Fin (n + 1))) (hS : 2 ≤ S.card) : 0 ≤ G.lift.tau H T S := by
  classical
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (Fin n),
      S' = Finset.univ.filter fun v : Fin n => Fin.castSucc v ∈ S := ⟨_, rfl⟩
  have hmem : ∀ v : Fin n, v ∈ S' ↔ Fin.castSucc v ∈ S := fun v => by simp [hS']
  have hlen : (G.lift.edgeList S).length = (G.edgeList S').length := by
    refine congrArg List.length (List.filter_congr fun e _ => decide_eq_decide.mpr ?_)
    simp only [Graph.lift, hmem]
  have hcard : S.card = S'.card + (if Fin.last n ∈ S then 1 else 0) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S)
      (fun v : Fin (n + 1) => v = Fin.last n)
    have h2 : (S.filter fun v : Fin (n + 1) => ¬v = Fin.last n)
        = S'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, hmem]
      constructor
      · rintro ⟨hv, hne⟩
        obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        exact ⟨v', hv, rfl⟩
      · rintro ⟨v', hv', rfl⟩
        exact ⟨hv', (Fin.castSucc_lt_last v').ne⟩
    have h3 : (S.filter fun v : Fin (n + 1) => v = Fin.last n).card
        = if Fin.last n ∈ S then 1 else 0 := by
      rw [Finset.filter_eq']
      split_ifs <;> simp
    rw [h2, Finset.card_map, h3] at h1
    omega
  obtain ⟨d, hdd⟩ : ∃ d : ℤ, d = ((H + T : ℕ) : ℤ) := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hdd]
    exact_mod_cast hd
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ℓ = ((G.edgeList S').length : ℤ) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact Int.natCast_nonneg _
  have hgoal : G.lift.tau H T S = d * (S.card : ℤ) - (d - 1) * ℓ - d - 1 := by
    rw [Graph.tau, hlen, hdd, hℓ]
  rw [hgoal]
  by_cases hlast : Fin.last n ∈ S
  · simp only [hlast, ↓reduceIte] at hcard
    have hc : (S.card : ℤ) = (S'.card : ℤ) + 1 := by exact_mod_cast hcard
    rw [hc]
    by_cases h2 : 2 ≤ S'.card
    · have h := hLG S' h2
      rw [Graph.tau, ← hdd, ← hℓ] at h
      linarith
    · -- one vertex besides the last: no edge
      have h1 : S'.card = 1 := by omega
      have hnil : G.edgeList S' = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro e he
        obtain ⟨hs, ht⟩ := (G.mem_edgeList S' e).mp he
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        rw [hv, Finset.mem_singleton] at hs ht
        exact G.src_ne_tgt e (hs.trans ht.symm)
      have hℓz : ℓ = 0 := by
        rw [hℓ, hnil]
        rfl
      have hc1 : (S'.card : ℤ) = 1 := by exact_mod_cast h1
      rw [hℓz, hc1]
      linarith
  · simp only [hlast, ↓reduceIte, add_zero] at hcard
    have h := hLG S' (hcard ▸ hS)
    rw [Graph.tau, ← hdd, ← hℓ] at h
    rw [hcard]
    exact h

/-- The coefficients of test data have the envelope of the graph which pins a vertex. -/
theorem IsTestData.exists_enveloped {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : IsTestData a) :
    ∃ v₀ : Fin n, ∀ I, Enveloped
      (fun x : Fin n → Space H T => Real.exp (-(Graph.pin v₀).quad x fun _ => 1))
      (Form.coeff I a) := by
  obtain ⟨hsmooth, hbdd, v₀, Kc, hKc, hsupp⟩ := ha
  refine ⟨v₀, fun I => enveloped_of_support (hsmooth I) (hbdd I) v₀ hKc (fun x hx => ?_)
    (τ := fun _ => 1) one_pos⟩
  simp only [Form.coeff, hsupp x hx, map_zero]

end HTProof
