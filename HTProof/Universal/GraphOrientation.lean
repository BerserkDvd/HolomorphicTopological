module

public import HTProof.Universal.GraphContract
public import HTProof.Universal.GraphEnvelope
public import HTProof.Universal.GraphSeries

/-!
# Reversing any set of edges in a formal weight

Layer U, statements U4(a) and U6. An edge reversal changes the
propagator by the sign of its degree and negates its shift. On the
polynomial of shift derivatives this negation acts in every occurrence
of the edge, including repeated derivatives.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

open MeasureTheory MvPolynomial

variable {n m H T k : ℕ}

def orient (G : Graph n m) (S : Finset (Fin m)) : Graph n m where
  src e := if e ∈ S then G.tgt e else G.src e
  tgt e := if e ∈ S then G.src e else G.tgt e
  src_ne_tgt e := by split <;> first | exact G.src_ne_tgt e | exact (G.src_ne_tgt e).symm

theorem orient_twice (G : Graph n m) (S : Finset (Fin m)) : (G.orient S).orient S = G := by
  simp +contextual [orient]

theorem orient_adj (G : Graph n m) (S : Finset (Fin m)) :
    (G.orient S).Adj = G.Adj := by
  funext i j
  apply propext
  unfold Adj
  refine exists_congr fun e => ?_
  unfold orient
  by_cases h : e ∈ S <;> simp [h]
  tauto

theorem Connected.orient {G : Graph n m} (hg : G.Connected) (S : Finset (Fin m)) :
    (G.orient S).Connected := by
  rw [Connected, orient_adj]
  exact hg

theorem orient_tau (G : Graph n m) (S : Finset (Fin m)) (B : Finset (Fin n)) :
    (G.orient S).tau H T B = G.tau H T B := by
  have he : (G.orient S).edgeSet B = G.edgeSet B := by
    ext e
    rw [mem_edgeSet, mem_edgeSet]
    by_cases h : e ∈ S <;> simp [orient,h,and_comm]
  rw [tau,tau, ← edgeSet_card, ← edgeSet_card, he]

theorem Laman.orient {G : Graph n m} (hl : G.Laman H T) (S : Finset (Fin m)) :
    (G.orient S).Laman H T :=
  ⟨by rw [orient_tau, hl.1], fun B h => by rw [orient_tau]; exact hl.2 B h⟩

def orientation (S : Finset (Fin m)) (d : ℕ) : ℂ :=
  ∏ e, if e ∈ S then (-1 : ℂ)^d else 1

theorem orientation_sq (S : Finset (Fin m)) (d : ℕ) :
    orientation S d * orientation S d = 1 := by
  rw [orientation, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · rw [← mul_pow]; simp
  · simp

def reflect (S : Finset (Fin m)) (e : Fin m) : ℂ := if e ∈ S then -1 else 1

def reflectWord (S : Finset (Fin m)) (q : Fin k → Fin m × Fin H) : ℂ :=
  ∏ i, reflect S (q i).1

variable (G : Graph (n+1) m) (S : Finset (Fin m))

theorem orient_edge (e : Fin m) :
    (G.orient S).anchoredEdgeMap (H := H) (T := T) e =
      if e ∈ S then negSpace.comp (G.anchoredEdgeMap e) else G.anchoredEdgeMap e := by
  split <;> rename_i h <;> apply ContinuousLinearMap.ext <;> intro p <;>
    simp [anchoredEdgeMap, orient, h]

theorem orient_form (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (p : GraphSpace n m H T) :
    (G.orient S).anchoredForm lam (fun e => if e ∈ S then -z e else z e) p =
      orientation S (H+T) • G.anchoredForm lam z p := by
  have hf : (fun e => propagatorAlong (graphFrame n m H T)
      ((G.orient S).anchoredEdgeMap e) (if e ∈ S then -z e else z e)) =
      fun e => Form.ofFun (fun _ : GraphSpace n m H T =>
        if e ∈ S then (-1 : ℂ)^(H+T) else 1) *
          propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e) := by
    funext e
    rw [orient_edge]
    by_cases h : e ∈ S
    · rw [ite_eq_left h, ite_eq_left h, propagatorAlong_negSpace]
      funext u
      simp [Form.ofFun, Algebra.smul_def,h]
    · funext u
      simp [Form.ofFun,h]
  unfold anchoredForm
  rw [hf, Form.prod_ofFn_ofFun_mul]
  simp [Form.ofFun, orientation, Algebra.smul_def, Algebra.commutes, mul_assoc]

theorem orient_zFactor (q : Fin k → Fin m × Fin H) (p : GraphSpace n m H T) :
    (G.orient S).zFactor q p = reflectWord S q * G.zFactor q p := by
  rw [zFactor, zFactor, reflectWord, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [orient_edge]
  by_cases h : (q i).1 ∈ S
  · rw [ite_eq_left h, ContinuousLinearMap.comp_apply, yCoord_negSpace]
    simp [reflect,h]
  · simp [reflect,h]

theorem omegaD_orient (T : ℕ) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) :
    (G.orient S).omegaD T lam (fun e => if e ∈ S then -z e else z e) q =
      fun t => (orientation S (H+T) * reflectWord S q) • G.omegaD T lam z q t := by
  rw [omegaD, omegaD, ← fibreIntegral_const_smul]
  congr 1
  funext p
  rw [orient_form, orient_zFactor, mul_smul, mul_smul, smul_comm _ (orientation S _),
    smul_comm (reflectWord S _) (orientation S _)]

theorem I_orient (F : Graph (n+1) (m+1)) (B : Finset (Fin (m+1))) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m+1) → Fin H → ℂ)
    (q : Fin k → Fin (m+1) × Fin H) :
    (F.orient B).I T lam (fun e => if e ∈ B then -z e else z e) q =
      (orientation B (H+T) * reflectWord B q) * F.I T lam z q := by
  rw [I, I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  simp only [faceDensity, omegaD_orient, mul_smul_comm, map_smul, smul_eq_mul]

def reflectJets (S : Finset (Fin m)) (H : ℕ) :
    MvPolynomial (Fin m × Fin H) ℂ →ₐ[ℂ] MvPolynomial (Fin m × Fin H) ℂ :=
  aeval fun i => reflect S i.1 • X i

theorem reflectJets_word (q : Fin k → Fin m × Fin H) :
    reflectJets S H (∏ i, X (q i)) = reflectWord S q • ∏ i, X (q i) := by
  rw [map_prod]
  simp only [reflectJets, aeval_X, reflectWord, MvPolynomial.smul_eq_C_mul,
    Finset.prod_mul_distrib, map_prod]

theorem Iz_orient (F : Graph (n+1) (m+1)) (B : Finset (Fin (m+1))) (hg : F.Connected)
    (hl : F.Laman H T) (lam : Fin n → Fin H → ℂ) (P : MvPolynomial (Fin (m+1) × Fin H) ℂ) :
    (F.orient B).Iz (hg.orient B) (hl.orient B) lam 0 (reflectJets B H P) =
      orientation B (H+T) * F.Iz hg hl lam 0 P := by
  let I₁ := (F.orient B).Iz (hg.orient B) (hl.orient B) lam 0
  let I₂ := F.Iz hg hl lam 0
  suffices ∀ k (q : Fin k → Fin (m+1) × Fin H),
      I₁ (reflectJets B H (P * ∏ j, X (q j))) =
        orientation B (H+T) * I₂ (P * ∏ j, X (q j)) by
    simpa using this 0 Fin.elim0
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro k q
    have hz : (fun e => if e ∈ B then -(0 : Fin H → ℂ) else 0) = 0 := by ext; simp
    have he := I_orient F B T lam 0 q
    simp only [Pi.zero_apply, hz] at he
    have hs : reflectWord B q * reflectWord B q = 1 := by
      rw [reflectWord, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      unfold reflect
      split <;> simp
    unfold I₁ I₂
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, reflectJets_word,
      map_smul, Iz_prod_X, Iz_prod_X, he]
    simp only [smul_eq_mul]
    linear_combination (c * orientation B (H+T) * F.I T lam 0 q) * hs
  | add P Q h h' =>
    intro k q
    rw [add_mul, map_add, map_add, map_add, h, h', mul_add]
  | mul_X P i h =>
    intro k q
    have he := h (k+1) (Fin.cons i q)
    rw [Fin.prod_univ_succ] at he
    simpa only [Fin.cons_zero, Fin.cons_succ, mul_assoc] using he

end HTProof.Graph
end
