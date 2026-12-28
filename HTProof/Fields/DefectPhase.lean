module

public import HTProof.Fields.DefectFactor
public import HTProof.Universal.DefectCutAction

/-!
# Signs from moving integration volumes through odd contractions

Section 7, F1. We distinguish the graph orientation from the sign
needed to split the Wick coefficients. In even bulk degree an odd
defect volume contributes a transposition for each pair of marked
vertices. A lower face has one further odd insertion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n))

theorem vertex_orientation :
    vertexShuffle (profile D h t r s) C = (-1 : ℂ)^Graph.Defect.positionInv D C h t r s := by
  rw [vertexShuffle,Graph.Defect.positionInv,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [crossFactor]
  split <;> simp [profile,Graph.Defect.width]

theorem graph_orientation (A B : Finset (Fin (n+1))) (G : Graph (n+1) m) :
    geometricSign A B G h t r s =
      Graph.Defect.insertionOrientation A G B h t r s *
        interchange (∑ i ∈ Bᶜ, profile A h t r s i) ((h+r+(t+s)-1)*(G.edgeSet B).card) := by
  rw [geometricSign,vertex_orientation,Graph.Defect.insertionOrientation,pow_add,
    Pairing.shuffleSign,square_sign]

def volumeSign (D : Finset (Fin n)) (h t r s : ℕ) : ℂ :=
  (-1)^((h+r+(t+s)-1)*(h+t)*D.card.choose 2)

def faceSign (D : Finset (Fin n)) (h t r s : ℕ) : ℂ :=
  (-1)^((h+r+(t+s)-1)*(h+t)*(D.card+1).choose 2)

theorem ordinary_signs (hs : Even (h+r+(t+s)-1) ∨ Even (h+t)) :
    volumeSign D h t r s = 1 ∧ faceSign D h t r s = 1 := by
  have he : Even ((h+r+(t+s)-1)*(h+t)) := by
    rcases hs with h|h
    · exact h.mul_right _
    · exact h.mul_left _
  exact ⟨(he.mul_right _).neg_one_pow,(he.mul_right _).neg_one_pow⟩

theorem pure_signs : volumeSign (∅ : Finset (Fin n)) h t r s = 1 ∧
    faceSign (∅ : Finset (Fin n)) h t r s = 1 := by
  simp [volumeSign,faceSign]

theorem mark_inside :
    (Graph.Defect.innerMarks D C).card = (C ∩ D).card := by
  refine Finset.card_bij (fun i _ => (innerVertex C i).val) ?_
    (fun _ _ _ _ he => (innerVertex C).injective (Subtype.ext he)) ?_
  · exact fun i hi => Finset.mem_inter.mpr ⟨(innerVertex C i).prop,(Finset.mem_filter.mp hi).2⟩
  · intro i hi
    refine ⟨(innerVertex C).symm ⟨i,(Finset.mem_inter.mp hi).1⟩,?_,by simp⟩
    simp [Graph.Defect.innerMarks,(Finset.mem_inter.mp hi).2]

theorem mark_outside :
    (Graph.Defect.outerMarks D C).card =
      (Cᶜ ∩ D).card + if (C ∩ D).Nonempty then 1 else 0 := by
  have he : ∀ {k : ℕ} (T : Finset (Fin k)), T.card = ∑ i, if i ∈ T then 1 else 0 := by
    intro k T
    simp
  rw [he,Fin.sum_univ_castSucc,← mark_inside D Cᶜ,he (Graph.Defect.innerMarks _ _)]
  simp only [Graph.Defect.outer_cast,Graph.Defect.root_marked]

theorem mark_total : D.card = (C ∩ D).card + (Cᶜ ∩ D).card := by
  rw [Finset.inter_comm C,Finset.inter_comm Cᶜ,show D ∩ Cᶜ = D \ C by ext; simp,add_comm,
    Finset.card_sdiff_add_card_inter]

theorem choose_pairs (i j : ℕ) :
    (i+j).choose 2 = i.choose 2 + j.choose 2 + i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ j,ih]
    simp only [Nat.choose_one_right]
    ring

theorem profile_even (he : Even (h+r+(t+s))) :
    (-1 : ℂ)^(∑ i ∈ C, profile D h t r s i) =
      (-1)^((h+t)*(C ∩ D).card) := by
  have hm := Finset.card_sdiff_add_card_inter C D
  rw [profile_card,← hm,mul_add,add_right_comm,← add_mul,
    show h+t+(r+s) = h+r+(t+s) by omega,pow_add,(he.mul_right _).neg_one_pow,one_mul]

theorem output_even (G : Graph n m) (hd : 0 < h+r+(t+s)) (he : Even (h+r+(t+s)))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    (-1 : ℂ)^((h+r+(t+s)-1)*(G.edgeSet C).card) =
      (-1)^((h+t)*(C ∩ D).card + ((h+t)*(if (C ∩ D).Nonempty then 1 else 0) + 1)) := by
  have hh : (-1 : ℂ)^(rootDegree D C h t r s) =
      (-1)^((h+t)*(if (C ∩ D).Nonempty then 1 else 0)) := by
    unfold rootDegree
    split
    · simp
    · rw [show h+t+(r+s) = h+r+(t+s) by omega,he.neg_one_pow,mul_zero,pow_zero]
  rw [pow_add,← profile_even D C he,degree_count D C G hd ht,pow_add]
  have hu : (-1 : ℂ)^(rootDegree D C h t r s + 1) =
      (-1)^((h+t)*(if (C ∩ D).Nonempty then 1 else 0) + 1) := by rw [pow_add,hh,pow_add]
  rw [hu,mul_assoc,negOne_sq,mul_one]

private theorem phase_balance (p i j k : ℕ) (hk : k ≤ 1) :
    (-1 : ℂ)^(p*(i+j+1).choose 2) =
      (-1)^(p*(i+1).choose 2) * (-1)^(p*(j+k).choose 2) *
        (-1)^(p*j*(p*i+(p*k+1))) := by
  have hz : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [show i+j+1 = i+1+j by omega,choose_pairs,choose_pairs j,hz,
    show p*j*(p*i+(p*k+1)) = p*p*(j*i+j*k) + p*j by ring,
    pow_add _ (p*p*(j*i+j*k)),square_sign]
  simp only [← pow_add]
  have hh : p*((i+1).choose 2+j.choose 2+(i+1)*j) + 2*(p*j*k) =
      p*(i+1).choose 2+p*(j.choose 2+0+j*k)+(p*(j*i+j*k)+p*j) := by ring
  rw [← hh,pow_add,(even_two.mul_right _).neg_one_pow,mul_one]

theorem split_phase (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    faceSign D h t r s =
      faceSign (Graph.Defect.innerMarks D C) h t r s *
      volumeSign (Graph.Defect.outerMarks D C) h t r s *
      interchange (∑ i ∈ Cᶜ, profile D h t r s i) ((h+r+(t+s)-1)*(G.edgeSet C).card) := by
  rcases Nat.even_or_odd (h+r+(t+s)-1) with he|ho
  · rw [(ordinary_signs _ (.inl he)).2,(ordinary_signs _ (.inl he)).2,
      (ordinary_signs _ (.inl he)).1,interchange,((he.mul_right _).mul_left _).neg_one_pow]
    simp
  have he : Even (h+r+(t+s)) := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a+1,by omega⟩
  have hs (z : ℕ) : (-1 : ℂ)^((h+r+(t+s)-1)*(h+t)*z) = (-1)^((h+t)*z) := by
    rw [mul_assoc,pow_mul,ho.neg_one_pow]
  rw [faceSign,faceSign,volumeSign,hs,hs,hs,mark_total D C,mark_inside,mark_outside,
    interchange,parity_mul (profile_even D Cᶜ he) (output_even D C G hd he ht)]
  exact phase_balance _ _ _ _ (by split <;> omega)

theorem oriented_geometric (A B : Finset (Fin (n+1))) (G : Graph (n+1) m)
    (hd : 0 < h+r+(t+s)) (ht : Graph.Defect.tau A G B h t r s = 0) :
    faceSign A h t r s * Graph.Defect.insertionOrientation A G B h t r s =
      faceSign (Graph.Defect.innerMarks A B) h t r s *
      volumeSign (Graph.Defect.outerMarks A B) h t r s * geometricSign A B G h t r s := by
  rw [graph_orientation,split_phase A B G hd ht]
  ring

variable {R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} {w : Fin l → Fin (n+1)}
  (A B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

theorem oriented_factor (hw : Monotone w) (hp : Profile (count σ w) u (profile A h t r s))
    (hr : SuperCommutes u c) (he : PairParity σ η (h+r+(t+s))) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau A (graph (joined B x y)) B h t r s = 0) :
    (faceSign A h t r s * Graph.Defect.insertionOrientation A (graph (joined B x y)) B h t r s *
      wickFactor σ η (joined B x y)) • collect (count σ w) u c Finset.univ =
    (faceSign (Graph.Defect.innerMarks A B) h t r s *
      volumeSign (Graph.Defect.outerMarks A B) h t r s *
      (insideFactor B x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        exteriorCrossing B u (rootDegree A B h t r s))) •
      (collect (count σ w) u c Bᶜ * collect (count σ w) u c B) := by
  rw [oriented_geometric A B _ hd ht,mul_assoc _ (geometricSign _ _ _ _ _ _ _),mul_smul,
    factor A B x y σ η u c hw hp hr he hd ht,smul_smul]

end HTProof.Pairing.Defect
end
