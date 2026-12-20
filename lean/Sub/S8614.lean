import Audit.A4299
import Audit.A4299s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8614

open Finset SimpleGraph Audit.A4299
theorem edges23 {n : ℕ} (N : Fin n → Finset (Fin n)) (A B : Finset (Fin n)) :
    ((A ×ˢ B).filter fun p => p.2 ∈ N p.1).card = ∑ v ∈ A, (N v ∩ B).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  congr 1
  ext x
  simp only [mem_filter, mem_inter, and_comm]

def RealChain {n : ℕ} (N : Fin n → Finset (Fin n)) (u : Fin n) (k l : ℕ) : Prop :=
  let A := N u
  let B := Finset.univ \ insert u A
  (∑ v ∈ A, (((N v).card : ℝ) - k - 1)) ≤ (∑ v ∈ A, ((N v ∩ B).card : ℝ)) ∧
    (∑ v ∈ A, ((N v ∩ B).card : ℝ)) = (∑ v ∈ A, ((N v ∩ A).card : ℝ)) ∧
    (∑ v ∈ A, ((N v ∩ A).card : ℝ)) ≤ ((n : ℝ) - (N u).card - 1) * l

theorem cast23 {n : ℕ} (N : Fin n → Finset (Fin n)) (u : Fin n) (k l : ℕ) :
    RealChain N u k l ↔
    let A := N u
    let B := Finset.univ \ insert u A
    let e := ((A ×ˢ B).filter fun p => p.2 ∈ N p.1).card
    let outCount := ∑ v ∈ A, (N v ∩ B).card
    -- Retain the printed index set A in the third sum.
    let inCount := ∑ v ∈ A, (N v ∩ A).card
    (∑ v ∈ A, (((N v).card : ℤ) - k - 1)) ≤ (outCount : ℤ) ∧
    outCount = e ∧ e = inCount ∧
    (inCount : ℤ) ≤ ((n : ℤ) - (N u).card - 1) * l := by
  dsimp only [RealChain]
  rw [edges23, and_iff_right rfl]
  simp only [← Int.cast_le (R := ℝ), Int.cast_sum, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, Int.cast_mul, Nat.cast_sum, ← Nat.cast_inj (R := ℝ)]

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {n : ℕ}

omit [Nonempty V] [DecidableEq V] in
theorem mapNb (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (v : V) :
    N (e v) = (G.neighborFinset v).map e.toEmbedding := by
  ext x
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [mem_map_equiv, Equiv.symm_apply_apply, mem_neighborFinset, h]

omit [Nonempty V] in
theorem mapRest (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (v : V) :
    univ \ insert (e v) (N (e v)) = (others G v).map e.toEmbedding := by
  ext x
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp [others, ← h]

omit [Nonempty V] in theorem mapCN (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (i j : V) :
    (N (e i) ∩ N (e j)).card = cn G i j := by
  rw [mapNb G e N h, mapNb G e N h, ← map_inter, card_map, inter_comm, inter_card]


omit [Nonempty V] in theorem avoid23 (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v))
    {k l : ℕ} (hkl : k ≤ l) :
    avoids G k l ↔ (∀ v w, w ∈ N v → (N v ∩ N w).card ≤ k) ∧
      (∀ v w, v ≠ w → (N v ∩ N w).card ≤ l) := by
  rw [avoids_iff G hkl]
  constructor
  · intro bound
    constructor
    · intro v w
      obtain ⟨i,rfl⟩ := e.surjective v
      obtain ⟨j,rfl⟩ := e.surjective w
      intro hw
      have a := (h i j).mpr hw
      have b := bound i j a.ne
      rw [target, ite_eq_left a] at b
      rw [mapCN G e N h i j]
      exact b
    · intro v w
      obtain ⟨i,rfl⟩ := e.surjective v
      obtain ⟨j,rfl⟩ := e.surjective w
      intro hij
      rw [mapCN G e N h i j]
      apply (bound i j (fun he => hij (congrArg e he))).trans
      unfold target
      split
      · exact hkl
      · exact le_rfl
  · rintro ⟨adjBound,allBound⟩ i j hij
    rw [← mapCN G e N h i j, target]
    split
    · exact adjBound (e i) (e j) ((h i j).mp ‹G.Adj i j›)
    · exact allBound (e i) (e j) (fun he => hij (e.injective he))


omit [Nonempty V] in theorem transport23 (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v))
    (k l : ℕ) (u : V) : RealChain N (e u) k l ↔
    let A := G.neighborFinset u
    let B := others G u
    (∑ v ∈ A, ((G.degree v:ℝ) - k - 1)) ≤ ∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ)) = between G A B ∧
    between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ)) ≤
      ((Fintype.card V:ℝ) - G.degree u - 1) * l := by
  dsimp only [RealChain]
  rw [mapRest G e N h, mapNb G e N h, ← (between_split G u).1, and_iff_right rfl]
  have ce : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  simp only [sum_map, Equiv.toEmbedding_apply, mapNb G e N h, ← map_inter, card_map,
    card_neighborFinset_eq_degree, ce]

theorem solution : Audit.A4299.claim_38 ↔ Audit.A4299s38.claim_1 := by
  constructor
  · intro H m k l hkl N irr sym hk hl u
    let : Nonempty (Fin m) := ⟨u⟩
    let G : SimpleGraph (Fin m) := {
      Adj := fun i j => j ∈ N i
      symm := ⟨fun i j a => (sym i j).mp a⟩
      loopless := ⟨irr⟩ }
    let : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ N i))
    let e := Equiv.refl (Fin m)
    have h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v) := fun _ _ => Iff.rfl
    exact (cast23 N u k l).mp ((transport23 G e N h k l u).mpr
      (H _ G k l hkl ((avoid23 G e N h hkl).mpr ⟨hk,hl⟩) u))
  · intro H W instW ne de G dec k l hkl ha u
    let e := Fintype.equivFin W
    let N := fun i => (G.neighborFinset (e.symm i)).map e.toEmbedding
    have h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v) := by
      intro v w
      simp [N]
    have hi : ∀ v, v ∉ N v := by
      intro v
      obtain ⟨x,rfl⟩ := e.surjective v
      rw [← h]
      exact G.loopless.irrefl _
    have hs : ∀ v w, w ∈ N v ↔ v ∈ N w := by
      intro v w
      obtain ⟨x,rfl⟩ := e.surjective v
      obtain ⟨y,rfl⟩ := e.surjective w
      rw [← h, ← h]
      exact ⟨fun a => a.symm, fun a => a.symm⟩
    obtain ⟨hk,hl⟩ := (avoid23 G e N h hkl).mp ha
    exact (transport23 G e N h k l u).mp ((cast23 N (e u) k l).mpr
      (H _ k l hkl N hi hs hk hl (e u)))

end Sub.S8614
